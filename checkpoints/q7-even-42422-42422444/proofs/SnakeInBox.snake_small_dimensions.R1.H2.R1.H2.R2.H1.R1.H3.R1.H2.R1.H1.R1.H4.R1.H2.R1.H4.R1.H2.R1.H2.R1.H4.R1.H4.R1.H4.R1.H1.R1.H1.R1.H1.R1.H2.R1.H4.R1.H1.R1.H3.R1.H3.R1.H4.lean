import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s35817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 7969786166841337839658) (lf 57349)) (node (lf 3422871587) (lf 1144019867529101376) (lf 3422871587) (lf 3422871587)) (node (lf 112713432342661) (lf 8043681238323460374586) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144036915530023070) (lf 7453277314084833198088) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 4899151881) (lf 3473749) (lf 4899151881) (lf 4899151881)) (node (lf 26941055082509) (lf 1117019160754192486) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 9372062992111659581512) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040878283) (lf 7969732107153134878732) (lf 16040878283) (lf 16040878283))) (node (node (lf 14026940557) (lf 9328492568) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 1144034160575987736) (lf 105015642841255) (lf 105015642841255)) (node (lf 5436465229) (lf 1103475377529241626) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 7969849205141493235732) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 116553870114827) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833775) (lf 1026926274868150324) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108007568620961942) (lf 7305577260705321746440) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17249067257) (lf 972878685319921696) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1138821) (lf 3408183) (lf 7674755358550294872112) (lf 1138821)) (node (lf 55528894341157) (lf 1117002667811340360) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 9371972912422530613306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806307) (lf 7969876220142187741192) (lf 6778806307) (lf 6778806307))) (node (node (lf 1663115) (lf 3375457) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 105557411659800) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 8486529211176512684116) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 909828289194442764) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161191059) (lf 116557292929048) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 981884780365135916) (lf 136352328261814) (lf 136352328261814)) (node (lf 1745107) (lf 1103500666968145956) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 7305658333195195957270) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832328845) (lf 900819990092513334) (lf 14832328845) (lf 14832328845)) (node (lf 106115691421857) (lf 1026940568519524404) (lf 106115691421857) (lf 106115691421857)) (node (lf 16711885001) (lf 6125012661583527231496) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 7010528450110397169700) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1071975470918910040) (lf 872488965)) (node (lf 1035923583015338118) (lf 981901276059746388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 8486457142587358347328) (lf 5436416071) (lf 5436416071)) (node (lf 134155788370116) (lf 6051198665889813790732) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 1144014369366392856) (lf 35737416605713) (lf 35737416605713)) (node (lf 112713566560397) (lf 1103458883646619656) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 6051252713483388846100) (lf 16040730801) (lf 16040730801))) (node (node (lf 1237015) (lf 100064886702124) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 1035937872303685676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 102762974726248130400518164) (lf 909823889604427824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1121531563521802424) (lf 6272613645666841002010) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214846487) (lf 864793387331960843) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 7822284278442500816950) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 122610245001371) (lf 7969714090555602108424) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7674737337554715590692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 8191291228506517274698) (lf 11074183301)) (node (lf 32438747504683) (lf 1117012563415990362) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125765) (lf 9150503904843137646664) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846534) (lf 6125012663782550487052) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 1026930672914726936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6375989323) (lf 1103503963624030216) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 7010510426915794632724) (lf 1007667) (lf 1007667))) (node (node (lf 48930482233367) (lf 136347495268363) (lf 48930482233367) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 1035953265466703916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577716441) (lf 6272523563778688778248) (lf 16577716441) (lf 16577716441)) (node (lf 140753864720572) (lf 7969876230037792391194) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 12819095703) (lf 1116994971498381370) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 9371900852629469298742) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 828753600028393480) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 999900283486847014) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548869) (lf 3391789) (lf 7453340383171314171946) (lf 548869)) (node (lf 15235063971) (lf 954873077803057159) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 9371846811632964010042) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376071201) (lf 891813890416492552) (lf 6376071201) (lf 6376071201))) (node (node (lf 900799099506311300) (lf 3342681) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786292748) (lf 1144050653854679160) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12175256455500754599946) (lf 9150539935839179931724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973761226) (lf 7305658327697637818380) (lf 15973761226) (lf 15973761226))) (node (node (lf 11879587985) (lf 100064886702104) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322663) (lf 1117019159478976536) (lf 135802505322663) (lf 135802505322663)) (node (lf 12396576851988690042896) (lf 1103500666297057306) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958517) (lf 7674755343157132083220) (lf 958517) (lf 958517))) (node (node (lf 14698373275) (lf 125353654517812) (lf 14698373275) (lf 14698373275)) (node (lf 9371810785588751548574) (lf 981894675969933364) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8120901717) (lf 8191020976244990836744) (lf 8120901717) (lf 8120901717)) (node (lf 17249018049) (lf 7969885240535582031904) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1138823) (lf 3391803) (lf 909831590682116158) (lf 1138823)) (node (lf 125355399856260) (lf 954875276826345483) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512067) (lf 7822320312737077985344) (lf 13490512067) (lf 13490512067)) (node (lf 15369789635) (lf 7674737322161552801800) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 125351036878872) (lf 12819243183) (lf 12819243183)) (node (lf 59928551710733) (lf 9371981933915436531796) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958063) (lf 7969876222341210996748) (lf 1958063) (lf 1958063))) (node (node (lf 12013756563) (lf 119852807421963) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 954865381221548076) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794259) (lf 101166210834470) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 828759098526138390) (lf 2089207) (lf 2089207))) (node (node (lf 12684894349) (lf 954863185889493046) (lf 12684894349) (lf 12684894349)) (node (lf 141300197744817) (lf 1035953265466703924) (lf 141300197744817) (lf 141300197744817)) (node (lf 52232909905947) (lf 7305604282303086018568) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 7010555471708161441828) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 7969903271426765963326) (lf 1409392645)) (node (lf 3288653861) (lf 1026937269984591883) (lf 3288653861) (lf 3288653861)) (node (lf 4899528713) (lf 9150566950839874437184) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 105564995960976) (lf 981886979388424216) (lf 105564995960976) (lf 105564995960976)) (node (lf 121509793800333) (lf 1103472077786349576) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973613744) (lf 7010483405318030360596) (lf 15973613744) (lf 15973613744))) (node (node (lf 10256524826167014998022) (lf 105557411594251) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559227) (lf 981896874993221676) (lf 12953559227) (lf 12953559227)) (node (lf 121510599237829) (lf 134702926594110) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007675) (lf 828752501724708890) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 954865384644313146) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 7822320307239519846454) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 6493992579054663139336) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178773) (lf 8781650068370359042084) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833034) (lf 1144034160575987723) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 119310502125705) (lf 8486457146985404858440) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870067985174806694) (lf 7453178237092054122508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461588500) (lf 981896874993221656) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 8191102047635353419796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48929945329673) (lf 100064886702132) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405495) (lf 1144040757645852716) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577667223) (lf 7305541231908302716936) (lf 16577667223) (lf 16577667223)) (node (lf 14093884496544902529086) (lf 7969732118148251156512) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1318945) (lf 900825483422728203) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 8486529194683838267446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087631) (lf 7453232278088559411208) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 7305793449980110340134) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 7969903260431649685546) (lf 155659)) (node (lf 12013887651) (lf 981894678989979720) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 8043735281518988918842) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585318752055656528) (lf 7305766411889671651336) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 112155286667288) (lf 3288719403) (lf 3288719403)) (node (lf 14698520779) (lf 9371927886321861476428) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 828755799320117260) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1543675923) (lf 105562176487448) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 109955995041836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432137) (lf 1103496268653133856) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 828750302432985110) (lf 2023543) (lf 2023543))) (node (node (lf 10805797013) (lf 136348502523956) (lf 10805797013) (lf 10805797013)) (node (lf 1581121) (lf 1144024264971190324) (lf 1581121) (lf 1581121)) (node (lf 66526426865689) (lf 828744803935240200) (lf 66526426865689) (lf 66526426865689)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3522875) (lf 909835988728627270) (lf 1204363)) (node (lf 3691372583) (lf 1026932874287022156) (lf 3691372583) (lf 3691372583)) (node (lf 15503843527) (lf 9150485886046581620800) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 7969903241739952013320) (lf 15504007331) (lf 15504007331))) (node (node (lf 13758505101) (lf 3506533) (lf 13758505101) (lf 13758505101)) (node (lf 16040452267) (lf 837769590141796376) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 9371972930014716657754) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718415) (lf 6051207677487115059220) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122323) (lf 126450682494987) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 954868679756480556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14698569875) (lf 909818392448942118) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 909828289865531414) (lf 2023607) (lf 2023607))) (node (node (lf 846764701211852940) (lf 1026920779659116598) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115557105825) (lf 1144050653250650164) (lf 106115557105825) (lf 106115557105825)) (node (lf 104576584825608357357895706) (lf 6051252706886319079432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 7969786163542802956324) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 7674755369545411149892) (lf 4630683653)) (node (lf 401447) (lf 1117009264881107028) (lf 401447) (lf 401447)) (node (lf 5973286981) (lf 9371972915721065496640) (lf 5973286981) (lf 5973286981)) (node (lf 56631493189671) (lf 7453151215494289850380) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302667) (lf 3424633) (lf 1302667) (lf 1302667)) (node (lf 3557187619) (lf 1144016568389681176) (lf 3557187619) (lf 3557187619)) (node (lf 990904631520952460) (lf 1103486371437723656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958547) (lf 6125057704176870785044) (lf 958547) (lf 958547))) (node (node (lf 10671546515) (lf 116557292929068) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 981901273039798316) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003002018649834406036) (lf 134705074077790) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 893021) (lf 7453232287984164061210) (lf 893021) (lf 893021))) (node (node (lf 6375858207) (lf 981886979388424203) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 9150485880549023481910) (lf 15235326147) (lf 15235326147)) (node (lf 6241869909) (lf 7305649318299359805448) (lf 6241869909) (lf 6241869909)) (node (lf 3326229) (lf 7453277330577507614758) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1035953267949748324) (lf 12550758563) (lf 12550758563)) (node (lf 119311039013001) (lf 8486484168583169130568) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121016393) (lf 7453205258689818394636) (lf 8121016393) (lf 8121016393))) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 981901273039798296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040730831) (lf 134702523645972) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 855785094202769428) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 105562176487476) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 1026920777309929524) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577716423) (lf 5682263782215928414216) (lf 16577716423) (lf 16577716423)) (node (lf 141304358887615) (lf 7305658338692754096160) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625612834976808763408) (lf 954868683447631936) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 112713432342723) (lf 9372062982216054931510) (lf 112713432342723) (lf 112713432342723)) (node (lf 69825364451407) (lf 8781397851398063046664) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 7453340386469849055280) (lf 548883)) (node (lf 29140078338083) (lf 1026930675532202056) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167501956) (lf 8412697184591615311930) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585317652275527712) (lf 8191210127429340741640) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 614411) (lf 3244383) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 126450682658840) (lf 3154468903) (lf 3154468903)) (node (lf 8043708269824413548682) (lf 9372062994310682837068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 8191120057635816423436) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 109960491499544) (lf 5570256915) (lf 5570256915)) (node (lf 12886417590) (lf 139646432870444) (lf 12886417590) (lf 12886417590)) (node (lf 941365585509941392) (lf 134702523777060) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 6493992586751244533782) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094669) (lf 139646432870411) (lf 10403094669) (lf 10403094669)) (node (lf 1441187619047604256) (lf 1144026463994478644) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66526426767385) (lf 7674521149379438624776) (lf 66526426767385) (lf 66526426767385)) (node (lf 3285391) (lf 8191102056431446442020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3277119) (lf 972888582535184458) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1117004866834595916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8412634137495366893632) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930162520101) (lf 8191291192222633558024) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 385041) (lf 3260783) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 981884780365135896) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 9150621013826612281444) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 7453160227091591118868) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182981044251920580612) (lf 139647037456408) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276715) (lf 918844280247222316) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762974726248130400632900) (lf 134702523875376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956054201) (lf 7453340372176197894166) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990895282450497676) (lf 1116992772206690358) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 141300197630113) (lf 8412553067204515938358) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610379350171) (lf 7010483398720960593928) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 7674701308757696561188) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 8191264204709729747014) (lf 13221568645)) (node (lf 303113) (lf 1144030862041055243) (lf 303113) (lf 303113)) (node (lf 48933703852041) (lf 7822338331533634011208) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 8781316788803793485836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 1144019866924613656) (lf 12282388643) (lf 12282388643)) (node (lf 5436465223) (lf 1103492968507588616) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931))) (node (node (lf 18143619768341) (lf 125353386082348) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956063) (lf 1144030862041055276) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967054547) (lf 5460866824533992112136) (lf 14967054547) (lf 14967054547)) (node (lf 2105533) (lf 7453277323980437848090) (lf 2105533) (lf 2105533))) (node (node (lf 14966595743) (lf 1035930175722176523) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 9371864823832450269238) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 8191093033839028895752) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 59926672416811) (lf 1144039658738401380) (lf 59926672416811) (lf 59926672416811)) (node (lf 972888033719779464) (lf 9150611991234194735176) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 991333) (lf 6493992581253686394892) (lf 991333) (lf 991333))) (node (node (lf 5436219409) (lf 126452897726475) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 1144030862041055256) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966972615) (lf 134702523662358) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795))) (node (node (lf 10404368998033136959498) (lf 109960491499572) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911309471) (lf 1144016568389681204) (lf 105015911309471) (lf 105015911309471)) (node (lf 1108007568621060294) (lf 6493920521460625080328) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153061708850118846) (lf 7453277327278972731424) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1335331) (lf 1035933474257109003) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8412580091001303466042) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070879) (lf 7674611221371986198536) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 8191264187117543702566) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 909828291207708714) (lf 90117)) (node (lf 11208532131) (lf 1144019866924613643) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 8412616119798322495546) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376104025) (lf 7969786148149640167432) (lf 6376104025) (lf 6376104025))) (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 1144040758250029158) (lf 59926672416805) (lf 59926672416805)) (node (lf 50032947060803) (lf 8043735291414593568844) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040878251) (lf 8781388846397831544844) (lf 16040878251) (lf 16040878251))) (node (node (lf 10805715081) (lf 9060122648) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841239) (lf 1035953265466703896) (lf 105015642841239) (lf 105015642841239)) (node (lf 5436465225) (lf 1103478676064174106) (lf 5436465225) (lf 5436465225)) (node (lf 991349) (lf 7674728321559367811092) (lf 991349) (lf 991349))) (node (node (lf 14698143899) (lf 119855827861556) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833759) (lf 1116998268757737524) (lf 140200551833759) (lf 140200551833759)) (node (lf 1108007568218308758) (lf 7453151213295266594824) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105599) (lf 999900283084193824) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1204357) (lf 3424567) (lf 7969903263730184568880) (lf 1204357)) (node (lf 11074289796) (lf 1117002668079775816) (lf 11074289796) (lf 11074289796)) (node (lf 12027736542807803314182) (lf 9150620990736868098106) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6913024067) (lf 8191237149027105013768) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 109955995041816) (lf 7449600047) (lf 7449600047)) (node (lf 59928551710789) (lf 9150611997831264501844) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958119) (lf 972878683977744396) (lf 1958119) (lf 1958119))) (node (node (lf 10403111059) (lf 116557561364504) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1026920777309929516) (lf 16644571321) (lf 16644571321)) (node (lf 14698586323) (lf 1103478676869480486) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 7453232285785140805654) (lf 2040055) (lf 2040055))) (node (node (lf 10805747853) (lf 918834384642424843) (lf 10805747853) (lf 10805747853)) (node (lf 106115691389105) (lf 1035947767908483124) (lf 106115691389105) (lf 106115691389105)) (node (lf 136903762026697) (lf 828747002958528520) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 7453250307880231714852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 7453367415764194721854) (lf 1409359877)) (node (lf 1035927981061849222) (lf 981901273039798283) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 9150539929242110165056) (lf 44535120453641) (lf 44535120453641)) (node (lf 134155788370084) (lf 6124985642184786214924) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 864793387331960856) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301381) (lf 1103463281693196296) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248690353) (lf 6125039689778361270292) (lf 17248690353) (lf 17248690353))) (node (node (lf 30238247673875) (lf 102258474057739) (lf 30238247673875) (lf 30238247673875)) (node (lf 855787295844155546) (lf 1117002666804314156) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 119311307530437) (lf 909823890007081008) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410180837560) (lf 7453205266386399789082) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 4228128799) (lf 864793392365174842) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 120410684874907) (lf 8191075019440519381000) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 8191246171619522560036) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 1117012562409111563) (lf 32438613270563) (lf 32438613270563)) (node (lf 110514274869385) (lf 9371864833728054919240) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720846502) (lf 6272586616372495335436) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7600842271574581133446) (lf 3441021) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703204) (lf 1035937872303685656) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7449731147) (lf 1103463281961631756) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7305658332095684329492) (lf 811091) (lf 811091))) (node (node (lf 48929945346057) (lf 136348770959404) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 1117018059967332396) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967054487) (lf 828739306377019400) (lf 14967054487) (lf 14967054487)) (node (lf 2089087) (lf 7674755346455666966554) (lf 2089087) (lf 2089087))) (node (node (lf 14966579351) (lf 1144016568994218042) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 8412697182392592056374) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810645) (lf 7010510420318724866056) (lf 1810645) (lf 1810645)) (node (lf 3490073) (lf 1071957877524906022) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3440941) (lf 7453367404769078444074) (lf 155655)) (node (lf 11476983971) (lf 954873081225707592) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 7822338323837052616762) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376005665) (lf 909828288926007304) (lf 6376005665) (lf 6376005665))) (node (node (lf 900799099506311300) (lf 3359067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 1144050653250650123) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893214411) (lf 9371900864724097204300) (lf 13893214411) (lf 13893214411)) (node (lf 15973761194) (lf 7453232280287582666764) (lf 15973761194) (lf 15973761194))) (node (node (lf 14027071633) (lf 102263641554968) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 1144050653250650136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912858317001) (lf 1103472079396962336) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 7969930269934786052116) (lf 2040053) (lf 2040053))) (node (node (lf 120409073901723) (lf 126452897726516) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751483038) (lf 1026930672914726964) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 5973385241) (lf 5903633718300100444168) (lf 5973385241) (lf 5973385241)) (node (lf 2105537) (lf 7674755349754201849888) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1204359) (lf 3440955) (lf 972881985465417790) (lf 1204359)) (node (lf 125355399856260) (lf 954875280517398604) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007486189767) (lf 8043681241621995257920) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887797105876965343236) (lf 3539297) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040468655) (lf 126450682724376) (lf 16040468655) (lf 16040468655)) (node (lf 51132727140421) (lf 9372062998708729348180) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 8781541968785162420236) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 119856096296984) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 1026922976333217836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728707) (lf 1103486373450989606) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 7453277321781414592534) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832377997) (lf 981884783385329718) (lf 14832377997) (lf 14832377997)) (node (lf 141300197744801) (lf 1117018059967332404) (lf 141300197744801) (lf 141300197744801)) (node (lf 52232909840411) (lf 7453178234893030866952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7305703376888051138596) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 2617548809) (lf 1026937272601968724) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852101) (lf 9371927879724791709760) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 7010429357724455305228) (lf 7449927751) (lf 7449927751))) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1026922976333217816) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 1103473177297993736) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753461969072) (lf 7305631310497920057364) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10256632912558071889926) (lf 109960223064108) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548475) (lf 1026932871938015276) (lf 1548475) (lf 1548475)) (node (lf 121510599237781) (lf 134703329247300) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007725) (lf 7231862351899992031258) (lf 1007725) (lf 1007725))) (node (node (lf 6375596059) (lf 954865381221548043) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 8043681236124437119030) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 828752500516749320) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 828755801064947750) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 1144034161448697946) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311039013061) (lf 9150539933640156676168) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121016421) (lf 8781343810401557757964) (lf 8121016421) (lf 8121016421))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1026932871938015256) (lf 1499191) (lf 1499191)) (node (lf 14027448523) (lf 1103469879568367636) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 7453250299084138692628) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233353) (lf 102263641554996) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691405487) (lf 1144050653250650156) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967005383) (lf 7453115184498247565320) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902398014) (lf 8191093047033168429088) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4362346527) (lf 918839882200645643) (lf 4362346527) (lf 4362346527)) (node (lf 97926681079912863791333380) (lf 9150611981338590085174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604059) (lf 7674593206973476683784) (lf 8523604059) (lf 8523604059)) (node (lf 3277083) (lf 7453367402570055188518) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 855785096081817648) (lf 286731)) (node (lf 15235113123) (lf 981894675969933323) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 8412670162993851039802) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585318752055656480) (lf 7453340364479616499720) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 106507) (lf 3490139) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 116553870049304) (lf 3288719399) (lf 3288719399)) (node (lf 120410416439491) (lf 8486529206778466173004) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693645) (lf 7305676342096147333132) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 105557411430411) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 119852807651372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912724066449) (lf 1103473179177041956) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 7453205264187376533526) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797005) (lf 136347495333899) (lf 10805797005) (lf 10805797005)) (node (lf 35738356162593) (lf 954875276826345524) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120901705) (lf 7231799291609604079624) (lf 8120901705) (lf 8120901705)) (node (lf 3227907) (lf 7010510435711887654948) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3162431) (lf 936857586492899398) (lf 1335435)) (node (lf 6912663591) (lf 1026932874555457612) (lf 6912663591) (lf 6912663591)) (node (lf 8486430125394151096454) (lf 9371846814931498893376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 8191264170624869285896) (lf 1859779) (lf 1859779))) (node (node (lf 13758472325) (lf 3539301) (lf 13758472325) (lf 13758472325)) (node (lf 12819226791) (lf 864791188308672536) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947140) (lf 9150621008329054142554) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 6124994653782087483412) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801155093) (lf 136348502523928) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 981890277923356716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1744981) (lf 1103478677137915946) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 936849887629803542) (lf 2039929) (lf 2039929))) (node (node (lf 990879889287708812) (lf 1026920779927552054) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115288670369) (lf 7379535399074901999670) (lf 106115288670369) (lf 106115288670369)) (node (lf 104576584816600607743361050) (lf 6125039683181291503624) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 882806693040783396) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 7969930296323065118788) (lf 9463472261)) (node (lf 319497) (lf 1117009263874179083) (lf 319497) (lf 319497)) (node (lf 48933166948361) (lf 9150620994035402981440) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 3449251) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 900825483422728216) (lf 3557187603) (lf 3557187603)) (node (lf 990906280989720716) (lf 1103489669972656136) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 958515) (lf 6493992585651732906004) (lf 958515) (lf 958515))) (node (node (lf 12282159251) (lf 116557561364524) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 1026937269984591916) (lf 69823350956091) (lf 69823350956091)) (node (lf 9002984002601856041108) (lf 1103500668712976446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711434936395595868) (lf 7453250302382673575962) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805829787) (lf 981886982677020730) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 9371846809433940754486) (lf 13624729795) (lf 13624729795)) (node (lf 6241869901) (lf 7453223270889304653832) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 7674638259462424887334) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 1117018060974129252) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 972891882211819716) (lf 9150566955237920948296) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 991335) (lf 7969714092754625363980) (lf 991335) (lf 991335))) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 1026937269984591896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13893198023) (lf 1103469879702585366) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 891813891221798932) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 105557411659787) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117039) (lf 900822184887795764) (lf 140200686117039) (lf 140200686117039)) (node (lf 14966907031) (lf 5903624711100845686792) (lf 14966907031) (lf 14966907031)) (node (lf 140204310388959) (lf 7453232291282698944544) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12953329823) (lf 981890277923356683) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853827) (lf 7379562422871689527354) (lf 117111478853827) (lf 117111478853827)) (node (lf 12913288357382577569822) (lf 7010528434717234380808) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211553) (lf 8191246172719034187814) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 7453367408067613327408) (lf 548899)) (node (lf 3557138469) (lf 1035937874518523976) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 7305793433487435923464) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3277151) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 136347495268376) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 8412697198885266473044) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 8781415867995595816972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 112159246352408) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 900819985864507436) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728595) (lf 1103486373316771876) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7453223278585886048278) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845205) (lf 837769595309211702) (lf 12684845205) (lf 12684845205)) (node (lf 175926222913568) (lf 981901273039798324) (lf 175926222913568) (lf 175926222913568)) (node (lf 12691900403601361141784) (lf 7969669054559328321544) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3318163) (lf 8781397866791225835556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3309887) (lf 999910180299456586) (lf 1597603)) (node (lf 127005875298467) (lf 1117004865827602443) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 9150503900445091135552) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 5534689831825006821388) (lf 6778560549) (lf 6778560549))) (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 1026920777309929496) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301387) (lf 9371981942711529554020) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718383) (lf 7969669061156398088212) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295408787) (lf 9060122668) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276699) (lf 954873077803057196) (lf 105015911276699) (lf 105015911276699)) (node (lf 102762974726248130400632852) (lf 1103486374122078256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284696) (lf 8781505945485701529622) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 990895282853150860) (lf 1116992771199516683) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9445602264933595545776) (lf 8486340043499488362550) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 121510733373595) (lf 7305631303900850290696) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 8191210142822503530532) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 7969930297422576746566) (lf 10000375941)) (node (lf 401417) (lf 1026940570868416602) (lf 401417) (lf 401417)) (node (lf 5436416009) (lf 8043699260418551283784) (lf 5436416009) (lf 5436416009)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 918844280247222296) (lf 12282388627) (lf 12282388627)) (node (lf 6376005711) (lf 909801899774525448) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 8781388850795878055956) (lf 974899) (lf 974899))) (node (node (lf 13745439023113) (lf 125353654517804) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 1026940568519524396) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564352199) (lf 5534653800828964536328) (lf 14564352199) (lf 14564352199)) (node (lf 2007261) (lf 909828290133966874) (lf 2007261) (lf 2007261))) (node (node (lf 10671579287) (lf 1035930178205564986) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8043735279319965663286) (lf 15235375299) (lf 15235375299)) (node (lf 14832853205) (lf 8781388844198808289288) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1144039659006836836) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819656) (lf 9371972920119112007752) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 827465) (lf 828752500785184780) (lf 827465) (lf 827465))) (node (node (lf 9731940489) (lf 136348770959367) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 1026940568519524376) (lf 105015777091735) (lf 105015777091735)) (node (lf 16040714439) (lf 1103489670912180246) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426501148682) (lf 112159246352436) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 140200551866551) (lf 900825483422728244) (lf 140200551866551) (lf 140200551866551)) (node (lf 999917878626533526) (lf 828743704423596040) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1153061708849987774) (lf 855785095008075808) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2617548835) (lf 1035933476740448320) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 9150449853951027707962) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699612319) (lf 828759097586614280) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 936849888971980842) (lf 155653)) (node (lf 11476967587) (lf 918844284206678088) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8486403096093294919738) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376103969) (lf 855785093397463048) (lf 6376103969) (lf 6376103969))) (node (node (lf 110510650499205) (lf 3539285) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068262641749675245580) (lf 1144040757645852683) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 8412670172889455689804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040681643) (lf 6272640659568023879692) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456905) (lf 9328558104) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 1117018059967332376) (lf 100617327796375) (lf 100617327796375)) (node (lf 5436448841) (lf 101165405528090) (lf 5436448841) (lf 5436448841)) (node (lf 958565) (lf 7674737328758622568468) (lf 958565) (lf 958565))) (node (node (lf 12550627475) (lf 119852807651339) (lf 12550627475) (lf 12550627475)) (node (lf 7084410014100092207262) (lf 918844280247222324) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (node (lf 17249067201) (lf 7453340377673756033056) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335429) (lf 3522871) (lf 8191264192615101841456) (lf 1335429)) (node (lf 15302172834) (lf 1144024265575612488) (lf 15302172834) (lf 15302172834)) (node (lf 12027736546106405347334) (lf 9372062984415078187066) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504023779) (lf 8781532959386884407304) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702699) (lf 116553870114840) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 9371972926716181774420) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089199) (lf 999900281742016524) (lf 2089199) (lf 2089199))) (node (node (lf 12013723795) (lf 119852807421959) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1116992771199516716) (lf 1531963) (lf 1531963)) (node (lf 14295916739) (lf 101166210785318) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 8191102048734865047574) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684894357) (lf 954863185621057590) (lf 12684894357) (lf 12684894357)) (node (lf 106115691389089) (lf 1117012562409111604) (lf 106115691389089) (lf 106115691389089)) (node (lf 136354006204616) (lf 7010456377123196321800) (lf 136354006204616) (lf 136354006204616)) (node (lf 3383707) (lf 7969759141945038684196) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 7453376422963449479230) (lf 2483101701)) (node (lf 1035927981531652230) (lf 981901276328181844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973286983) (lf 8412697187890150195264) (lf 5973286983) (lf 5973286983)) (node (lf 1099004218327990436) (lf 6272559594774731063308) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 900822184887795736) (lf 12953460911) (lf 12953460911)) (node (lf 114912724033677) (lf 1103464381204840456) (lf 114912724033677) (lf 114912724033677)) (node (lf 17181819088) (lf 6493974571253223391252) (lf 17181819088) (lf 17181819088))) (node (node (lf 30238650343447) (lf 102263909990444) (lf 30238650343447) (lf 30238650343447)) (node (lf 846779546229620890) (lf 1144024264971190316) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 119311307530389) (lf 1103500667773452336) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040507) (lf 6272631660065350516762) (lf 1040507) (lf 1040507))) (node (node (lf 6375612447) (lf 900822189384204346) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 9150449851752004452406) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253867210) (lf 6125057697579801018376) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 8781559996377811468324) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1117012563684425818) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013063) (lf 8043735289215570313288) (lf 119311039013063) (lf 119311039013063)) (node (lf 1108012517094375590) (lf 828747003226963980) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703188) (lf 1117002666804314136) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6375989319) (lf 1103466580496564236) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7453232284685629177876) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 139646432804875) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608588390430) (lf 1144039658134208556) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16577667271) (lf 7010393326728413020168) (lf 16577667271) (lf 16577667271)) (node (lf 69826438225983) (lf 6125057710773940551712) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966841503) (lf 1144016569262653498) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 9150566945342316298294) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810637) (lf 7231871349203642138632) (lf 1810637) (lf 1810637)) (node (lf 3162395) (lf 7305766428382346068006) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286727) (lf 3457325) (lf 7453376411968333201450) (lf 286727)) (node (lf 12013854883) (lf 954873077803057163) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 9150503897146556252218) (lf 125908377182341) (lf 125908377182341)) (node (lf 6241853473) (lf 936849886690279432) (lf 6241853473) (lf 6241853473))) (node (node (lf 109960357789828) (lf 3391835) (lf 109960357789828) (lf 109960357789828)) (node (lf 11068532859376786243596) (lf 3490021400) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410282221763) (lf 8412697194487219961932) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973564586) (lf 8781397853597086302220) (lf 15973564586) (lf 15973564586))) (node (node (lf 14027202705) (lf 102258473893899) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 102258474123308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027448525) (lf 1103478676466827296) (lf 14027448525) (lf 14027448525)) (node (lf 2007269) (lf 7453178242589612261398) (lf 2007269) (lf 2007269))) (node (node (lf 120409073868947) (lf 126450682724363) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588483047582) (lf 1035937872303685684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66526426865737) (lf 6051207670890045292552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 6272640672762163413028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3473723) (lf 891820490707484740) (lf 1335431)) (node (lf 15302172804) (lf 981896878013235276) (lf 15302172804) (lf 15302172804)) (node (lf 15503794375) (lf 8412616123096857378880) (lf 15503794375) (lf 15503794375)) (node (lf 1892579) (lf 8191246156226359771144) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 136347495333912) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 8486529214475047567450) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 7674755338759085572108) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 125353386082328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 1116994970222805036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728659) (lf 909818392046288934) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 882806692101259286) (lf 2023655) (lf 2023655))) (node (node (lf 12684796045) (lf 981884780365135883) (lf 12684796045) (lf 12684796045)) (node (lf 106115557171377) (lf 1144039658134208564) (lf 106115557171377) (lf 106115557171377)) (node (lf 104576584825608357357961290) (lf 7674539163777948139528) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260681) (lf 7453277329477995986980) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 7969885260326791331908) (lf 4630618117)) (node (lf 319525) (lf 1035944471588290644) (lf 319525) (lf 319525)) (node (lf 5436416069) (lf 8486529200181396406336) (lf 5436416069) (lf 5436416069)) (node (lf 7449927719) (lf 7231790286609372577804) (lf 7449927719) (lf 7449927719))) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 1035930175722176536) (lf 3691421747) (lf 3691421747)) (node (lf 936861435992506508) (lf 1103478674856214536) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17181573296) (lf 7453205263087864905748) (lf 17181573296) (lf 17181573296))) (node (node (lf 10256632915856673923078) (lf 109955994976267) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1581245) (lf 1035940071326973996) (lf 1581245) (lf 1581245)) (node (lf 119311307415701) (lf 134704134553680) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007709) (lf 7453223280784909303834) (lf 1007709) (lf 1007709))) (node (node (lf 4228112407) (lf 954865384912748602) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 8412616117599299239990) (lf 13624713411) (lf 13624713411)) (node (lf 1810525) (lf 7010501413119470108680) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 7453250308979743342630) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3391821) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 1035953267681312868) (lf 11745452195) (lf 11745452195)) (node (lf 114912455598217) (lf 9371900862525073948744) (lf 114912455598217) (lf 114912455598217)) (node (lf 6913040457) (lf 6272613637970259607564) (lf 6913040457) (lf 6913040457))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1035940071326973976) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448519) (lf 1103472078591655956) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 7453277320681902964756) (lf 2007267) (lf 2007267))) (node (node (lf 10330320810210796666888) (lf 102258474123275) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115691405471) (lf 900819985864507444) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967005335) (lf 7674476113383164837896) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544365527102) (lf 8781388857392947822624) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4362346521) (lf 954868683179196480) (lf 4362346521) (lf 4362346521)) (node (lf 97926681115941660810297348) (lf 9371972910223507357750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523604047) (lf 7969741112153366380552) (lf 8523604047) (lf 8523604047)) (node (lf 3293467) (lf 7453376409769309945894) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548875) (lf 3391797) (lf 909828291610361904) (lf 548875)) (node (lf 8338730055520019054755) (lf 981894679258415176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 9150539925943575281722) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585318752055590944) (lf 7674701293364533772296) (lf 1585318752055590944) (lf 1585318752055590944))) (node (node (lf 221195) (lf 3539291) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 119852807585816) (lf 4228259887) (lf 4228259887)) (node (lf 14698537163) (lf 9150611993433217990732) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 7453250294686092181516) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 109960223064088) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 125351036878892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027432081) (lf 1103475378200330276) (lf 14027432081) (lf 14027432081)) (node (lf 8121147495) (lf 8191075027137100775446) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894363) (lf 136348770959412) (lf 12684894363) (lf 12684894363)) (node (lf 175926223028272) (lf 981896874993221684) (lf 175926223028272) (lf 175926223028272)) (node (lf 5973286937) (lf 7305586267904576503816) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 7453232293481722200100) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3211583) (lf 972886383511928902) (lf 1597579)) (node (lf 30239724199971) (lf 1035940073541779532) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 7822338327135587500096) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 8781559980984648679432) (lf 1859747) (lf 1859747))) (node (node (lf 918813498284261508) (lf 3309929) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 900819985864507416) (lf 16040452263) (lf 16040452263)) (node (lf 100344237589254090412032012) (lf 9371981937213971415130) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 828744804740546580) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801122309) (lf 136347495104523) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916399648939) (lf 1026926274868150316) (lf 103916399648939) (lf 103916399648939)) (node (lf 46734814781461) (lf 1103492970789290026) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 972878684648833046) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990895282853200020) (lf 1035927978913873974) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 141300197695665) (lf 7822257256844736544822) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610379350227) (lf 6272613635771236352008) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244301) (lf 909828290805055524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 8191291225207982391364) (lf 10000343173)) (node (lf 3288637449) (lf 1117009265149542484) (lf 3288637449) (lf 3288637449)) (node (lf 4899512329) (lf 9371981922920320254016) (lf 4899512329) (lf 4899512329)) (node (lf 131407143526599) (lf 7969660049559096819724) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 3506553) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1026926274868150296) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 1103490769484300296) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 7010501419716539875348) (lf 1007735) (lf 1007735))) (node (node (lf 12282224791) (lf 119852807585803) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 1035944469373550636) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003002017000365523092) (lf 1103490773510832196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105589) (lf 7674611231267590848538) (lf 2105589) (lf 2105589))) (node (node (lf 10805829783) (lf 1026922978950807610) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 7822338321638029361206) (lf 14161600707) (lf 14161600707)) (node (lf 761941) (lf 7674584199774221926408) (lf 761941) (lf 761941)) (node (lf 3211543) (lf 855785095410728998) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1117018059967332363) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 9371927884122838220872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 843849) (lf 6125057699778824273932) (lf 843849) (lf 843849))) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 1035944469373550616) (lf 105015777091763) (lf 105015777091763)) (node (lf 14966972619) (lf 1103472078725873686) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 909828289731313684) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707987) (lf 109960223064116) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117023) (lf 1026922976333217844) (lf 140200686117023) (lf 140200686117023)) (node (lf 16577716375) (lf 6051198663690790535176) (lf 16577716375) (lf 16577716375)) (node (lf 140203773386943) (lf 828755800662294560) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12953329809) (lf 1026926277485690944) (lf 12953329809) (lf 12953329809)) (node (lf 125907571876035) (lf 7527136375461634375738) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967070927) (lf 7305676339897124077576) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 7674755353052736733222) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 7453376415266868084784) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 1035937872303685643) (lf 6778363941) (lf 6778363941)) (node (lf 56630151028807) (lf 8486529196882861523002) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 139646432804888) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921925) (lf 9150566961834990714964) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493358686254) (lf 7453277316283856453644) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10403094675) (lf 112155286503435) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 918834384642424876) (lf 136352328261814) (lf 136352328261814)) (node (lf 6107603027) (lf 1103489671851704356) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 828753600967917590) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832328853) (lf 837769595577647158) (lf 14832328853) (lf 14832328853)) (node (lf 106115691421881) (lf 1026937269984591924) (lf 106115691421881) (lf 106115691421881)) (node (lf 14564368585) (lf 8191029983444245594120) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 6494019616045590200356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3326271) (lf 972891881070067792) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1117004867103031372) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 8043735284817523802176) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076771388835266596) (lf 5682263784414951669772) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385035) (lf 3309935) (lf 385035) (lf 385035)) (node (lf 4362477615) (lf 1035927976698888216) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082829) (lf 9372063007504822370404) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936145) (lf 8191029990041315360788) (lf 17248936145) (lf 17248936145))) (node (node (lf 14295408773) (lf 9328558124) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 981894675969933356) (lf 105015911211163) (lf 105015911211163)) (node (lf 102762974708232082422267924) (lf 1103489672657010736) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153058410315284664) (lf 7305793441184017317910) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 1144014369970962486) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 9150422830154240180278) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 122610245066955) (lf 7453205256490795139080) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 8781505953182282924068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 8191327255104513048646) (lf 11074117765)) (node (lf 1400875) (lf 1035947770123173978) (lf 1400875) (lf 1400875)) (node (lf 5973286921) (lf 8412634141893413404744) (lf 5973286921) (lf 5973286921)) (node (lf 131407143297191) (lf 7453160222693544607756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 954873077803057176) (lf 12550824099) (lf 12550824099)) (node (lf 7449747535) (lf 1103496267042521096) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 6494001592850987663380) (lf 1007715) (lf 1007715))) (node (node (lf 48929945346069) (lf 126450682658827) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216672815) (lf 1035947767908483116) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564352151) (lf 6051162634893771505672) (lf 14564352151) (lf 14564352151)) (node (lf 2007229) (lf 7453340374375221149722) (lf 2007229) (lf 2007229))) (node (node (lf 12819095707) (lf 1116994971229945914) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 8412670160794827784246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853197) (lf 6272640657369000624136) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 936849888703545382) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1677795333) (lf 3391829) (lf 1677795333) (lf 1677795333)) (node (lf 59926403964965) (lf 1117019160485757030) (lf 59926403964965) (lf 59926403964965)) (node (lf 972891882211803272) (lf 9150620998433449492552) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 991305) (lf 7010501415318493364236) (lf 991305) (lf 991305))) (node (node (lf 10805715085) (lf 9060057112) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 1035947767908483096) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040845519) (lf 1103500666028621846) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7305766418486741418004) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426299748362) (lf 112155286732811) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200551866543) (lf 918839882200645684) (lf 140200551866543) (lf 140200551866543)) (node (lf 1108007568621060246) (lf 7010429355525432049672) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1153061708313116862) (lf 891813892027105312) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2885984291) (lf 1116998269764829248) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 7527172404258653405242) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 7231916385199915925512) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 8781650069469870669862) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 999900283755282474) (lf 286725)) (node (lf 12013838499) (lf 918844280247222283) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 9150485882748046737466) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376071249) (lf 882806691161735176) (lf 6376071249) (lf 6376071249))) (node (node (lf 79174032212100) (lf 3277145) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786292772) (lf 1144040758518464614) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175202411205714526218) (lf 8486457149184428113996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15235375275) (lf 828753600296828940) (lf 15235375275) (lf 15235375275))) (node (node (lf 14026940553) (lf 100064618266648) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 1144039658134208536) (lf 105015642742935) (lf 105015642742935)) (node (lf 5436416017) (lf 1103492969715548186) (lf 5436416017) (lf 5436416017)) (node (lf 958549) (lf 8191246162823429537812) (lf 958549) (lf 958549))) (node (node (lf 14698111123) (lf 125353386082356) (lf 14698111123) (lf 14698111123)) (node (lf 9371810785588751548590) (lf 954873077803057204) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 5973385289) (lf 7969660047360073564168) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 7305793446681575456800) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597573) (lf 3359035) (lf 891817192172601406) (lf 1597573)) (node (lf 125355399856260) (lf 1144024265844047944) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736546106338197510) (lf 7527172407557188288576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876195) (lf 7453376393276635529224) (lf 1876195) (lf 1876195))) (node (node (lf 42334217674757) (lf 3490145) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879702695) (lf 119852807651352) (lf 11879702695) (lf 11879702695)) (node (lf 51132458688525) (lf 9150621005030519259220) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958095) (lf 7453340366678639755276) (lf 1958095) (lf 1958095))) (node (node (lf 14161207443) (lf 119855827861528) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 900822184887795756) (lf 34638576115739) (lf 34638576115739)) (node (lf 14295916691) (lf 134702523793446) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7453250300183650320406) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832378005) (lf 954863182198259723) (lf 14832378005) (lf 14832378005)) (node (lf 106115691323553) (lf 1144034160575987764) (lf 106115691323553) (lf 106115691323553)) (node (lf 1794139) (lf 7231817306008113594376) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 828759099465662500) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 7674755366246876266558) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1026937272333533268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 8486484164185122619456) (lf 48933166964745) (lf 48933166964745)) (node (lf 134155788124324) (lf 6493920523659648335884) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1187979) (lf 3424627) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 954865381221548056) (lf 12953460881) (lf 12953460881)) (node (lf 121510062301325) (lf 1103469878763061256) (lf 121510062301325) (lf 121510062301325)) (node (lf 17181819056) (lf 828750302298767380) (lf 17181819056) (lf 17181819056))) (node (node (lf 84022336846697872777953286) (lf 105562176487468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855786745484361882) (lf 954875276826345516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 117112149942421) (lf 1103503966308384816) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 6493992588950267789338) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 918836587893719098) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 7527172402059630149686) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867162) (lf 6272631650169745866760) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 8781587017975575740452) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 1144034161180262490) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614601) (lf 8412670170690432434248) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720617126) (lf 7305604284502109274124) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 1144024264971190296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7449731143) (lf 1103478675124649996) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7969741118750436147220) (lf 679987) (lf 679987))) (node (node (lf 48930482233365) (lf 100064618266676) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251522628260181950494) (lf 1117019159478976556) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14564253847) (lf 7231754255613330292744) (lf 14564253847) (lf 14564253847)) (node (lf 14093884496544902529118) (lf 7010501426313609642016) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843104918) (lf 900825487650652224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 9371927874227233570870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 7453340380972290916390) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3522861) (lf 7674755355251759988778) (lf 548871)) (node (lf 15235080355) (lf 954873081494143048) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 9371864826031473524794) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 5973352481) (lf 972878683709308936) (lf 5973352481) (lf 5973352481))) (node (node (lf 109960827576454) (lf 3440987) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 109955994976280) (lf 1433647) (lf 1433647)) (node (lf 13758980291) (lf 9150566957436944203852) (lf 13758980291) (lf 13758980291)) (node (lf 15168258218) (lf 6494019602851450667020) (lf 15168258218) (lf 15168258218))) (node (node (lf 1204243) (lf 102263909990424) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 105557411659820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027448521) (lf 134702523744288) (lf 14027448521) (lf 14027448521)) (node (lf 2007253) (lf 6125039690877872898070) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539877081226) (lf 126453166161972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371806279240076607646) (lf 1117002666804314164) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 48933972287513) (lf 6124994647185017716744) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 6494001601647080685604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3506491) (lf 936856486981271620) (lf 1597575)) (node (lf 3691307043) (lf 981896874993221643) (lf 3691307043) (lf 3691307043)) (node (lf 15503777987) (lf 8486403099391829803072) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 7674755336560062316552) (lf 15504007363) (lf 15504007363))) (node (node (lf 112709673787525) (lf 3457381) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226795) (lf 139646432870424) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 9150612001129799385178) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 5903633724897170210836) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 126452897726488) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 900825483422728236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14698569923) (lf 1103492970520854566) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 891813891356016662) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832279693) (lf 981884783653765174) (lf 14832279693) (lf 14832279693)) (node (lf 106115557171361) (lf 1117019159478976564) (lf 106115557171361) (lf 106115557171361)) (node (lf 104576584825608357357961242) (lf 7969687068957837836296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 7674638258362913259556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 8191246189211708604484) (lf 2483200005)) (node (lf 3288653833) (lf 1035944469373550603) (lf 3288653833) (lf 3288653833)) (node (lf 44535120437257) (lf 9150611986836148224064) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 7305577262904345001996) (lf 6912794663) (lf 6912794663))) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 1116994970222805016) (lf 3959857203) (lf 3959857203)) (node (lf 990906280989769868) (lf 134702523547656) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974965) (lf 8191075026037589147668) (lf 974965) (lf 974965))) (node (node (lf 10256632915856606773254) (lf 112159514787884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1117004865827602476) (lf 1564735) (lf 1564735)) (node (lf 9003002018649834406084) (lf 134704671424600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958573) (lf 828753601236353050) (lf 958573) (lf 958573))) (node (node (lf 6375596055) (lf 981886982408585274) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 8486403093894271664182) (lf 14161584323) (lf 14161584323)) (node (lf 761947) (lf 7231862342004387381256) (lf 761947) (lf 761947)) (node (lf 3277077) (lf 828759099599880230) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 1035953265466703883) (lf 12550791339) (lf 12550791339)) (node (lf 119310502109321) (lf 8412697192288196706376) (lf 119310502109321) (lf 119310502109321)) (node (lf 843877) (lf 828750301761896460) (lf 843877) (lf 843877))) (node (node (lf 2214731785) (lf 3408255) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 1117004865827602456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966989007) (lf 1103478675661520916) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 7674638249566820237332) (lf 2007251) (lf 2007251))) (node (node (lf 10330573015638421438472) (lf 102263909990452) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200686117051) (lf 954863182198259764) (lf 140200686117051) (lf 140200686117051)) (node (lf 14161600663) (lf 7969624018563054534664) (lf 14161600663) (lf 14161600663)) (node (lf 141304358887647) (lf 828753601639006240) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362346513) (lf 954868679756480523) (lf 4362346513) (lf 4362346513)) (node (lf 97926681115943860034904068) (lf 9150620988537844842550) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8523603999) (lf 8191102041038283653128) (lf 8523603999) (lf 8523603999)) (node (lf 3326235) (lf 7674737338654227218470) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 972878686393663536) (lf 286739)) (node (lf 1351717) (lf 1026930675263766600) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9371900854828492554298) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585318751787155488) (lf 7969849198544423469064) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 352267) (lf 3211615) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 125351036813336) (lf 7449485359) (lf 7449485359)) (node (lf 14698504387) (lf 9150621000632472748108) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 7969759128750899150860) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570224147) (lf 109955994812427) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 136347495333932) (lf 136902151184567) (lf 136902151184567)) (node (lf 14027399313) (lf 1103478676735262756) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 6272631657866327261206) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832378011) (lf 139647037456436) (lf 14832378011) (lf 14832378011)) (node (lf 175926223028256) (lf 1117004865827602484) (lf 175926223028256) (lf 175926223028256)) (node (lf 8120901657) (lf 7453160220494521352200) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 7674593222366639472676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3244351) (lf 1071965575314260038) (lf 1335443)) (node (lf 56628540203047) (lf 1035940071326973963) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 8043699256020504772672) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 7969930263337716285448) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 3162479) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 954863182198259736) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947084) (lf 9372063002007264231514) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 7305586274501646270484) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 136348770959384) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399583387) (lf 1116998268757737516) (lf 103916399583387) (lf 103916399583387)) (node (lf 48933972254741) (lf 1103500667370799146) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 7305766419586253045782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990895282853200012) (lf 1035927979182309430) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 141300197695649) (lf 8043618185729653817398) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610379350219) (lf 828750301493461000) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 7453340379872779288612) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 7674755370644922777670) (lf 11074084997)) (node (lf 401445) (lf 1144030862645379156) (lf 401445) (lf 401445)) (node (lf 5973352521) (lf 9372062987713613070400) (lf 5973352521) (lf 5973352521)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 1116998268757737496) (lf 12550856883) (lf 12550856883)) (node (lf 5436465227) (lf 909801899371872264) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 7453223277486374420500) (lf 974947) (lf 974947))) (node (node (lf 819742003734659206) (lf 119856096297004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 1117009263874179116) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003002018649834291348) (lf 1103500669249847366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105565) (lf 7969759136447480545306) (lf 2105565) (lf 2105565))) (node (node (lf 12819112095) (lf 1035930177937129530) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 8412634131997808754742) (lf 15235342531) (lf 15235342531)) (node (lf 761933) (lf 7969732104954111623176) (lf 761933) (lf 761933)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1117018061242564708) (lf 26941055131661) (lf 26941055131661)) (node (lf 936859236700815496) (lf 8486529204579442917448) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121000009) (lf 6272631652368769122316) (lf 8121000009) (lf 8121000009))) (node (node (lf 5436088337) (lf 116557292929035) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 1117009263874179096) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040714443) (lf 1103475377260806166) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 936849887495585812) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845061103626) (lf 109955995041803) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911309487) (lf 1116994970222805044) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577519767) (lf 6124985639985762959368) (lf 16577519767) (lf 16577519767)) (node (lf 1153061708850118878) (lf 7453250305681208459296) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 105563922088080) (lf 1035933476472012864) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111747289283) (lf 7822284280641524072506) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114587355) (lf 7453250292487068925960) (lf 17114587355) (lf 17114587355)) (node (lf 3277089) (lf 7969903258232626429990) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 7674737344151785357360) (lf 1106053)) (node (lf 6778429477) (lf 1117002666804314119) (lf 6778429477) (lf 6778429477)) (node (lf 12027628456416746422278) (lf 9150611983537613340730) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6778806339) (lf 7674728314962298044424) (lf 6778806339) (lf 6778806339))) (node (node (lf 1400971) (lf 3342687) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 100059182432280) (lf 4228243495) (lf 4228243495)) (node (lf 59928820162635) (lf 9371927890719907987540) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648386740299874350) (lf 7969786150348663422988) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12013707411) (lf 112159514787864) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 954863182198259756) (lf 16644513974) (lf 16644513974)) (node (lf 5704933443) (lf 1103490771363348516) (lf 5704933443) (lf 5704933443)) (node (lf 17114800375) (lf 7010510428015306260502) (lf 17114800375) (lf 17114800375))) (node (node (lf 12684845197) (lf 864791188308672523) (lf 12684845197) (lf 12684845197)) (node (lf 106115691421873) (lf 1117009263874179124) (lf 106115691421873) (lf 106115691421873)) (node (lf 16711885013) (lf 6051225685288554807304) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 828755800930730020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3350935) (lf 999917876880851032) (lf 1089541)) (node (lf 819750800901554310) (lf 1144026463994478603) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 8412670166292385923136) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 5903624713299868942348) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647179) (lf 3342703) (lf 647179) (lf 647179)) (node (lf 4362477613) (lf 1116992771199516696) (lf 4362477613) (lf 4362477613)) (node (lf 121509793849541) (lf 9372063008604333998182) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248936113) (lf 828747003763834900) (lf 17248936113) (lf 17248936113))) (node (node (lf 116558232961156) (lf 100059182366731) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221098) (lf 1026930672914726956) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 102762974726246480931749908) (lf 1103490772168654896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445854497302812229816) (lf 7674728322658879438870) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214846491) (lf 1144014369366392843) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 7379562420672666271798) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 122610245066907) (lf 7674566185375712411656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 7674728330355460833316) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 8781650087062056714310) (lf 13221601413)) (node (lf 25841543503907) (lf 1035947767908483083) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912455614661) (lf 8486421118188385828936) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 6051225687487578062860) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 981894675969933336) (lf 12550824083) (lf 12550824083)) (node (lf 5302214727) (lf 1103500665089097736) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 828753600833699860) (lf 1007699) (lf 1007699))) (node (node (lf 18143619768329) (lf 126453166161964) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216672799) (lf 1117012562409111596) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967054535) (lf 6124949611188743929864) (lf 14967054535) (lf 14967054535)) (node (lf 1810621) (lf 7674728324857902694426) (lf 1810621) (lf 1810621))) (node (node (lf 14966579355) (lf 1116994970222805003) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 1810651) (lf 6494001586253917896712) (lf 1810651) (lf 1810651)) (node (lf 3408153) (lf 972878685722574886) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677860873) (lf 3424597) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964941) (lf 1117019159478976523) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 9371981927318366765128) (lf 1663051) (lf 1663051)) (node (lf 1621361843396968520) (lf 7453223273088327909388) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 11879456909) (lf 2952986635) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 1117012562409111576) (lf 135802102669479) (lf 135802102669479)) (node (lf 1712209) (lf 1103472078994309146) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 7453340371076686266388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 116557292929076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866527) (lf 954868679756480564) (lf 140200551866527) (lf 140200551866527)) (node (lf 1108004269683425430) (lf 7231790284410349322248) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1148553160883421374) (lf 909828290536620064) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2886000675) (lf 1116998268757737483) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 7822320309438543102010) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 7305703361494888349704) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 7453277332776530870314) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p35817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479e8968858a3cb02540bd51e3821a477a8f0c85910cb236c43251df813e0a94071485b818a1ef43e088d911961e9c42d80830012107a8eec077054e038a8edc1c9012a0454176913aa3b3126c28451d7808202b28eac10f02ed1f1606287c5113a22f435051d189ae01ac1e491d0a3a701ac8e8c443084121ce46c88730a11473e035844308491f1e3e380c4a39b1d942f951cb8eca0d9a8e4c54d0b490526035815f0291471e12282c905d60e441b051c585d608fa8e1c79d0849470646d87e7100246fe135801702ed46f63de80c4918b238446286e8a3770ca41b051b980d6011c22a8082a36f01ac0af814ca36b1d941b24839917620e23c8c115038e025c19482ed02ee466c89f87e88f1f007406287910f1d46ce44e8806a35b072404a91aca363232c42851af8236459a430c83f10c146b61b08177107622743f6514fa29e03128d5c05d2353081411151a78f7e03123ccc329018a1e640bb51a587660c8a8d1c2ab0d89468617c83bea26f080c89b519382be464a8cfc06b01ce02a4041919d8f561ed28cdc115028d09961948264a23301dc88c5199857e0e6a8cbc35307294656477882991c220a28c9c06b01de07040f88147232344fc3fa518f917620128c6c879107e1eea8c5c267231302a48c3c807113a1ee28c2c0ff0591460e4688844a30301740dc517f854e08fa8bec753119e238446f517b8196035c8a247358e0614742c885d10e6944661539118a1934324309517991de2236470888ca1fb44fc4014827a1fa209a468c8d311a145de3e280c4a2eb167c191487d91c221f28b9c709059e0b92881c3952206209a8b8c2cf05c545be16a835b065923ae47688eb22111f2e3e588db0f5145b627880e2a2d713f430051698406088a8adc70922b5459e03a81e105f6055a8adc2cf22b54596062879110011ffe46c87fea2c703ec04347f991961fe28b0c7f50f57232c3d5515f80da05228aec15f03e144ee036913aa2b70b8c879832ca2b323b44135157821607da859c0df071d1ece02a90b28f4b236c3d9476b8f4a1daa8aac7030f4a44228a9c8db100145460df80c50156453e3de88d90f614536029805503711e7643080c50f3a1f1a8a5c7c101894526465885aa28f0f24213514580aa021a8a1c0a1228313ac071513da27a031289fc8cb0fad44f63e190af028d44ee06287c10f2b1e543eb814ea273017411147d391b21f4a892c06d22494476062911d0f4d44de159807705f208fa89ac8bb0fd544ce22f8412a2630e440f8512f838e051a896c8db0fcd215e46c885690d3136403881cb018a1f043ca885b083d1e663f3879191b61efa007c1790fce1fac3c887990f7e21a4062800f090944ae1d3838aa2530e4426a81f1018a44743f8512781960b22892c115224703143e087950fae0522890c11b02ad1f663ec88bb0ff5447e3e988d90f4d1ff646d87ca8f371e6c3fe422d80a6021a112c225004a08b20c7c09d0246063a88ec8d90f79446e03b82b32233080c11f511780e6023288ac54d027d444e01391118076088a887c05921091e9647587a511bb23743a9510d8206021a1c4c09d031d0e1e1c480dd070d20963c186ab0ef10ff638783fd0bc2153a3d1c7a3104943ce8798826a1a7083410786fe8f430d342f290d28e6b14ec44187350f422352885c0b109a544263898816902b238440a510785720e5287bc2d9007918563a9861521ee237a39fc7250e161e2418b873e8e771c2c3c3873aa20b429c01e51038f4a2102880c71b0ed543fe0f68396a1fb1e944208396a1f7210440fc8ed103d43e643e90f791c2228a40bc7450ed51e7e40b83970f3e211287ac8eb21e723b440950f18bc61d82877c2e521531d4c8548816a1db13fc36250eb8e061cd2874c5dd0ec1439e3c490daa1cb0b3411982ee918f231c37450e38a2a1b2a43fc8d310fd438638f87788fc71e843f150df90f6222e476888aa1bb042416450db8e161cea86cc8d3102d435e1df90d5858e0b1407150d383ea02c40db507b8dda41ea868c34d0ec1433e1578272a19b177424884caa1971844864c8d111a62292320c70d0c81431e3c0873ca18b1c6c1aa82eea187008c01c8410a183081c1028344a17f081413950bd86de0d0285dc5730ad604b285cc073020a021a848c3d3212142de85b8e37088238aa85bc457088a38a23a0c7230e8120ce46c8832a16b01e43968432a16701cc081808880030024002800109b210fc20f814921632174857c8bb0fb142b606a80db007942ae3a988ad2153234c47150a7840e082437f457b8e5a15ec03c84f308654296391873aa14701cc08584710111428636286cd0556427e27e80e2a13b1bcc37c857c8e871e243a1509b820642660398086a12f040c039846f011142563858742a12701cc082808aa123028427984988b03160437a857aa11f15f42bd872d2119420e05083cd21054236276807908be0f2c219508b83b242262778600a10f01cc276846708654216039810708da0222841c4b909d61262840c753072a237c4708842a0ff1c5c2cb8734a0fb1bbc83dc34d20f317943b050778b5a41d63a9888b11da2372839c20b04e541c63a385d30d2e41be1438753101a2304472506d8b9e16ba835c8cd20d323b447550678e061c5c39a45278a4a149c01e50658e061cd436d82e2a0c71d2416a83510655) (ReplayFast.packedGroup 6 0x1d4e474875291c7239c3a948df91be1d4a464c8e50ea5230e47187528dd32324374479791861ba200ec79700391e4e3c9801c8f1b1e3400e50738652072414d8360a08b0454036912e9ebb06fc8e24f0d80ee45fa403c70922e1200604f90ce8f7f1c2c8634795813e42fa3a1c70b0e8512660508498816b026c05a46438e1a190a11fc077047d091e03b8246848701dc121424180ee0902122c077048909ce04f82728e7b027c83945518e1e1542219c0790865055e03a8156811f01cc04746478e1a191a322c70d0c89155e38785568aa71c3c2a9454f8e1e153a2aac70f0aa9022e039808a86c71c2c39e41b38e421cea062c0572125023602c909681130adc8b64087810e02247f390191eba40240378293012a07fc0d98f85037e03d41b18ea704ee099c400880711b622743df87b9018a02a401f8041009a02347094363a0321e5490b41b3a01207fc7ae809520320a4c8218eff03663a9c07582770092462a0d9d21902f701d47864089810e01d40448363208a3d647008fd11ffe3a7404a81c900d60a7c19481ff01ce09ac400880711b622743df87ed018a06cc0bd5045a08a46fc7a85045a31248740ff824f052a41146b55189812a0a547e68de923123a2a890c0971d163b9413b81132429410e0ea902580ea44821b1c089010e0d8c7ac8e011fa23ffc04a81c9065201ac14f81ff04d6200440388db113a1efc3f690431ef203bc06291c51dda046c04a807502f7055c0f190250bd205ea8e2c09523e5410e03a81d52086055a1b1c08906c6470690e8fcca37718cc01e519190322036460880c86c70224043919123760d8c8dfc24f1b550d8e0ff806f012e0a5403a832904d6200440388db113a1efc41a87ed238246fc08d8157049e078c0e482951b7a38cc07a8393018a0d8c2f8817aa3830a540ff81130fcd46fe1278d82a377025c14a80751bd23d447b980f103920ca41c991bb1dca046c0ab81e31ff2470403587bf106a03142f68362a37705943ebc7d703e14646043919103fe075414a807502ae043c3f38f5b03aa341c0d481ab01fa07dc1db8760a3230224886c25b1bd11fae04b81770fd622ec40282bf04d10226043807501123d647e88fff012a0724194829f03fe09ac403889d0fda06cc3f38113221a3bb28b1c07503aa055a0d9c09523a902260438251011106c60d9875f036144368bd8156a10b1684852504581d609dc4285043821e1f9a428c097065209ac403889d0f721f9c00280a8902301d40ea91c48fcf025c0e48329241e05da044c2951f9a3d4404b81c9065202247b980f50f2a3a2c13b881104d11f5e04b87f70fe622ec46d88050fce46fa3cac05300ea458a044c09700ea07540ab80370062008c087811b1dca022474580eb04ee01243eb408980ea040c04484350206025c0bb87e90fd6232c45d8851100a09ac00d800703fa3e5405a849b045618dc1ff83eb1fd5021e3ca80871fce40647ae90091e7201bc1498095038e07fc8868f8501ea4844753827704ce200440388db113a1efc3dc80c5015200fc026808da08601cc046908508c6411c26c9044a21b0924806d1f51f6d3c36029910c810f021c7ac8fd11ffe3cac161c09503920ca408a806f053e07fc176921e810f0a54908921b00de0b0c7a98f271d2a03ac1248fa300ae47d47bb83931e1a0584808809500e6021c046810708de11a4807900b201a12bc02684d922a13c360e4919b232207c2161c295012e07fc1618f0d1cba072419480eb04ee09ac408c807113a1ee43f680a9000a05da161c1ff012e0a5491091bb1cd23d0c07582770726099c40088db10220b0a8ddc2ed039a07fc04b8295065209ac40088db106a46ec1c8839306323dfa910d2210492426c02b8f4ca4430bb40e681ff012e01bc14a83292441486e14a8fcd1ea23c8c745809703920ca408a8277242b09a4403889d0fda05da8f5c0f523d5466e0e4806f05da466a908c05301f642623cac7952435481e04a92108f2b1e549038fd11f9a3d4479180970652072408a81770652025c14a87eb11762014135913983f207f489c8f94a42744ec0a785f10fb620ec1b3520983463b92903d20924260a7c04a81c9242a0ca40ff826b1002236c41a91bb240e0e4418c5215a43a3ffa3cad21b0f2a48247e88fcd1bd23d447458295012e462619480f1008209dc3ebd18904d11e5690a921b012a07243eb8fd11f9a37a47918e8b052a0ca4035811504ee1e5413447d783920254037829f0fae3ffc795832903fe488608a921f84d61e563ca88028faf0a7c03781c9012a487419481ff04d6200c46587d7049e365c08a814ea43b093c6fb4837a27e20da90dcfe72433406490bc24f1c2548567a892139b56093c7ac521182fe483e8c7826aa41b1804905c5290b951df635287830ef9463e8c787eaa4130bb4795824f1b2d20ee44e883aa40f40541278e0aa40b3f6c1768f3090d720fc435520380ae42e23f2c8d90fc9480604e81df23dd47fe0ea80e2a3fb00ec20b51fb885a15fa8b2d16504d547e60398057011547de029909a8f871f0c06251f580ae426a8f9c11302ed1e460378790a3e3043427680e2a3df04348f6c4ef01c5453e8a780aca38b055c011910c8f9f22ec3e747c180d6031403587c111961f5c8e28146a3d70e4c0f851e9812e44ea439c8570f4d1ef606288730f79)) (q (ReplayFast.packedGroup 6 0xdb4071509f8d861d821d4c2a903ca47ba1cfd185016a0e7c1d49078a04707947bc50218c5a1a3a80ec59d07fb14841fe47d7837e1f5a80dc3c5083d406635380e2a02b426402a81b0801b01cc11640018002003480a408983c201d40444fff84d210527e8c5d90ea53de615b909e9c03189c34740878f9a1ed2000c087238200347e88fff247e00047004f2b8fca05e2000ce9d1fa20a647ac8f7901d21ee47d6809500de015c0d891af1e56426488b8107204200040b0902308de11a480d901d009a4902000c0572132041c81080cd222e45ec07481bf2032490c026901b08de118c81180012039490e05584af0446089480d8037080604fa920c4af09b2425a3dcc27b0f7148fe70083a5247b075c91dc10303ed0036128800ca4730b3c1955237895e02aa91ac46f222d48ce3d392318fa64482006cf51001a3f328e0d211238238047e8522f807608a2916c2e3102a48ae4218394a453457c857801ca44313b428c51c1a42247041289220a44f456446e522587961042911c03b082548860068f50a43f14dc09c521d8eb21b3290dc5731b2d486644e869ea42f136c71a87751c65485640181c7022a1faa909c0fd03ed483e0168222a3e7075c0fb51f1864a0e128c7c177231e09aa8edc4fb079610ca8ebc03704454756385831ca3a7015c84c51cd85d60c628e3c64f237f0f1421051bd8346360a8c3c7290eed45fe0f09024a243071c08a915ea21b012405450ab87fe1902852c5110d990f3e855863c801b021c1e78f73001a4432434d13f029100360068fda84cf02a40038266801b03d40df829124223a2c13b87b91f2a015c00691172132041c7fa88691dca46bc791806d02c23fdc23784691fd63fb402684af09b24292434c43502b2059c7918ff708de158c2348feb1ff23fb41e28868801b0a4407a92111d1609dc3dc8f9500ae06fc04b800d235e445c8bd90991e460334083806d1fea40640548007009a099c7f5915308c6469c26c8feca03304540df87b50f621edc89f87e50fee051c0bb81f105d60c941c88384801b0a4407a8e8b04ee1ee40df80971dca4484089804901521ed43d887cd0fca1ffc09c813702f2099c28e85d1100e003440988a91ddb222c2f485ac9a87040426280b49a830f2c20a47b9809607f4054918704cd0f3e14883cf1d1609dc07587b922191f9e89f915e8f73467c772804901521ec43ff826703fa47d47ca45f18ea621241cb43cfa3ee4432134c3d1079e1bfa043c08705d609a403787e722fe40647ac8fff1a82350c74e829b0652072404a81ff04d6200c402915323661fe489a88390f7208e41b387191dda3de407491e5212621448d385f1000a09fc34d8767015623bc2e988b69ddb40640ff83131dda467c70051ad834e1d828cfc1032317015484c518991c6229c308517f84a209a28b8c10b0a3145be259887190e2238a3fdc7fb215e053a3f3c26924221f9c700c2531c01456e0af90448fcf484413487e72439455639883148fcf09a490880870fce485c0ff829305d6093c6de8dab07260ca4839915184d6453e8a98834a28f1cc418647e7a42e07fc149824f1b56068c3f381131b05440613588030fd744fc0a743138226424a185c30b0dee0c4a134c08705d63d447f38fcd1fa20ca414d87eb1d1609dc0758269100a46cc41c87b920e60e4c7b991011bd2451602080a8a25f04540a751019d1603ac7e682771ea247d47ca81fd10a11fae7a88fe703923f3414d83291fa2021c17587eb1ee60e4c1b0883522a609ac00b91ac8fd748247a8811303920a6c19487eb23591f0603b87c0a19f01dc8e350c783a2484a85fc1cb2249003e04c800e90d30254434485185362142852c093229d1dae3a2876aa12f03a48a8457b8af615f2849c29b0fcd099604b8264a10b13a48e6506d853e476a476c4e1228d23a63a2915491cf024c8cf48e58e1642923a0c70b0e8108b6082822c91c301e48f841498382052246fc4d923a5236e04991d691b31d248ad48d38e9245ba465c0610445231e3a29100810701ac04145b18e8e16c22d6c7470b5918f6382863c82ef02540bb40ad812602b2133c09704cd05e604a817882ff02540bf442380e2108a210c071084102a604980a8890f0264243441f80e2107a213c071084d10960388424847301bc11c414f80da053a0a5c06d02950536036814c828f01b40a3448581321212055c09301550b9e38482e685cb1c2417242e98e120ba229ec7070a79150638385408a7f1c1c29f453b8e0e14ea171c70905c509ae04b826a8913026424447678e8a1d9a195c749065516ce3a385b28b5f1d1c2d748c18e8e41b2198c74906610cbe3a4832e865b1d2419645398e0e14e23b4c7450ed11db63a2876c84d3025c134417d812a05f245fc70b210922f603a91449177234c463482391a6208a3f0c8d30fc122b646988ac916f238446f486d91c221b2404c8e110111e4e46587928f9b232c3e648a991b246f23c6c8d90f19218e46c88b690972364431484990962122418c84b10612076425881c901f212c40748a79152229a449c8a91125220e454888290e322a4438486f918221ba457c8c1115d1e5e4768796907f20fc45f489f907e227a444c83f111121e641f887890ab20fc42a489d913a22f245ac89d1169226e45d889a910f22ec44347f791761fda427c8db109d) (ReplayFast.packedGroup 6 0x40ec77281090766068c7458d2f23e63f9a697c3b31a5e0a6c3dc8f9500c20c6419188cb044a1c9401b8209214e04fc2a38640a07704240ad8fdb1e460ecc7c24799812e0a6c3cc439f80023c6c1cf4d35812e0a6c1949164873f000408c92031f2a07f40828f511dca044c1cf8f7302b23f6c79190931dda3f9a1cfc00124063e547728f5103fa041418985e91fcd04660008119073e40ec6fb80ef01e6039c7bb900f1d2a34d481c503b873e0464000903b1eee03a40068e94a37b47d41268fa2a0770e7c08c80e5000240ec1d99002a1fb06b484f4ff584d210421cfcff5073d0ec61dc83b10ec140e60d581a9213d3b362768432873f04641cf80011d9a36ac0068e6901d23d0c7c5d1f5049a3d32766c11901ca000476690fd20723c6c7c5519b827e178c0db51298a42153a87ed03921f93e2e6b580e90bd236f2756cf8b01d203dc7564f8b9ce203b47c550fd81ca17a40d85039a42240e47054ecd82320004766912921fa3c6c6b580e91b7943f68948ecd073e046405d80b9000200346de81ff1c260ca413588051072200c3fc91492126006487e811b233608e483983910c9a38d41559184a3370bac119815703c638cc2138e270ace182471851299d9a00041cf8119225246468cf8e0aa25302e40728f1b076643f47c2c1d503ed3b361cf81ff023200048989129001a3b3408990931d4e03a47c24ecd9d9a03a47285129873e34c40009129023145ee39d8322a263384c1898d82a2530ecc072903aa1fb07fc7098d970652466c87e826a82330e7c1298118a08b11a40455015a3220a1a08cc119000237dc8018105202a40ee92382c8a02b003408283b3202940e61d182a9230940c61d68760a053010422784af201b020c7fdd19d0155046608c8ff584a60e7a7bfc3131dad21460f181568faf1afc3b04119873e000408c87d710a236aa798c6b90eed214608282a910a20b2278dc105231521461d18f5a8faf0a640ff87d701960414084810d1b7a38bc0df885119b7365c70591af19b6360c1928113231d21460df82a9053207fc04b806f022a463c1928851070a0e2c1759045215e1f0c789c4dd242d21461d18e0a8faf1f5c9218e0a8faf214405185e90fae22f40d84eeda2ce1ffe01190988faf17a414c92430f721f5c0f28f311f6a03147bf87ff2072182481d47ff8532025c234903b2062139485f47d78bd20a6492187b900e61f5c010803304463ed23ebc7d705520a640ff809700de038c26a88a9234e1fc48a9826b064a1ffc16491311e253976313864099b7078415483a305f60e1266bc6a50d19214600692431d411ffe14c809700de038c26a914b227e41141758f7f01c644a41c247d7837e071c789479187160e341a592448bd30e9c8e04119873e0a640ff809700de000408c810501fe04240868dab1c2635ac3eb8e2f0652463c13587ff000a454c3d89255234d04661cf8299000204646d5827f801a39a43dc92031e9904661cf829903fe025c03780010bd239743eb879119ae336c7098329212621443ff826b000a046413f87b1100a454c05585d7226a469c46e8eed23c91e4614c87b90f22480c7db479185321ee40ff83130f223c6c45e92031dad3c6e9018f1a9cbb0a640ff809700de3974709832903920c4c3c8826b1b06365c401880522a6410c3fc8839234e0bac11c920506ce1a6c71a82ab0591397614c87b9201a07fc1899203233e3b5a2f4c39f053207fc04b806f00023fd43eb8e5d1c2635ac1948791013609ac6cb880522a601d489a91a723ca13542f48e3303c615cc0718e270556139c71a4e5d873e07fc8bd8e5c9feb0e7c0ff8ff51c2635ac849811323793fd61cf81ff23ee397675390930f22044c72e88bd1ca134c681481ff2126044c77a4d2d80ea47fa3ebc1c9037e3e121cfc0011ea23f3491f8de9073e3a2c9298f730fae0a747fd81bf01ce01046988d2d24a21e9c3d487e50f4a02a4055827f04c2175c0bb91e511ba1b0408c888b1fea182c2d647d780023d4491f8de9073e3a2c9298f73037e039c020806b012a1f5c0868ff508b6020c3d387a911521e9492ac50101551f5e00087d723820e8c7ed5253800249343eb525181061b0422d8ff4a49f187431e524d874e04248e04feb853a452a3ebd23f1bd20e7c74580e700823f347a880011fce0a6c19487ff0f621e9c0558083093610d422d8ff51fd604347b987d707220b24925c0e10a313fae91f8de91f9a3f9c14d839f1d16039c3dc8f9500823d443ff87a701061ec40558feb1dca116c7fa84350936072403580950002042492580e109aa0b243e188392409492e08485189fd71ffc3e48113062604e40fc83e1044601947f5520587220ecc83982eb2086481289cc7850ef10e7e91f8de91a5e000407f9139055209647ca805d073d44e67a88fcd22723dcc7f3829b247e37a407783290fae0e440009185248f0aac346513980023f347a88d2f03463b9489c92471fcd44e60899139212549262f087608fff0ca414d87e50ffe490400b826aa48f075c1d382a9035206ac3b08783248d490619481c902ed48fe7a8800122f648fc7b992411fb5491e1c5838d248b0b5c1a252419d1603a40828fcd24823f9c921c3a32381490614d87b924063e5291fcfdb233e3b940828fcd076647d47ca81fd06263f9c8e0c2a9059145ee006800086db))) (q (q (ReplayFast.packedGroup 6 0x412452f89f90bce182c24685db0a46171c2a68199032239ca246c4ff11f2024404a80930bc63aa42a285c70b8a04742ce8a1d0a0a19dc51b8a6f09a61234320805b0c5600f24fcc4ff096e2a1438990eb119a235483488a70ece184c34c86c512621e2c0f689f8a09312dc5428713012a02642f58eff0b613d863ac86c49d533aa40cc8f60a077402452783df20761484823c5e30a9d40ee2268a1d20121674527500f8bd616c2805c0950132146c29185b314bd402627f812f0b12404452f9009114621f42a083df201e433451b5009825e16248088a5f20164022808c09501323bac28e888f10fe14ea805c12f201627642c484b7150a1c4c7fb8095012e20a443e853b0dce0cc2805c5df0c1607a42c484b7150a1c4c1a58189036e016c80590eaa01f0f7c1f38e5d14dd402e09784b7150a1c4c47c8091119e233443e90690a76205c28d834f0b960d0408f82dd092e00f2804c589025e12dc5428095012e184c2f385eb14be14a480488cf105221f429d86e71eef177c1988f770b8d40262c484b7150a3fe638990ea9fef233c8754fed8f161d827e6c8a3114a21f47d1c8d10a761b6487544b78f0612da7c5c13d0aa93dfe315862900793dde0c489d89ee706247a1c5290b8d3bae2e88eea905f1acc07146d3a3060e5a368c58521d512de36884b70bca28dc34b895c8da312dc36889d906961d8438686d28da312dc36886d394de1a544ae46d18da2293c25b8751012a026404b898d12ba0b3c34b8331146e20bc31386a511261a24775849114bd1b4625b87290e1e1d841a5895d0d2e1a5451b8a6f080e189c35286450ef21a2c1578794896f02540498097096e17342ea8a4f0e1e1d841a5898d12ba276416783311e8620b225bc4b70da2297c36989d906961d8437781890bee171a7b1c7530daa43aa7a1c80d1e73086c14547018c4e190a369c6d30e92025404b898d11ba0b3c8ac83308da71c244c646d18e8e12dc394809501321b4c77585b10b66293c2f386d10e1e1dec3b0834f244e3ce2369c095012e2254445883111ba1b4c38083310ec20d2c4ec4f39812a025c1a5832f13b112de04a80990126178c2ef85e5149e297c51b8eeb0d4a224443790ed096d3c9e35287789e470b3c19845a38b461cea789d17d21d53bfe44788d121d53bae28e85b29d73026c07e80e29d5b008c1114e8b8ebe132a71ac5dd0b950d9e19483669c6701841144e138f4a21626fbc1d9021647b26e9c06d11da42c40a74d318fa61ec2697c70d0451336e316868899b345dc41d8360900b011c21e84210f7321cc04145f58bea0e7e29485c484ff1d5c2dc86010e521de2133c6ff214e00f4314822a845b07341768146823303b402684af015900363d2915304cd00060008119001a3f3411682531bed06a60d48760845b3d4c8de8f772006480c7d1810500e602540378f1b045a3bac84c808f1d2a059c0ac804f004601648088f2722ce158c805847108d240243dc900f053e12bc84b400d823209fc03f800c86270d2c1a242c383aa0b0a006c27f00020c4c0068dab1e8601cc074822d1cd10036189827f073e0464000800d100a3c6c6de80e91ad606bc78d8cd921f9201614c81ff19b601cc11681b0801b0c4c13f80011d5a34bc00680f71c5d0c4e4028313232120161898f5b062609fc072839f1a620002189c39f06263e2c6d5431380020ecc13f80e51f0a201413f80b701ca0e7c0ff811900020ecc189919f1b2e47cc08a8e1286270ecc1898dd303ee075c89885e988e2023a189ceb90bd20c4c79c4dd3822a424c2f48eff02ba4122402c27f000220140f480f71d5a0034717480584fe0004697880504fe374c000480584fe0004697827f073e20140004e13853207fc709832905da4402402c0e50bd220126e9cf1b1c5e03b40d18d6a9a5f36f40068eac900b07fc69780ed226247dc72883131d4d09fe1cf825304fd200e31a91ba8f731ee426d84e520ad1ee683084d920b11a6e08481f685870e9c0fb427f873e0a640ff811900023c8c13f8dab1b7a336c7058dab1ba6043416192431c250b0e6e9810d05321ee40df8cd903fe01bc1948d35058609ac6cb8803100a046c3fc88390d360b2409f83b5075a43c234dc0dd0556055c71a82eb04721a6c1b34dd39c1638bc7198e1305520a640df81ff012e0e8c8d78d97022a490c065918f064a0e141c582eb1e2644ea3dcc05b00c235ac3dc8dd29c6706fc0ff806f1a6a136c26c8e331c4e0b0c90d4cdb9b7a06fc6c1815919b644c213fc001073e3c6c14c8e8b04fd3b962f280b49d17480c14c81ff1d1648447b94e8ba4060414039822d1d16490c7724f23873e0a640ff800102123c8c8cf8dab1efe07dc14c81ff00de025c0de81d703aa07647098d971c660ca408a82ed218e481a791c10903fe3c8c6d585e922613c8e14c92031ec6480c14c81ff1e453f9e39587769e4704247914f7f874e384c194915124093dce75087b91f6934c62f48d309ec747dc7a687b91cd13c8e8fb85e91d163b9675387b91f6d3a2e8498f7f02261ee47284d2f83fe3d8c78481090bd20c4c823439f82323d441cf8de900d634bc7b980ef02ca05ac0af8fdb1dca3fdc79191af0ac63f9c7fc8e8b09ca159c7f64e8b9ee606fc69a80170f3134be1cf8de90232000469780e71d1640ec9044d2f9fb6000408c839f1bd2) (ReplayFast.packedGroup 6 0x147472f85df12ad253e2c485d50142026c04e90eb119e235443e88a7135214ec29c81e9025e18640dc85e5129e24f6257849d1d4124064a085e312021c0c04d809d069a06e4097907f127a233c40a91729cbf028404e851b0a3a172c4ab4d7d8e1e3fb2519c2e5135f207446b90ea9353026c04e81b70362177c0978f0112ad25a6457881892470b341724909a0ce19f42c28589138a19cc4e689db0a421cb48fd478f8142027c34a8e0113a9120e3a48703252225a44848ec922e6248c40e89a90ea63b142e789ae89031204241878e82db05b418f4a2b8ce619e45384989a152201a4b7c8cf102a201a495c21b043a2622491c5d50e06162447188c311063e8a48fc703124626a48be907e921f028404f8695146505b694780d3018e0284010809f00661e2484c823f069a3d141d983a51dce05b44b78223127a243c10e8e011311243e04f890e82db0d347a283a50f121c2c878816c921f397c48783291f2637341278fa8921f3e8478b82ed1f1905b67a281e9013600c40108033013a04fc0dc85cd0bca177c111816d148a24ac4ab813304363ac476882ed1da905b6166816d121e273409982e523364aa20b6c2cd02da45cc171891f0266086c480491f8436254a0b6c7470e1220740b6891f026628ac6be8952923f20743a3891f120235f634b875282db206c44180c700424264050809b02da248c48f89010a3a086c29f8ed7094a39020b6c81b11061f8c0b692a912a6020410d8a0f1d6216846be52a98b163c0628e853a9dcf026c0188021013a26744848969059e3b24172881b11063b9c09f89a90372162c2ea85df0a7614744d74ee78e1643c2764c09b013a04bc09981b90bc626a2762c0a1013a176c9514eaf9d8635cc75782ed049e3b241d18ec49afb3c040b182ed1dcd05b60b68d7d05da35da780cd7d02c63c02953c53b254b0b948cdc81d11093d1604d8031004202748cd81b09cbf026c04f809d1cbe3d1413b8f46a547148c2e552a18f0a1dea94fc021006608a2519ce0114654a76050809f19ad4a6e38b929aa5334a64178529b85e243ac94cc7a311ad4a46050809f0d2a4a4294bc40704554a5616790eea52717ac2d7519d8142027490548db8082020c8ce88daa52338044d9528f806203440ab528d917623c2945d00b0a714a2635286caa50f0ab41058240a50b46e4941d11f028d4a061539278a4ff017c05a527d8422084c37f527b911a228c30952798406090293bc4df0792109c8f08488a4eb04241d982c8a4e7138c1e48653084d49c63298424a4df026427088a8a4db0a7c0e8914aa4d71c643b452698212499e0eb80e2a4cb0424931c1d901c51e56152879491d723ac466525f80ea497a3dcc7b9083d498672a81631c75497e03c8580a4bb042c07e8e52a39b0e948e6525b8082128405552598b56121292bc061027d495632e8246a4a70aa41c25251914e238a923c0f309ae448a90fc051243d491604f82af01c5490e8418e50a47f0acc11f52278f9a04e20d4c1ab03511f2e22985370f96020a90dc111022a38f23e5c7cb0271485e0948388a24701b48915209838e1f9c3f48176a40f019401e520589ce192c21051ff81c2033c12080250115459e27991669d773aec75e855f1d6d47de0ee833d055e0e128f2c33d100146f62ea8611114621f421d8540a3770d3c12e833ea35f03fc05a51ada1b221128c7d1ad077943f61b482d7067d3ce61ad906720d6205a754c49d0c2129fe834876694df08cc7ea4a5f8c26293e45388f2946f21fc478498d8f121d82498c72507fb1e1c1b1433186620ff453f878721f90cc61988a5f07fa29fc51b85850b9e40444988133131928de2cf8a4e93b30abc1c6495d8a46153a198c3310bbe463a198c0950126025c1a5895d131a27641678331105a203479c86950d2e29bc51b84910e023804754919185621e528c7c3fd14fe45963859164a2cf0f4c219441985ce1b9431e440f881e009c20c51658f0e1d828a8c101016944c602f84c122030f3420850fd87fa239453f50ed859a2074171500b9106238a542c5eb143b173c30946d18bb6148c2a843fd87fa19e453744b78a461552197c353065d0ff61fe83df1cb90ff61fe86d1119e21b444684b7149e17542c4887d0a721b9c40a86270c86085c171898c896f12dc54280950132024c876900b201e297c2ed855507be100c2038a1d146e141425a50ed8b9a173c2eb8a5f146e148c863c4070aa91b463688a1d096e2a14830c7130b2643aa82cc7310b05415e398830e8da312dc54287130da20ff425b8a850e2643ac2c48a4f080641262908552a0770b341aa82f0891b14842a843fd891a0ff42ea8a4e9eef101c32243fd891a0ff42eb8a3687fb26344988f7714be148c24685cd025e0ff4467881522e627640c484910b953dde2e7848c87fb12dc542871321d616142cc83fd143920ae41590d922e53aa634a8a6f1ce7189c34449f9869e0d02246c9f9149e16240978fcd025e12344fc8a4f0b1239cc8088a5f0c22179c75488cf105221f429d86e71eed40262ee84910b893dde04a80971eed23e62ef88f89d5312dc54289f9149e16247fc4e73a02214a452f49f98a42123409784b7150a1c4c2f1898d1262165c87588cf11aa205445391730c2227642f385eb14be23e60c485c6891b12342cb8930891b402452780932076)) (q (ReplayFast.packedGroup 6 0xecc757505f92ea01cc00f802d0466286c9628a170452087c1298d749ffb04cc2a04ff38e46439a7bec2cd245920161e288049e4b01e403a857e9b6b036c06b807900ea36d430046678cce3c46391873a9e1f01e403a85210afd3b0e3c488be9d77213c1f44db9a5be241a6dac5290afd27b64c389ed1af601d40398d7382b236424f6c075130e01cc6db4987930e057c0b28eb4930f3b1c0ad8f108ccf199c95f85a1130e3c946e1859f0ac201dc03a89ed1ae605940ad82531e1d35ce95f86670b42261c2b0859f1e4a370c79989ed0b0a0d3476180751d76279a4f6cf331b8601e403b8073005e007c4f68d731aee3604327834d13ce10ec6bf8415258a07b44fb49ed869a370c06c80d700f201dc03a8073005a27b46d98dbb1b16193c088834b04e60e2c6da8db9053207fc0e682ed0ff71fec11c49ed80f201dc03a8073005e007c4f689e702b204cc6c78d950c9e10ec6c98415258a262a799c02b003e04fa792c0db01ae18042b0870b07fa1ce497080db019243a428c4e1982b63cca4c3c59f130d370e06b80c914ff0d340fb49878e460ff4333872300f201d42c186f900ee199453f89870056007c09f82531b3b01d40398d9d1c32370a53fc98701ae032403c807303ee0e9418b82531c5a29fc32789b49c3305646c44a7f80ea01cc6ce82ed1c31261e03b807500e600ac00f8def1e4a056c09f8ee891fb23f47f9864b1ff923f6327864d20bd228653f88a08ccf4afc33388fd148a241c95f89390b0a24441aa88c711e6167c4538987124123f606c80d700ee01d41858725062205d416b838a8ccf007c0168223257e24e439b87390b0a3df497292e712220c5c48389030e360b3433388fd0ecd199e03c80770d32199c49787010cde24b247ec8fd11dd4b9e15c893900f201dc3608667125e1c64976890725ce4bac40b52e780ee01d497352ed86aa231c975c39525d3212447a52e592064b944888317120e0b3438d92e9118e23bc478881510460b8c12682eea5d30b341a7835b12160d241df81e90c2e228c47ec81505c6086c47e52e580ee01d41c8831925ca4b9e1a78353062a0b5c48552e580f201dc9728395108241a440b876d0e321a64333892ea5cb0afc47e52e38bbe06240da49e7922a07b44f34ebb82be05942248ebaa5b701e403b86ab0ccd4afe96d878125c24afc96952e1803e00b41118f7ca5bf08cc49752dd89861d8296dc78101b2032416492d2a5b31d842f192d78bca104296ac07900ee11241298fee92e34b14496494793ce244404080d9019201dc039801f005a25c41648223128e086c6e4cdc504a23722969c6a50d8d4b4648188071215261e2ea86109277261c49d821b043e2562967c5df0ec13b0e03b80731d86094c6b952cda33645ca965c07700ea0dec16b831493db24840f689eca41f007c9074f7d80ee01cc7be92c99f2e094c6ea4f7d80ee01cc12682591bd53cbe03c807500e63cbc704815f1ef91efe38f87bea58f093c1258fa6a58b01e403b92c38c4a1992960c07700ea0dc418552bf8f121b04870871f07461efa95ed099004a08fa95dc7ad10ba110c20f800901054ae634286870cc14ade2ef81baa56b0f1421c841ea567411c09f4fb380a63eca91ac059246942b68568432a56313ec21952af8f063cc2956c0df019e07da955c6b7254f18b433052a189824a461e68498a4a3044c0bc51fb8e561de22dfc5bf0711472e869823ea33b0d2c83c51918b5605fa8bec1d10546472a897c1c7225d440629583db0dfd43f62e09090a0430a6411c4fb5839a053a7d9c0fb01153e8e20680610c893e8634086fe9f3f0d2487e4987843a086c4c34f8d80ee090401980e29e530d243b04f178d561c9c3bb4ee78d2e12ca750c52112d31cc437f453d80aa445a20cc3e5083214f437186e70c7a25a4172441991022214457881d083139ee36c86db254d397e3958371254135f629485c522ce160a51ec1d7248914d637185350c7927863138e0123221a224e9c49109a1273631286409353190c3208065220126563988578928b173c2f585ac921f0fd4202803c851b1a5410e82bf051924261aa839691f7028404f90208f1f1c244c444839bc23f5c21e8fd884c31c840bac78906c505ce46190d905c5029e7948fcf05da404a052c0a51afa2784381899d128a1e3c9478909014e233c45b8745253a2792053c5d50b9e273476289d2814b120c6be816d1352243c51e8ec514ca258c47d80a101360244010809f006602747008a77132a08ac1108f491cf63ed47cf817302ea029c052826104c61202487c5e1121d26a62418d7d1d4205b4050809b1352028404f85111c02397a412c7271049397e5118a5512c600d4010803314ee105411383e51cbd3b263c586c69d4305b42418d7d0142027c7008a3d14aa258c01a8021006629dc20b822707ce397e10e8fb29afb05b4522c78912af1c8c1b149418b424252480d2510c251ba637488830a71120e4808483123f178c487c34d1af9120e241890f0b9a17542e7919d1489243e3a48957123e1624487491f8142027c48f86951c02292a487c1e90e061d24050809b1282229c30c84ff20ce233c45b8697121e26a62f284ce92af0d347a24483869a120a4a7c6a30d8d2506381874911aa238c8339290920305b44a08901129d254e2578540929f254c38b834d129e) (q (ReplayFast.packedGroup 6 0x36a40c98d689bfb01cc03c8cd501b6035c26d84d71c5a389c30085b7263136063b1838c9aff012409c4d7d894a02aa043c04901d2021a6b8c6f90aa9152e03c8073265235c46be932f266240c46bf8d811e66152c97891749aff01dc039843b1afe37941288dfd0d823ccc712859f23914cd62f093338a421552998cd7d1ae24c5e03c8073262d4cbe6b88d7d00f201cc996d04d1c3611347145317a52e3822988c07900ee4b8e3968664a22b01d40398d93086e3662826c441209940c6039802b003e1c3c09f8cc29de717942aa4d7d88aa35f2771c72d0b05361e3948938815b0a040564d7d80f235c4224807704a63fa26b8d3291afa35c42248073086a00bc00f84110a9a036c06492e30a3236126b8d3290056007c88a8ee31b0e35f421a84491ae10ed61da90309d6f21646c1c865090d35c6039849b09ca4c8c03b80691b0a35dc26184b9098a360c1e4864f11da216443284850b4e16ac6b88eb7263206ea771c4411afb01e40398d7d1de63b8c782530d8a921d82779d31726513b2e03c80750df21bcc2c14eb781ae00ac1a583889afb10d477993232652361c2f380db0192146426184b9262e35f42a185c500f201d475b80731b02179c98c8ecb0b06057c6c4c729124e17ac49c4d7d81b6032428c9317098a01d42619323005e007c20a930d0ec2169439b92c51b8635f46c4530d8e721692779c07900e63bcc9888e08a5af20741744ef3a61a10d477992d700e6361c2248d7b00e600bc00f84110972382c24d9323079201cc03b8de109ca01a432788ed10b2219424285ab1b46066c995d09f04a237ea779c073265201e42a68ef31af54c36039930d26561124706532ba61a110c972530d80f240cc039807926194b5e21a802f003e4ca42a492d6a653361c2f3925ea64f01e40398449216d4c9638f90daa64700bc00f870f0e1a1052990c02b003e1c3c09f4d6d9c5e12946b6531f83120b5c1a052cb8e564b2a780c5d11e0126be4d79172a62f153479952978876381a8dec43b1c41416e2f091289f13233c40a89229e7b116c22e905a9dc7116c6c04e2b919e21f42a04d89a5f206c26c3c0730a063b8c3338f891c5636146c48f3d1b0d425e42e9149215e452c008915e9e7b10d406d80c90a32126c03985a50bc2431c29085550972360c03980771aee01e46c093010c9e417453e4e2b9f12199c771843500f201cc79e8cd51c1238ac2d2854b25e20c8a7c4c6671dc6036c06b807900ee01d403985850b26161c7c48a5114fa160497b8f0f0c021cc436889b91e7a08cc6f34f3d888a425c77185030cce46f479e91c98d3201e403b864b260a19f453e4f3d886a199c0399297239216942a58e25209a199c79e4e258876389279ec70f0d7a3cf43b05297886a036c06480730056007c0168e371bae146492b843b252e38828dec43500e63b8c2818e0f00ee3784017801f0876193c703854d082a4c248de8a4c92e324cc87586710e2224bc33b8970a12f3b8c3338435088a10ec1269096a5bb1894321509780ee01cc6f691c91bc94176338867714d9413e37c86f30afd413621d8e1e9fe3025484b4f3d869a0c8a771cee30a063cf47f84f898b26161c5288f878e5a3c3a79ec07700f24c1421a866700ea117422a84491f0e3e248e4904f1e7a15840af92c5262d3e2603c905d25b61cb46da4f8781b6032403c8f871aae413482d8f890a32370c35e92dc9fe33b8c281843501b6035c06480790892117422a8ff11f0e355c826905b1f124c7628c8dc303ee130c7f64f878cce01e48e48d551f0e16942a593189fe3115421a866700f201d47f891c91e7a057c98e4ff188ba01e403b82531fe14c76499931b8ce224ba794c78b1e514c669898dc31fd93b8e2248ee2a6030f2426f80db01ae192496d86010b4e4c042134ee380f201dc1298ee2a62f24cc98ac67712594c4e06b80c903ed3bce2248ef2a05f10f4817531180f24c3e03b82531fb1140e03c80730882140c986c45b1c114c2e38687608a07116c28150c78a42178486353098e5a4b12983c7130ecd4c16396862d0cd14c0e24886888a07199c28185930b2a24ca281c079088201cc03b8de700ea3654281850701ae03249818dbb03ee0e9470881cd05da0a7c8368da9032606446b48d810126044489d5303886a199c03c844100e638ac2d280751b2a14142268e1b239236040ac8933123619dc203892ca5b71c9c96d5301a3c2121297fc35322114bf61a5838aa5f70f242425125838e449297cc0d7005646741c452f78e523c3a97ac8cf102a0b8a979c21f100d4bc63c590d0a5df035c06481f713d9021e055808702714b9e8168e08a5cb01e403984411c114b8e03c807308823602970c5d50c254b7e03c807500e611046ca4a0b80f201cc2208dba8ccf3c4495f87390cce282c27f86cd01b2032416452bf8f0e255a916c34b25c5282e7888a0b245a168448a522d948a282c3c4866709fe1c2c28286cd12360eb483c49ed80ea01cc4f650e98b9e1daa816c443089e40b2873c7a720bf215c20f4eb39c2602aa505cf111d5e16845054eaf8e4a0c5c0ba4a0b8cce282c220807900ee01cc0408de7049a483c6e84a0b9e222684757807700ea00ac00f87230b3e282c4ba813f0266417c7594eaf80ee01d4039802b003e1c8c2cf8175141625d409f813320be35dc12d815f1dba) (ReplayFast.packedGroup 6 0x4643da9149083d25c62eb84b48a9701e403a858912661604281c5e70ccd0d96064801f1dc908d61b282350a06112403a8073088a366a281c07500e608d41b284350a0611246628d8b22ea25c2281c365089207a46ad823506ca152c097843501b60324017801f1ac6365c28c8503082215240dd4d978a96358c0f48d5b025e364e2f281ba9ac701cc11a807506ca25c40398075265e10ec6c94d5b86ca10ec6e1807500e608d41b2854b086a036c06484491b16364c6b18d990a324cbc24d84b91ab6365c0248dae9ac708d496f4971a5be3662281c075222a10f42218f3e846b0d942248234876f1c3c38585a4846b0edc11a854b06ca140c0ac812f086a25c48e485a492e310d4039870b0b3e199c82685e709fe3b2c9888dfe8a070edc11a854b086a25c42d286670a06179c7654971825e4722496c5e30aa9140e988892f0c8219b4496441d8ba2147429c43b78a0610d411a8d6306ca152c06d80c900ee01cc20e897102b6380c2cf83b71b7a36cc6df864f14fa417420385189b7b152421a932326310ede0ad807900ee4c146de8073076e1af46df4dbd82b610d4701859f0a924c8c017801f0ec236f420992c50e5e0d3418e4dbd886a4c8c0ad8e030a921d842a1807900ea01cc24d872d0b06370c6df84b9260236f2701d323005e007c20a93091bff01dc0398dff0c9e37ac8ba8db29bff2934099898a92e308d44b8859f1ac608d44b88737083a140c1ef858500f201d449086670baa179c2c1851b0a7221f4451861892e310d411a85a5083a140c11a85850a96044403c80750a92150c4b888cf11aa20a445386170c32179c0e788690b9e160c3ea89270e621ca48968f73120e24e40bc84c991a6242a20ec2350a9604bc21a8159083a169449984c9218e4c52264c54b02b208d42c2841d12e2235445389330a06246c2eb86110bce3b2c988931a883b152c0ac81e9086a4c8c1ef82350b0a358c03c8075005e007c39b87390cce179c302859f1d96160c20a84111242190c28d85290a724be4442881d1bfe1d84264841c9bff085c1a592d094171d9c83590ea8a07140c1b28443086a08d46b18a0b264600bc00f8dc3076e37fc98684109bff4c8c83c43b7876e4c4a6fec6ef0dd6160a6f6c1c11bf937063c187769b031a841d18d809b5f37fc26f83c90f62212c243423586ca112411a4d6f80ea01e42c080db01ae1b4497b8600846b152c11a815d00f201d42c085e70cce164c499441d825e06c211ac54b02220d94097843500e638646d78dc1038208d426c841d09be38dc497915f1c623e1c3ea92d512421e9471083e100a2246c6ff84bd1add08d670c80730a9604bc6d78dc100ee37b41b2843501b603240348e030876388496a932f1c6235bc1e4823509361462701c0731b82140c71b4dfd81ea448a6d7c365264e01cc66f8d63086a37f421a80db0192152c1b28e190a32126c039811101b217947968d6f009236bc3ea87a5015603ac1648e029b5f01cc66f80771bda036406b822d22be052c70b81c705d636bc1c68195237b1e0c3b04f33914e211a796c073265e46f270cc07319be358c1b2854b086a035c06481591b82386471084371c6e07dc6fec3b7075e036c0648dfc9c3301cc2a581591b82337c6b1843501ae0324017801f03ee370c1db92d89c171bd46d1c6fd0629358e2a580731ac6368c705815b02ba383a705cda306ca01d40398d91088e3cd26d1c54b025e358c4f6807306ca10d403a8e0b1b2233e421e84431e5a368c70c4e0b8a96358c0ad93171ac6152c09792ef086a00bc00f8f33082215247054f338bca382e6b1854b025e27b46e1807302b6333c7f64da381b6035c064931c9ac701cc7998d6325ca38326b1c36500e6358c79992969ac7152c03980751e66364403b8de1199e0d94034932f1ac64cc424d84b90986382c26f83c9046a36dc6c187d5266e071c6d1819526554cde79980730a9601d49878d90846b01240498111038237fc07487b50f6244fc3c988a9046a051a998c43501b6032428c532f803e350a799c44906c91326017801f09923cca994c1c1261f04448af4869839e457a1b2c36500f221a498752d5805e007c7f4c4b921063dc6368841090d310d47b8932306ca21a48ba8fe8a03f073c0a34fe9a03e3fa27b8c86906ca01e421a8f7122ea40c28e4c5e3266545d606d80c90a32179498c503188aa116c825501f81b249d27b8c43500f24c8c6aa486986ca21a403c807704a63dc27f4c07900ee3fa47f7824f203d3fa622d83649f8314cc09c486986ca116c43492d506c93cce2a484109e4317742674e2d84963f02434c36504a621a26aac4551aa921a606d80c9086a14641b280790a9601dc4348e89098a11547f4486980ea01e403b8f210222036c06485190936010c6ff88690f6935a608887e686cb01cc03c80751b2a152c70483651b760704088815922be42bc3ea84351ad238a4281c60b0a0535a606d80c90a32126c3d2807300f201d46ca8dbb022201dc6f38069003e00b47128d69098a12f470d8e2700a20f1c04c801d03f6374472e822a9c4b01246ffc0e901550d9603c807300ea36540888cd5086a036c06493131b860edc1b28e291bfb41e428c4365a6260e44039807900ea36541d28e11039a01dc6f383b31bfe0a4c176814f0fb620ec1b2876301f237f489d906d0126))))) (q (q (q (ReplayFast.packedGroup 6 0x245611a8914a8770274014942ca68717449a15439a84e0cfaa1bc5cf193950d62c98aa2a86707b49b8543189ea13dc9d1542f8696484c1a081d7036950b61a08343013e509aa15c09d013e0d0aa14c52126f5509e16e82df0079509604e809b0371491e04c9246a84707dc0db50ef8e1243baa10c36f0779484e0da921303713d8e46b8f62a83f0f7401e541d8f0a0dbc3bd541b8e1a46f2a0cc81d0bae1d4a438c8711dcd505e2828ee6a82b165c2c98ae6a82707d41df51c98e624722a08d2eb0ed1503e10d82e2a81b1c348ce540b85ae0dec1a0540985ae0dec19f540784364e6a9c3c717270d4a2e3a3928aa7471e049d1460d8c1a1b543708a32a80b235c83354038bae173c64654018b3e06ca9ffc2a70d8d4ff62e785d7191d4fee18f83bca7f32f946248355196d4f8611093e0a7ef173c65753f5810205ba9f9c5e101661024269460d8e0618329f8c70f0bc23ca261bc5cf0bae30da9f7c6e712894fb63c1919ca7d7432487553e985ae3a829f3c5db0a46153c36883cd264b018c209460da70e230c36d93248c070d549f2860d0c060e5c97488c6a7cb0d548339371119a181483488c6a7c744244fcc17113f14f8638490eca7bf0afc84053dd8e161e1c8ce53db8e160b5c39286fea7b343649cd53d78de23ca29eac78b0d892f6e2e78bdaa7a7173c5a853d185ae0d1a9e7c3551ef94f3634a88b6a217179488553cb913a217a9e4c23f0cd14f1e099853aa77f20749df53c58b0e0f9429c53c38bca3ca29e0c715270d4a2e28e928a9fef0b344628ff6a77f1b6c17153bd826639ea9ddc6f70df619829dcc70902e54af608292bca76f4a942a048c98bb223229dac2cd0e3a1e5a883c34f220d4ece3a28713270d468e8d186cca76321248cc53af8c36085c32153ada20e1b1a945c70725154eae11092f5a5ea419a9c8c34b03124e429d4c7450ea54e9e28886c4a74b14a42bc53a38e3e1dda9d0c2b90d914e7e08282c8a73b08849cdc2cd05c54b5e96b8752a7331e1c3624ee5a5ba4c143648ee522314e5e1a4898ca72b3d8436382a72727043416453918b8e4e3e3778760a1db43b43a948b386920b5c1b48340916322c4459881d11064e369c682e6a62b162473dce7b26294e36373853ea71713ac27b86ca8a6b14d429c46df9036207444187530dbe14fa9c4c37b0e561dea9c3c7091e254e1616b8379067d4e0e389871919714bd616692f4a7031cb437f5175a2ea16029bfc0a10a4e153c2a883cd027600f29bec5930b2e2b829bdc7290dfd3e2e2f084091f154de6381870517554dde1a886d2a6eb1e0498b5373846a2892510c23514414dc61aa86d2a6df1c0c3848990a6db07741c54f339e660e6a9b5c10701154da601c8027027d4d9e01b8388a6cb0b3417353638a26038a9b0c13305c91cd60998734a6bf0c8c68c535d8e360d543b4535b8f0a1dda9acc72d0cd143ce8799238a52b1d243849294a6af220c4585075a0ea3baa1edc3db079a190277fc7130b123bfc9a55355a1ea1da298ad0eb119e205443e9314a6a71b9c29d53518c4a4d3a805d00b0a7d4d3e3908660a69b4364174534b8a3a25129a4c03d05be4d1e29686fea68714749a18eeaa68b048c2c05343a1be14e29a0c52d02a6416299fc153267b14b4096533b81f21ef299cc02704514cde3758760a66316242a0498d8e162632791cf2321e6201a475c8eb21d54cbe1a98c1ea65710042694f899f12419a993c885103a248a369c6d320cd4c9686c82e4a6471c0c3838b9ea63b074c0714efb8816134a46cc35311b125d611a89749def161c2c48c789d8f3bdc763860b1df54c6e2a0919b05d14c662329304a62f1c7c3bd53158a761b9c172530d8e8a1c4c78953098b0e16245c752bb8b12162c5564f398e363ce23ccc1c90f3134d60e48d34a4db03cc95d4e1980de49b213fc1df04fd374e0e78dd286cf0a6c1b34d7f81363862161c109058502b60898d7e8097012c05652bd854e4af2826c44920994aa62e892a8a323072c8c849d38bba274a750c70f1d4149c62739270a46f03b491b5269855249a2904c1152411403e2e7900ea05303b4814426585360992980c4e3091142160e8908491db01c447648e78082239a96fc5df25bd4176106905c9b5f077c6d75255856a495297cc355118d3dce2ef8f72a023174480850bd869242f297bc653066141fe381907ea2731e1489c45bf83be16fa972c78126493c5e3c18f16a1c31e04870473d855a1cf296fc1890b914b662ce9128a5ab025404b8f22a5a313f415880e2a58b1d143a38a68a5671c243a488c8851708841455297825e0ba28f9c203047d472616b830ca2eb2654821513986e247ea88ac2a70489431e01b80230451216e42d8003002a1ee285bc7292271417617b8242a043080c1214fe78df619927c3c6fd06213de61d291f288470f142114f3f89fa07943ba86009e7b07fc8104f2d8bee3d0a772c72f0c4a198271bd0b708923cf2718c7310ae60c42710cca707ce325a2dfc12b0b7d386603980fb1ef1385e2388fb2844f08141134e038a46171a318c631007937fe3c586ca9b870e3c1c68349068936fe09585c3071136f61c58fe7070936be27a85c10c01366e319848f0d11365e01383cd2565362e39686609ac70a9c1204d5b889612bc02684d9078a4ad442c884f0b160fa208cc3c509b2) (ReplayFast.packedGroup 6 0x20a446285a906594c8e3849322aaf70acc120557989f210ca81dc71b207555de612835117e1514e10d9452aaeb0d4c1cb5573912220341425571a1ea201aab7d441162d55b6a2091ad100d55ae05a80cf093144c631391310c8140fe81f8765208155a60c185c6aacf0d2c0c48ea10581559609d9563830a50baab0cbc90b122f42aafc67316814a6638992991ff1557639793410dfd2f16a918bc4aab72ec498d8caaaab30d4c5d952c78086020a791c21b1e4537ee6fd8dcb258e3e42aabc5232a2d55562c4859317fd554e10d8806aaa307942c0554f819a032c1c5513180be44c407f80b5059213041528e00aa9719f4aa555478ab2158485353478e624d1a898cd430d92551c89886810c86017c111820704063ecc750831b2a3555365a1954b8cea2d9aaa4c68f0d5209caaa3c05f2a87189c34791a90c854d0616c9542a1ef4d0487b8ea09a87017c6a145879686161c5ab55458ad2157437f4a9d953a2daa8c9c111232554de2949516aa135424a1e4dfbaa6e37eaaa1c2db007955062778518aa7f0ad4120553d8b12165c56e549b8e26526aa9dc7670eda1c64611835318a5282e3898a0aa93318ac321544d83da175ca264bc597f60d6c5e2544d8a0a1862a1ed44d293250f2a9cc4110c52190a645c5d50bae322aa9bc25504923782a9acdf70b0154ce398852d05b61bfa62acc550cea30ca5dbc769176e1d9aa95c5e30a4e00f409d8550a0cb41946408675197d4196a259065083a19cc65a5065910a220c40e88d520ca19f45c84e2ba1d638aca255449aa561624a2455319e7e18040f19154aa5b54b460a4bb7a6ba0d4c2f58bb6aa5f1db493585eb196554b660683e1180d5116a228bdea87f50fc6188587188550fe2c4943eaa5732042c38caa977b4d745de95298e322fba5ded35d177a1da2568c35115a137ee7e792c71bf5549e170826890b701c442d552580c604faa91c355177b0d4c5de55218bbe060c2e5551f8bd63122a8ec82311e1048608f81210dfd546ea868fcf04a637eaa8cc3230619545e2ef85c4a1e7201c1a990f2aa2b0b54a89c233218934d60ff8d34aa2314c42e3550f86a23df2a86c2510ca3096c6f0436d8ca21e5a1b5c36b06d9542e580858f18e92a765a2859915395426a84858d0b222a3aa84cb3b0b322a4aa44c51d0ba25222a83c72d0cc554162bf88510af1540e11a894aaa0306242e554ff95fe174c57754fd96ce08845d754fb85520e32a7cd4d9104953de1bd8824a9eb0d541ca54ef87ce53baa44d48911b953ce9748768a9e30d2c1bf8181068153be1f28c6098b70f9c62d437d86fa1acc3bc4c5b87ca316aa76c1ed0c25539e16694e7270d53ae2f593faa9d31e2c86a83c0a9cf1614a73855082e71c140b954e7825e43ba318c62f0c6116be17181710dce16baa6dc70529b54f8e28e88cf119a223483493e30b5d539607b87bca7f71e2c46688d520d2229c8848613069e07a49fd48eb8e2623aaa71c34b0312538c7b954b9915a436417482e3025e1b94a5c8554a9c717e416054e18b0a12329f2c5cf17b64f9461e48bb859a1c6c45d48099012210aa6fc5eb15fd53762c485d50e0a515431d928aa9b70884a2a54d98f061aac78b86c707521b12a6bc84b0f6153563c18778a9a717f43bb54d18f0647ea7fbc7171fed533e12e8286a99b04bca5f54bb8f0e52eaa65c0b31b25532618c87bea98f04bc2f194bea98b17348b25361859a4d82a61c34b29014f6611093d8a98317542e78c9ea97f167c2464a5f94be205a58cc21f163152f611082bf050d52ee391859f21b54bae15f92eaa6a7162c09988c321de21fc9a9545f8baa04cc96b527ba4f6517aa5cc3df0c792286450861297b717545ed53d38baa4f4aa5bd2f921ea4e6a954c5d50b9e326a86fd0df255152d62ea85cf18c92e6e2ea85cf173552ce08181baa96343fca57d1ad05c952b60128037027d4d8e285936282e708840b954aba90e517a951c5e303124a8aa37c13328dd52a60f68a96a94f0624a1754a58206023aa51c1b5036e528602d813ea76f04cc9db549f8c8252760328222a93743ac8358768a9331654635549781be1462a4ac2b1216d524e0f68a948a5714ac9bd54918a5610a41ee530d8e064c329d8c1ed27621d4aa47c787117d523629586fea9171ff442c5489911616ba480c1ed1201521e447887f08395216a2e948380be06e2952c133254a4aa2a40c5df22c951fe1ef841c921f243c320511180ca2766888841085830d144ec834085770b0415d87c2a8fb0afc976547b8bca45925c9c5d70baa2e4aa3cc8b711de1d9aa3bc4ff0bce1842a3ac1332551435e1a590d6a8e71ac428786c4a8e310b423d546f859a43baa36c591277951ae2f3877aa8d307b41cd54598baa5162a33c5e728cb1ca4a0e50d78302065c86b488190de2202a31c5e71e2d432e86590eaa8c304cc572545f8a3a2302a2ec1b5037203f405a51c986d24722a2dc025007610422b6c56d0dfd51662eb85cf1905515e2eb8c58a8ab3d8c40e82e30dc21b6c78952938a3a4a4aa25c6732895514e2f58b32a8a317dc7b9544f86961794a0d544d8b1650f2a25c67d18d13bee2f280b31df551262c98c6ca88f165c57c54458b0e2f42a21c2cd0e2e0bbaa20c2bf07294c269848b8f0b0e2e7a984d3090b262e1aa1fc593185150f6572858715ed)) (q (ReplayFast.packedGroup 6 0x2eeeabb8c56973300f40c2942c953b525c30049898e62523246cd4872695099e1338871939a4b7431280652a7519161a99355100d15ee35495b70d95099e2bd82670b0a564c322857b2b26099ca1e85852b56191620391288af7303c133857b153a50544c4457b981e527c13385852b262eec2bd895d287e4c24ad585290b0e1d143138645042e278446c847f2a5a21c22bdcbbb0e8a303ca4f82670b0a564c386862717323b1429186d107f6103419191170af6066c0d285cb0b8e11fc8b385e7186e2884a29959d070e548c8138e051ef605ac2238ae4986f445c191862707be1c3432182072352088c10189690d161a649838e9f11de23d4a0b88492a1a0e54a7a95b48af72eeca4f8b99081a564caa1916704ce161488b832307f6148c762862722621c342bd81b71e8617e40fb80c9019a0424ace82452a3515ee6d7925f0af643dcacc4bbb9776303e3138641181e099c20395ab2879303eac9949f226230dc0c48c0e986f189c1a581b7037230dc32290c1119530de031954307b61044989955a981f527cac986270c822e64206955b2a86036cac24987930e36dc6b98d7a9777189c5dd8642976f0d4c5be4b998c4e44443214b7d843655b25bcc2750729099e313864116fa527c5db93732b26101c206955b186e3ec4133898997623264612870904361a5c2eb87491311099e7d885231d8a189c9b9870d0c86085c756820704ce1c4487588cf102a2de45cc8807181d2de638186970bae5154789874916f13ec67d88b6a986f2edc2038c3696fb2edc5be89cd25ba1894206953ba3522fd2367d0690d9e205a5fac6a30d152ef613a923896fb2edc3138bf50c4e19045be8bb7293e564cad687451442556ca29840d07f60f7c313870d08fe028461b8523177a1d1443883532a76086c46cc35321e62364403825d02e2204c34585c720d21a642f3876caa772e3c5cb956f0a0a175c421886d1dcd21c66038b77181a141438486970bae21c25ded59d177930de2068c36a8a72e0c5fd8b37187654ec38488070d2e50625bec627176e2df45fac4070c812df63138b7d0c812eee4f095872b0a0814ac54b7da93e3fe446b88492262564c5db8bf516fa103446690690c4e1c3461b8643040e46a4345869929364d741a98969177530dead3870097eb10341a5955b2a86036caaf958503d206240db4b7d87be527cac98bb71d3e3fe4467881511a21c0c3a289472ab6505c23f8e730d32282c2f39557186e230c34b8b7d17ea514c403541790da558c43688152aa62df4a0b8b7aaac72fd45f994178bae505aaadc40d07f60d2caa180a12ab6509cac381890689556e0508271284e54acaa5854d2ac554564f08700977b2d9c5968b252a2a20843d1882911ea418c5de825d2af9553604e809f068954ee10d8b82aa5f1d640dd551f86a65102975c5d50bae32225dbcbb7293e189cad686430c8211fc4d48491042e081c1ef806523521a2c35192eb176232aca60955b02662c2a975c69925d65534a8f952f06a6308c33a8c06aa5f56bca8fcb832a3e2fecab8953aa5d70d2c19f8345069e05c4a97958d25d6310c9a18c48ab1b2d5c9a18b5ea6cf4d9c139555f928e4664a815423818e0344a11554b81425632a25c6011b5e40060f283409f6319f45a24fa58eb21b1a74fd54b2abd3a0674090011d3e09ec7d84e819d0209d41408e969d033a0413b8fa4a0cb0d4c1964c558baa2cc25dbcc55293e189cad686430c8226a410b820707be102c25c8491044646a436686c904061d6434c86a32b760d3c19f9065069e0f7c7fc8713119a41a4a2595b3176d512e7fc88cf10fa568420e944aab77526c83255b98baa175c61a55b586a62eeaad4c0c701a60b225ddc673177556769a08968aa23061ca8849698a5225a2acbd20d0b913bee070959c98ab564ca4f86272b2e56dc16485151df6315435f864323521a2a62ad5932b2e44c4a4f86272b6e0b2428a84d307be133c248940d1c563154321821720c93156ac995972262527c31395b705921454267940d1c5656a438687610922437462a8ff90e2623348348f610d3256d45db55b7854a0aac3454c55ab26565c3138c550d7e1b0c321868b1df646a262ad5932b2e50347158c5527cb1244ad64e2b8c4e4b7435187950d153156a4f8c55293e56dc71585d527c956dea4f95932b2e5034ad486272b6b190c10392812b671cc4a8c4e2ba93e1c4cac99597281a189c89391310c86190475683df071206c40978e2aab2f189c38695970ec21afc4d48e72ab2f0d2cacb55b1854a09caad7d2eb2a5d525e0659496ab5b189c321958f2a8556ae2c4944aa24f03748935597ab2e1c02ad4d54f2381569e8d49586ab4b561cad1d59f2351568633e8c2aab3f189cac7559d819e0b2291bc04d246d527e3c5834d0e1a564c3b042078df6081ca4f559b91660c7aaccc1db0246055aacbc62713522782acac1dd07113ab601b8eacab27189c2f285df0e02561cac8d1a92b1f0194320558d879a00f2ac5c0e104e5562600888a8ab0f189c345868f0d4e56161ed8498aad716245635131a2621e2c1a6870d21e244c4ab595830bca191c02f9538aad744c4ac185df0bca0174111862b2ad5560e3c5834d261556061ec8498aad746ac02e8223007655ac347557f8b2655823cfc79f05c554a640b88c72a5155f634c868a8b53) (q (ReplayFast.packedGroup 6 0x3fde3848ff6a19301948fe822aa183135c284502b80ca08aa5a6cb4f0ce619e433e8b4d16962ce4216872d0c4a273496e840522d21992806c62f085e19927c1d28d102d3e0627a84989e771bf437b857c9e6f165c2c48a929e5f2d5c2c58a9a9e3f18b43314f158a4e153a783d38b0d4e1a2277ec65d08f13b3e032954a9d7b17dca9b4e0383a6027408591409b6f075c8954d9da1a6090a6c4c043022603bc0bc90c10105361e0e7930e94fb139495a4a73820e01cc0f291ec946b137c1e4841e9463044c0df81788f97114c252900c842709cc10986888757010c3e543a187560e843b04a01839e053a4fec3c5087214dc1f449f78c4e1a2a4f3d1070d95278e518884293371a94345494b8bb6380a4a3c34f28d524463d68082899301d46ce84c91d9e057c75e44c982b6059478a439b946a0c521b6c72307360db42cb894b12221ca41cd836d0b2e1614398925f0bce24e4483890325da095ca5b436d929613241b681ed12651c4687a917286db252c26486f701b6035c3948a8906da179c300873129c626e44ee92f925d255d21cdc94b07361324388866701b2035c1b685610e621ca44dc8a89071a0d5418d902a8e230e6c2f3872306db1c44398872d0e52497c5108a7d0b3a0db2264c72313f90e6e4a5802b003e1ccc4f385e7073624444a3873124be167418e813f25dd0e6e4f384c91b121cc438890eb11ae2124399894b01ae032403b807303da07dc1cd831d1b6e093c7b744c98bbe1c4487588cf1052279c2f386f50b8e05c44cd81ed14e61bd439488f9099224e24cdc9e70e2243ac46b8849072e0d3c2f3877d0dea179c47c871121d6235c424839713364dc41a889e293371bd42f388f90e6226f41a9899a93cf1cc44a58a01046a032406b81f70e6601dc015801f063a3cbc4f6813f0e5a361c0f689e713ee16743278fde9b0f3e0c2b08f80940328044a5891111d60d54539c731120d2806399894b0e620c7450092ef1b0d2806394801f005604fc0978711129643ac46788150de61bdc06b89971402559c5394ee98bbe529a6b7c18914f30d2c1a04a01940224e453390eb03da173c8644a73a2e6278a536c47f0d1128d61a788ea946320a450d4117822e044429d4a1b859e0cb2502c2d505dd26c607781f122c2020a4b5c5e321a1256603c807700ea3cec78f86531e6d252e391896b12962644391873113720b343948a890e8a036c06b8a210b3a407492f8d6f1472180409785d712ba100c539869321dd252e4b587230e521cb439886f501b6035c774823512962a0c4da8a1b0e8a167480e925f146a18042eb895d0bb6100c536869329cd252e37a87310e521c8c4b58ee9046a1c444ac89a1059a26c44a593350bc204bc2a785851465252e4b587230e621ca477489b1046a25644d08a25140a175c4a58745046a1bcc34b93e10c82285a4d8c72912b21c8c4d8802f003e099c20949b1846a101c3358a1692b31ca439880db01ae167480e925f0c02257420189b112b219ac51849598bb61bd42eb866b14f21d14a73869712b126c633589b09dd3265c4b389030b2e41fc4ba859d203a497c4bd85e70bae0d349fd4a6f83d2296e2ea858927d525ae06d872901ae25ac92f955b0c0128b607781c103e21fd43d5913f010600148af496b8e521cb439887230e2215844b58a7d06db26444dc82cd151229449b7807900ee00ac00f8933027e04cc516836d1ee629821b6c1330e8a17aca3a851d1dd23c1c1b6887a945b26e454480d901ae01e403b89dd071e45cc1ad88131dc23bf4834865324d525ae2b085850e521cb439887230e221bdc06c80d700ee28b44b3897f132e262c875834d14b60e3c4b5835b063e29ba52dc5d51ee6260c2f593e2945b1c442c290eb0e461ca4398834d2ab628b4467887d14b6295ca3a893894b7173ca754a2d8e22161487588cf10fa205437986eb148217544938133266245cc1ef89cf0c824f0c52d83e71459556e1a686eb0bbe3fb2a9dc72900f201d4294953aaa871674787553b8bee160aa9cd35d2a3a4312a96c5a124bd548e3528e729d8b01e403b80750e5e3b14a8bc6fb0629540632e953ea4db1364936427f89de09fa1b3c1c906cd4ca60ac9328a8431e14a10437d8f060df26bfc5df2a0103ae0f28d7e809703ac025510d81d2443298bc781262d54462ef951092bb176c4ae53798e124de26cbc3d91b2d433e15390ce8903026424047e782ba1f9a89ec06d2279463e1a6918ea17f025485f509780da425aa86c44f008e020a3dcc15f24da110c8578149003200143dc54af812a4492a4fc05722094f3638293cc949f18445278816a91b174c46153178e3e1ddc15b9316a90f01540455457821645b2417c6b1105d514e1559264a88b0dd41b980e2a8430d24a104f35a95e55d277ccef91c1e056c79a543f8bd6231aa1dc059222d19a6345873d0cd1508e04e809b2845505e04e80a10b9550560a98310a6e74d049a353558d5e1b22989c6f50dee04b2945c0b1099d1e461a5809d013e03440698791287544c607d80b487f718a41fd86408beb177c2fa5129aa72191a888c5d1251543de37d86f3061d430689687a8a04f196c37f4fb186a62ac22fad5170b9617d40ef80e29ef71754a2b4f1389d61462762c72f0cc930dea138c369d3f55fca224d73880e397261bc5e32aca00f2607c1d30711) (ReplayFast.packedGroup 6 0x468c36686a314223fbc515922f1c5928ae385870100ca289651282230e012896aa3870094234a043808a11048e009401d841494231c2c3928363048241740128ffe93f727d41b686670bce01e403a8235144a17ac2c18529142127d694e85038d4a4e6428193a29213380448449e58a424e024edc849232d242604f8bf512110a2640682889387275437d9460921328ac000400d92124be2000c00100190d1e20192d884c31e0c9d3416d834a427a014c0d501a2028404e95968003000401a8031004200cc014948f215900a6063802101a200a40fb809b013a06c4018816d11ca167c09f416d8eae1d64a114029806a00a4010809d1d5e09844e1816d068e50b24eac3492a991e4601a80210f21270e1a480a4931f056c778495f859e3cd20bac44920610006000800d131e05d406380d30592096412d806b0142026c0488021013e00cc04e822312be3e9c7d68f471f5639e47ce824105fa0be426f83c90892039c3248f191f5210840e3829b0f3926de18c92be933b056c770498fa57e05d418c495f81a6031c01080330592088c4ad41759d5e029406880d31d5e027c04e91e706de0d246e186f702e9256e129825b04b23e3a006c09f1c02003453b492ba29228d20bac175068f0e947a240019c020d1c000489781a603444954347912e0d1a495c0a50709226637b8fe6912f031c010948f01151216720863b1c990d1e53b809f001b19bc5fa8a808003027c04e8001001a0d1c1bd93d0868f003400088fb1ba20d1c7bb864b0c9e1d8c17580d30136008404f8033013a1efc12082291b8a37746d08d5f1be207f413d84851bc60d9c8a78264890b1d8c17d87751b1e12146f7434781a6008404f8033013a29c454089db1d5e27ec1208229131e087c4038d9f1b8e371440a832904a248aa006c00111f6034c068800d068e2a0454389db1d5e0e2c4fd835301a6008401982410452378c1268dcc868f003400088fb1ba2193c33780d301a200cc53b8a7b13aa3abc1c589f506a609046f1400d800223ec6e880d3004200cc115800d0c9e19bc4ad892b04823712006c0210066027c1158f9f01a6031c538898f12be088412082c91b91000647d8dd1253a22643278897150e26dc38d80d30066091c03880d10142026c048809f013a1a64a3080010df6137c6e195c9068e27ec4ed835526ba53cc6b28da51be623d40df80e9053221248d39441001922660698033048e034404f809d1bba3684a3086fb1b86378cae483470652270c4ce835513c9225e050809f0d1921962cf8414890b02746d081c7014237a41e484df006a00842d585f31132225c8a48865083e121421a843b0936104c6f255cd8a9a10522d1c5a3082d572e8a4842087fb1c841fe55c9814a479e04f809d06920d0a476c8ed23ce46426e8c8fb1ba14a9e39386ab254d571e31686fe9eef19bc53b4dd181a6008401982411bce09341148dd085c300ec01c82e09ae317842038d711eed571601e818d2859380604f80a11c01461e2fb9186a9e70d4ca799574ab871c3411255c189161a22adfc4fb1a590806101950083f707ec10082e288eb15cc23a522f80ca48bc20a55b58dda56d2adec189116556ee3ad875d0376484466355b589ea13f434455b3a2821092439c873146956be37586ef0bf205542be55ab8f4a3892ad3c857109956860768a3509423acaac9c1cd261d5636079950ca55f17f4957558b9dee328aac2cef718cd518604f80a10d1d29563aa86c52346295437586ef2142038c27d857895eb165c57a4f25955a08845824a558dd61bbc7924a4ba8a61b12523c585148e295433786790cf65184ac586eb0dda10b433086ef0af213f42bf81e30eaa1abcac28a4aab171c2cabfcb0902662ebaa30c70b28c22e3a52ac585148e1c343858a55175604cc5824a558b0a16245234a4b80ea04bc3ad875d284a038a523c70d0dda1bac3aa870b0e1e1bbc52a8a4b1946291c339867d1942319cabf958a94ab1bb437587550e161c3c377866f0cf219ec6538a5114aa31ac216958b8afe19842bc81e309fa1abc07195858a2e1b34082847aaaff1c343878c67085a32824fec05113f955f63978314a9cf160c2be859d25614e6635287812732539c3635577a1ea445436355718c5a1ad4345556f88fe336aab6c1210079488e0129222a9c7538c24655678d561c9c2168660aacb1784203854ea6e74dcc01e545389fa514a96fc49125bd558e39485ff0ef5557e27e84f519b540060ef9000aab71c9c35a8662aa4f14a4ac04a0584662812a75c70f0bb61d82a73d3a307524382983c5eb260d3c562f18f14a263014c8984b0d9656087c58654e380c6153aa53c35b05aa0caa5fac62d17e951ae3518cdaa8af027c1589456a207418c1a89102a7f74fec12b824d1f9d4fee7d382511f2124269748908a7d7009c04553e3843608745d553e1808a020a9e5c24504820bfc8694e33a14e38ca9c5c11502f14dbe1a681b6a4fb49f413953358b4e4cc627a929087a30f4420952efa4fa2002976c04101050cb616a832c9cc7025c04a8e62a05718fc815528d807600e4a93526b82b239223ddc8550f7517a608385e8a3fb015c32082289f0b040c7c2508983c642228f6c20b055a08fa8b4c055027d458612c8d76a2834f2c34e512b89d2137430842f380da01bc1794e35892238d287ac2b50489)))) (q (q (ReplayFast.packedGroup 6 0x3446e283d30cba0ad412281552a0200946ee82030ad6379c9e549b1936228b40238cfa9bcf291c01b80250196426409f8d659aca330a6f2cf371e5d377e2bb86fe9bbb4d0482b4ddb82aa1cc42be4dd18bbe55a26e6c7832ac5372e2f284ca9b93372478484a51ca53726257849d1ca1371e10795009b8b5404107868e9b770f149024cf199e2353a6d9c6a30d8936c60138432829b07040a64da980ca105a46dc0e711b536963aa86c490eb12746cf8d8310e93686385935e9b3f127486047cb808e1f2a631c76518c536660ea915699e3291c6784d6584b233b268ed18d0a11316e07993e12a1a347262cc721184f1a8c78f4b85a246425c5bdc019083d0cce1998253049a372a199cf9104b2378208fd11523da2fd2000c9f50002047c1994ab39f622aca59cc20704492cbe2f48864898f04042639540944b09341298dda92b70eb41d7cf6504a636c21d6c259049a36ca19ac6fb0d06370a199c4ef290251ec54e411f869a1e1c39190db0ab22894354870b023e1a0c93e83350dfd047e00087870e46436c27789f513f60d8c08f83af075a28942b1895b0a32040418c878721b6158c2ac89f50665256e354875f09de145451b81e503be256c34786fb062a0c6251bc6010052038a512c0010f0e1c8c1b184ef13f627d451286c6875b1e1c3918363000228dc1d686c6946f1e1c86d83630d521a8c2ac870b27950eb608683ad054e0b22512c10d075a5504893860123be124434643af82160ebc2dac1d903ed0cce0d88daf066616d24adc4bd0361047e3c3872306c6000486d875f297627d4385834d0ab2158c1a5819b035a28ac5128a371cba38cc08f813f004a2cbc37f876705ee49f434586c110cb21944ad8dc8965f13bc37d8b2e823f1c2ca5d87230f0e436c51b8a25035a066c1a580010ac615641a6875f09de27d401b811f02422cbe3168b2f0a320334aa7824106292cbe71a84d10c021a0489386c6946f018ca9280390242189c20a4a2b820e521a512c7870e460d8c1a6831893b714dc21c8adc91e718ec633488586aa5562432c25704b209346ef4767ab6e16e635486c680031e1c00088e480cf1d143a48c0880431a4c59c401b98b21a4c45b4001804239742c2801b0f0e1b1435186990d9a0ae48d185e713ea1c2c391859f0ab2158c1b180011e7e4f2c033878706c61b344fa85b929822b9ca3d82b9075a284461945b98f0e0d8c36286a30d321b342dc87870d8a1a8c34c86cd296a21945718adf0e3214743b388ef111a251423f8e8b28f521963c38363057221943b387190e362f3c7578a11185d219647788f310fa229c30981ed10ca30aca3a8b7a90cb0eb4a3d45b998d22b7438c94b50ece23cc453861303da51ec1d68c2880cf019c634866f18cd019ea2c80670b72318c1f38c7a8b7321941f385b915b521966378c5d18ee1c643b388ef11e622344538ea9269516e662d83e718be1c643b388ef10fa51d45c2406790ca289444289db0ecd000639980010036167c01090cd1ef617e43c386cd0e460d8c53885630ab239742c286c50d461a9c15c91a30bce27ec4fa870b01c6435407f93cb0b720c6411294810ebe482c34084972b3a019c0978d65145630a45978c27185a28dc5bd4d6595ba2a3c56d8ae1154628de10d83e7263528ae7bd8a1183da3ccc30945b99b5e16e48b28333063216d6a8b85b486670cccaa745b58e161bfc9ed82d92a9100863c386c50d4e468c36689fb13ea00842da81df0b3e038c07f8daf0c023c846cf45b58f0e1b148d186cd07be161400d86a30d320ae42f389f50b6a1c8c8b58f3f03c6167c508886513b622143b388ef11e6289440a88a7296a184c0f68c291d5e2f2459d9407170d22166368c7529821074442887d103a228c30981ed18663abc5e98b45280e2e424edc9db18da31d4a608c7f083a1c7443e8bd311463abc30981ed1865276e38c871b18d231c45e7841d1d5e0c5416b8885185e276c6024a2591de21f420e94b50a8204cc5c4486595c62b745738adf0e321d9c51b841c8b6b1e1c3628d650e1615242ee85b5081e1c8c3808627040e1bfa00dc7870d9a36846ca87870d8a468c36686a3144a28ac6d28da11b321124220886503ca077c70a8dad0b3e28446f5864f053e0bb489787db0fba1e6c4308f3d047237e400d8685084e137c71748658f0e1b143518a251456110422486cd1b4a368401086a7234627ec4fa870b0b3e038c50880ff1bd6193c432860100ca169c3809277081e12447174d999b521e1c5128a2b089211046cc4da98f0e1b345128a2b0ac636926d0c787144a28ac6d0904c9b4b38dc082808b00b2111421d844120a528962af857121b52196512840f082a0f3479086008043008401a8e0110c936863c38a710d9928ae3c386cd14e228aa6cac10514f701640454a71820a023a515c9fb0f0e1b1435391a30d9a242493286a313ea38dc5158e291b76113470d8a7b01ee180479f81e303be167c7088d951b52284408a8de714e20bb426b912f1c4e1f54342912d248237d253dc78713ea1b3436291a30d4e1a8c71489fb24ca36ec53d8d650b82077c85080ff0b3e133c6cfd5ad081d359690584910d02167c543c9a9081d29ee07b85490b6e28447138de709ae177c538c6011e7e078c0ef8e111b2a41b46d445b7897e16dc9984a2b88b640c42cf87870d8a) (ReplayFast.packedGroup 6 0x80c8f992811e6a0bfc17b82eb0c92195c72786ff08923ccc72b81df1c7a486c8ad92850fba42bc72688610f5a37cc04185310012237c2108e5309be490a79bcf1f1ab11f066ac87c11e3f096c72347c19ab203bc3e08e3d03be395c2748f1f1c9606f406e80d701a201ac67182591c82392410191f31e664a0417582ff05ee393c32c86ff025637cc72691b9250a56243d34f3581ba197493c4f3381de06f422484e510b61ee415182951ca63964568c6c11c8d1f0678f8d5915a2393c27387c104b2080c7204ad183d205040b881e719c62b4408a8f1f1ab21f0426e84e31ca6394424283d3037a037406b89091ab2338c8f982eb250a3934032908d2a964d0432c93468f83045404a81bd01ba1f0278fcd59053a0a8c14b8e451c96391c78f84849e5f0bac11f4f1fa2320de43ca4de78a1e4772242c2591c81053614a82a31c8e396408684f123b900fe08282a7048242643978e3b08e638fc740803f00ae01642428e4905f2392c0a68e4d1ca611342398e3f01ee01b4082808f1e3211a472784d9078a379c42c9149109e38441f58e452572372278cce531c7e3c263078e54829b0164726864908e638fc08282eb0bd239542288161011e119c727814d2162108a778c2591c82392417e91189023135c1e3848688e720447788e4f0ff6242403991f51c82095c2398e471ca60a9c2f495349de31fec0818e4923ea023c720846904ae391c95e83b305fe45ea408c7fb1a962042770c2b52b7d3b1e23393eb210d1fee72182510ff32b047234017839a01b41768013229644ec3fc80170471004e00880130ff53aa63248435085a393c03891c29d170a3c15382a91c86392c0ff82ed04721f648974e818382070c71d83071c9533e60868e5309b2136c67c8e4e9cf3447c8db4e378566338c01b81291c6e1bfc9a3872d048d38de01b82b30cae34441234e3388921092716c25b1ab1389e32c86fe9c37392489b8e409c2b01cc08280e29c23025c14d914a9bf30a4c14c8e4723c639126face4905fa390a6f9c269240d37a672482fd1c75379e21092050c92193c72c8e432a7e3776012909881f303e421b88771b3d371e21b8e4d00b210d488b4dc5820609546ac4d6594e639026a9c10514e7095c72348b589ca29cc72b485f87663922239c25904ae35647238e4908e60aac93a467f9ca21a14722447388e639540468e4d078a353472c8b5d0c964814723885f240622d4242867f0e66469472444738206106c27f85851aa611cc0474d5380b2426a6a6c443087e10dc6ac8e55011a39326a5c2fd1c9134de27384249a230be47244d0988c629ea539c4df09b2394472980a114e533f6316950699f315cc72b4cdd8696364a5aec2970c96110426c95b2866b0adc3ba8334958309349018e4088fb194c1e284e7084d10a6a2091ad281d0c06a1e85932a790836106865d09f6459c21983d70d1d083610681dd03ca07840eb80cb0cba10a4560830905f2337418086f90ab614a4296868f212214445ae84fb08fa33e267dc60b1ee933e609f8ec688fb04bc84c81b1254211f2180c20d158207946ed865d08c21194234830903c210a466e830099ef2a5c674c69715d52a463498a908603083417c830106120bac0ee81e103ae06f46e386ff0eba1d6ca51810f1a9a333c67c8d4b1a1e03cc0af928499bb1484a7348378b163052106c65d1b8a459ca4788370eaa1e2c10681550ade15dc8699254841b0c8c1064c5ba65e313a610cc3f06a6304a5e2cbed18a20d446104ad995b22f0c1ad8bf895b30d541a98bb88acb15942ad86fe95a315ac2b890d2945b28b45594ac18cba43d2516cad115b1083632e82b5048a415c1069500906f3714516883695672acc5604b5d804a540241bc2b50cba37143408b5d106d2eee5e28bba96d3419c5f64b5da4f2190a516c65d22ce0ad480e859d0a4242442fc8ddb048920de6e2865d056a1a048b383d301a201dca808245004a20dc2328511212256bcace49b18bf2374241bca2d00ee03446e283d30cba0ad412281552a0200946ee82eb040600dc27d9167291e10d40de8b5d106e26c49e58d3719ee157c23084690d9a0c8c09f92750722316a4d8c6ef0ab615aca93907d16d2179489381e70ec2067c740483796ba01dc0688dc507a6197415a824502aa54040128ddd05d6080c01b9167291e10d40de88370abe11842ad84690d9a4f2c191813f24ea0e4462d8ce919e633140b289b098b7316c0a781111ac9316e89f90af0fea1eb466e8c5b19d703bc8ae4c5b9a2233ac0ad8c5a99bb56ec66e860b19c120de516807701a237141e9865d056a09140aa9501004a377427d9167106e376ca93907d224e42925b4d27503523a0241bc65d056a09140aa82eb2a02080c0de80cb03be15ac9e58d531a42342467e829b04ea0ca48978d45106e433a5aeca2d00ee03446e283d30cba0ad412281552a0200946ee82eb03f22d740ef855f0ad64f2c69b8d531a1233f490a826496bb01dc0688dc507a6197415a824502aa54040128ddd22ce523c5ae8cfb03cd2d760c18a2d1b8a19748b3865d1b9a523c34c8de716ba19cc5b44de796ce19bc5b14b5d941617ac3398b5c945b01dc0688dc507a6197415a824502aa54040128ddd09f6459ca4780cb0b0a28b46ed86ef2a4e14448529099064611f425f83b499f707cc1914a2d80ee)) (q (ReplayFast.packedGroup 6 0x395c7288e531c86073c04c87c105da392c7249123028e022c7bc8d590297057c71f41479c7608b47d44007824e38ec14c810f000e135427c84f309da395c7288e53039e02643e0913a800f008c3f580071ca6051c9b58d58828f3c7c0038e5300721fac219802b041e04348ef8bf4800f00e43f584330c92049c14c87c10a5a395c2af8e551fce356412d814b24c2116472387db215e051c3cd87ad1c86020c00382388a5b1f0401c87eb0866192429681271c760a640878ce3039e136c89d8095002638f472181290cbd1fae3f58d591a6a390c0a38f1e9bbf119422f92612372393244dcce309ba453c72c4147806e083c0a382a7113534d67d487eb88e6119c2348f188297049c71d810f0abe49840a5422d88e611a47d68e3e828f049c71d806d0532043c01c814705560a9c15482a51cb2390c7258e45039a025c3f5914b0f82394c69a84650c9a3cf43cd84670fb63564930822c9a6b10cc3248fb50fb31f6479e4147824e38ec14c810f005600c410780e311c2385407281091ca6356471f815f0382051c89e90af00061eb4852489b89c6396432e824090d700dc797483b8532043c01b913b0fff0bac12147ed85b64cf2132c7ed107646cc0ff82ed04ca0afc8394127824e1ffc72382a71c862b047d447ff9c5a049c06687fe8aef093c72141278062049c813848986ce390a093c0cf024e392c8138e4304a635647768e4886cf083c12882531c8e38546ac412786ce122423e81231c7a409c7218125024e377c0378ce30aea1bfc3418d3489130d9c23e81231c7a025414c81c9204e390c0378125024e377c3e3886b113644d40878ce31cae45ec72885ab23220ca472286830dfe12241e485771c9d45ee71e806f0d0a34d669a8e449bbf338c8bd8e5709ca13847278e510d02377a8bdcce30ae6393c8bd84df1ca145ee34085750dfd226e1b3847d024638f40e490271c8601bc04a8299005600c410787c309aa038c44d8e5722f613642b98e4ea2f70d9c0918e3d0392025414c90271c8601bc23e87c3006200ac10784d501c6226c72b8e5323de041c85dce47210b093c6ac489b89b645b223ec02b0062083c07287c101c613c47294367824638f48138e43005600c41078e5908fa03943e080e31ca613b427784eb1c9e395c72885ab24e60d9c842447d9cb2048c71e81c9204e390c0378095053245ec85d87c32296226c8a4918d1c9e11f49388e4d086a50ec2248d58a31b048c71e8039005600c410785730ace395c72a90850c0e169c2d58e531ca23b349b19090a2f71cb4093812519c6571a85dc125024613a42738e572176393a813cd4b204d197e32c865f0dfd45b6729810d020e3cda8aec0370481453e01b92550d0254ca14cc299229e1a8416d8ce305460a6c72c8e450d064d1a8a7c299051e409e01b823e9bf346447284dc78886371c6ac4db79ba638ea3f7c657204d0a6672182991c8a0a7c7258db7067a00e4018802b0046509c1508e59006e338c34187ef1cae14b49a4857502591fbe721829f1c960a4c72380310fde00ac9348e3f1bf2182c7294db79c860a7c72582991c8a00dc40047ef8056390c6fc8e530526391c14f8e4b0542396414784fd1cae453c3f78db722b7182c71f47ef8542396427b8e5109f6393c1e484fd1cae0a64722829f1c96030c0878325067a38f42d591910fde21ac244514f85421ae472c4df98542396410784f11bf1433e3bb86f30d1142869d1832089c7137427384e31ca6393c72880a111c139e60e6815f214239e4856c7c1214b116c04150a1839a01b43e080030012001402281471c821f7489f928110c2192446f8e4f0cba396484dc4dd0546452a84bce4d1c9e0f1426c8071014210d43e0820f09ea425c72c909b1c7e428403981051c2a47748ef82a91c86391472586530386572c70850a189fe11da84dc20f0212217c0fb509789ea13fc10782ab1c2a11da843c4fb041e0aac4848e14a0bb0adc039820f020a0e8c484838d0d62038a829c2ab22d94136077816b010540c612b8e409fdf425c20f4fe789f211cc71f855f1caa3f9c721860f1ca62424107810723f247746b24fe7849a094472080c51c8d3ec63cd8f3c9f5b058472a4fab9c861fec7d4c2531ab11f0607980f70f8119fe04b80990cfd3e7621b901a8ff310d423791c71c99083e1078e431f3a35643fc820f1f4f09447214f9d841e3e3e1298e429eef1a147284ddd81ea03c43e0ce3f08e63562350cd111c95083e1078e3b019603743508d59213200946a5823e8d43083c71d80dd1c92121417e91f2841f03747bb82eb1bba35643e0820f02be020472c8e3f090a074c0ec820324f2486c72b95010c92393c50084e50d413dde06580dd047e00941019099090a35626eecddd019608ec0a0803f1c8e3dd612b91d31c81377606580dd1bba09023e0cd5901ba096412d8e411c92391c8f982fd05f238ec3e08f47a4ea38fa79ac1e12aa11a863ee886108490d9e44d885c841f0d9c71f81d524c2083c724436782d6392472a820f8d3203741298e4306ce38ec17e823f048a083c2b38d8a86cf057c71f806d00fe075c72582a303b2395c3b284e903a638f404a81bd01ba1f0c3e38839107e1a843248245250e0bac1b38e449e67005472284270c924a1a3e0cd5901de392c0de80dd01ae034467187c11cb23cdc12c8e411c92) (q (ReplayFast.packedGroup 6 0x7348a59149000e38cc7274243807e08e41568e45012e0a641538e471bba049c71d806d0566392c0e6914b227e043c01181491ab23aa488b4239807e0a9c7238ddd024e38ec1598e4b039a0ab47228097107500fe0098e57028e38f40958129024e38ec14c810f006e338c0ff803f1cb21fbc33f824705d644ec0e68e371c9500fe11c80071c9e049c71d810f006e00fc6ac844322ba1924212885d215e08fc1758fb50d4100fe0038e4f024e00dc11f803f16ba391a11cc0131cae07fc0938e3b005600c41078e531bee13bc71f80e30382041c6ac815f0026395c0a38e3d000e393c0938e3b0532043c891885b013210f47288e4d0b82420a0ffc02b0062083c07287c101c613bc7294013806e004c72181ff05663cbc0098e4303fe0acc0938e3b039e001c72781471c7a04ac0948299021e00dc6718a010fba218411c913b012e026400a8e451ca2109c32482470d0e0c2437f4239806e090a0ffc0131c8600dc0ff82391bba391c15382438fd6192412042399c9608e40038e4f021e049c71d81ff14021f74430913f0026390c0e781471c7a04a40368299006e44ec70880151c8a109c156864920ae091a11cc0071c9e043c0938e3b03fe28043ee8861227e004c72181cf00da0a6411c913b1c223cca11cc1471c7a04ac6718ddd1c8e0a9c9e586490fd507fe0098e4305d6049c00385e7028e38f409580371dc6090a009c1271c76004c17682651c95004e1288e47000e393c0ff8e590ca608e40938e3b039e0a6408787eb002644ea132c2511c8e001c72781ff1cb2194c11c85e7041e0bac72483a321420e3211cc1271c76043c15282a91c8a392c17687d9140107fe1288e47024e38ec0e781471c7a0a64087820f055611f433f913b03fe0bac1768e3f1c960e9c0c2838483ff094472382ab08fa049c71d81cf0532043c891913b02be49ac17582ed1ab24174725417f9caa1fe488b4147828e1e6c72c81271c7602540038e4f053200ac018820f055611f40bf80e31c2a04240868d591c7e394c0af84d9224905fe3cd8e59024e38ec0e38095000e393c036829909aa13dc27887c71ca2394c430817e828f1e6c72c81271c76071c04a80071c9e01b414c8e471bba1aec3e38861028e13dc2788e511ca605fe1e48dc7083d051e7238ddd024e38ec0e38299012a01b435d87c7113e469c8a981471c8608e472482ed1c960bac0bf879b1cb205c49898039004600ac018820f19c60cd472b87ed1c8a09940a38e4303fe049c71d879b1cb2071c14c8039041e338c3b187710be6169c2d58e51093209ac1928385074a0e7471f87610c1612ec72947ed824e38ec671820f02e24c4c3cd8e591c8e05fc11c82eb028e390c1768e4b066a395c6ee81c70532025403686bb0f8e227c8d3912d021e1fb43b185f30b563dda3f6c20f071e1a141928df8866b00c40158039004600dc3ba833526920e3a35dc1271c76051c721823905da392c1758e4702fe1e6c72c8171000e393c01c8023005600c410784e509be395c72887750d0a09961c794271b8508e6723817f028e390c0038e4f04ca392c11c88b5210908e67238ddd047109960bf8ddd028e390c0938e3b20da001c727802b0062083c26a84d901c6394c083908482ff37743cd8e59028e390c0938e3b038e001c727810f041e0adc1588e4b1c8a0bb41948265047205fc27285a71cae1aec8b5479b828e390c3ff879b000e393c0a38e430ca6049c71d82a51d1639123cdc0071c9e051c7218653024e38ec087802b0062083c3f6879b01ca1f046ee87eb01c6394c72382ed09de13ac7258e491cae39441d191f111d91e6e0a38e430f361ffe1288e468f37049c71d81471c861e6c72482ed1c96001c72784e7038e0a6404a806d22ee22743f68653041e36023cdc0070f36393a3f6c0071c9e139c0a38e430ca6049c71d81c7012a0a6408782eb22761fae0038e4f024e38ec087802b0062083c07287c101c6394c27784eb1cae374c7284147806e051c3f58ddd1ac6391a3f5c171028e1fac01b87ff04711fae0038e4f024e00dc2738e59056a1fb4123479b89ce08e60938e3b012a071c08782992275051e0b880071c9e049c0158031041e051c15a823909aa13648b680e28473049c0038171028e0ad423e8e3b038e025403682990f8642bc435912e828f4c4c9dd86610df204b2003c0071c86051c7d44007828e356400382eb006e3c3478f4147828e10b40119116845b049c71d802b0062083c3f54147824e38ec0878039028e10cc11c8e5308ca119c6ac9261045a030405d915f223e377a116c039028e10cc11c8e5308ce35640938e3b005600c4107879b1cae073c11680e501e2038c72382a71f1d1e6e11c8e53028e001c0938e3b005600c4107879b1c8e1fae1d4810d1c9647741768e428f3700e40a384330472394c2338e2c8473051c0938e3b005600c43cd82390382073471f8e4b24d23cda11cc2391cae157c093879b1ab249843e08e3b0532043c11692471ca2226c7c7479b8472395c2af8e550a5b11cc3078e3e84731f040938e3b039e136c1168d5908e6456a116c039028e10cc21a81271c760a64087822d22be448c8578003122108b600382eb024e38ec0af8e491c7e08b472182ed239a392a116c0370485051e00382eb024e38ec14c810f004600dc07080cf09aa13e427984ed048e) (ReplayFast.packedGroup 6 0x1407c8d59008a390409580131c9e03e46ac84db09ba395c72c865d0471004e07c84d909ce13947298e590026395a022c203000a033407c8d5904823c7c00280cd041e04342718e531cb2136432e8e4e8007000c1218e43000f344407c8d5922361212001c0f91ab23e3c0038e470006392c008c0f91ab244647208045000a053c71d81091c7e057c0868e53039a039403591ed1c8a38443d590ac800f000c07c8d5904aa093c0038e410406390a003c005019a03e46ac824f047e390a001ce4b000a032407c8d59000e090c72181ff012e02647228e510416000c7268ecf1c820044095ce53021a09547234011800e025c722820b0132394400280c91d9e39040958a72800707fc008800305d6053c71d81cd000a039407c8d590296391c08681091ca638fc227815f2506020a0ffc14f1c76073400280e501f2356403588a90fe207fc0958f1e83ff053c71d81cd000a03e46ac8e5324ba043471f8e47072633aa095c00501f23564084812a829f3eac6a5822d000a03e46ac814f1c8607fc3968264829f001411681091c7e053c727810d1ca6159c784414f829e215c002822d021a394c07c8d5908861364327842484cb053c42b8005045a043472980cd01f2356467181ff0c92472c2b78e4f19f2473a0a7c005045a03e46ac8ce30486390c0ff872d029e39542ae90d31e1a090c6fa414f800a03e46ac822d0486390c0ff872d0f4e042471f810d1ca6039406480c7000e338c22c816b029e54347208e4d2232080c1828df2845b03e479b4005800a052e07c8e2c800b0014723412b82fe38fa002c0050c92052a002c0f91ab2001403b8f8e800b242407c8d59000e083c671800504a609640a58e431c8239248ee82a72232080c17f913709aa0bdc0958df31c9a11541328e4f100a08b47a342659c9a392c72c84f909e613b42158e570efe13346e48c62800b242410782ab01c600140a5c0f91ab2094c12c8e4325023902002c20f1212005c72980f91ab213dc72884fb1c9e474443087af09fa395c22d87c10556090c721865b000a3bc40418e3b1c9249d40a5400581f235640038ce3000a011c0228e4d1c8244641018df305d60c146db42439f5203e610780731212099472c824301f20bb472382ab0d5a038a176cf7501f3090c32482ed1c9e099472c890900e6001c67180cd020a041c7238e5309b211041b38e430cb6095c7208e4900ae47cc10182f7007a1fbc6f983c307b239342108e51229203e21b3c0cf019a24241b3424392120e747218243019a033c1b34243873a099472c890908e638fc039820f1f4e391c00b82ab1ca6090c071442780b242621cec2651cb20ad4a9f9279004a39046a9909885db099472c90871c8e40c41ce82651cb2421c72382ed019a49e47d3439d84ca39648438e470cba3e9a184c05723510bb61328e59210e391c27d890900e6083c07182b51f4d09964848073000e0994324864d0c96390c72782991ca61f0426e83091c82015c1019279007a03341e183cb07a60bb47268e51086a21d2184cd5304ca19243258e4f0532394c3268e4308e638fc17684691e110bb604591ff1b610a660838ec684cb1fec184833105da0a6472784e704ca394c8878e4d08760f142108861020e01c448484731c7e083c9438e45053a0e7474087c71bba379c723439da22a40846b2430985321a644848073000e4c141848057040600f43178d8a86131a6414c830926090cd614b914a8613099472982ed020e24241078de71ac90bb61328e53055b041c04742658532393c5ae8e4714e214b472a82991c9e2d7472384410f8211cc71f846f1c9a099430591491cae21dc84b8d9f1ca10a6614c84ed08e61a647b086c50eae06ea14cc90900e6001c14c8e4704a2095c7218e4100ae080c01e83cb07ae47f214cc909041e04148ee8ac11c8509ae27b82ab1c29099626c8437237d090e27e860b1cad08e610784f91e3e0a9c0ff8f8c845b057c6f441ffa22a042471f810d1ca605fe72482eb05fa0be471d8e791c95053e022904d1c7e09540848e46828f459c76683d70d1104ae0778e3f1bba391c3e08e53041e217c8ab41278892481201fc1c524dd005e08690528027356400b801315a1005e484820f1e6e0aac8f7401380ee15da003cce3000e393c0a38e3d025204ac00984e709ca137c72c8e571ca21a0437f87731b5d004e0a38e3d024e38ec14c810f005600c410780131cae005c0a78e590cfe13f4071803f1ca6497490081071c7e391c6ac815f1bd900fe0a78e59007e390c0098e57005600c40bf8e3f08e6514c85d417f802e053c72c867f0026395c0ff803f1c86001c72781271c7601b414c810f004607043dc9123229635640b0914902fd053e0098e57002e07fc0a38e3d000e393c0938e3b004600ac0a78e472402394c1168e3f0f7242e46ac422d802e004c72b802b028e38f40a78e472402394c01f8e430532001c72786531a9a4504938414f807e3e9a00bc03f1c86001c72781271c760a640a782391cb2194c00b8e4b05521ffa0a7c0e1007e390c0098e57000e393c0938e3b021e02dc3e08ddd1ca6391c11682ab054a053c72c8e450fb6194c7d84239807e390c0938e3b0532043c15b82b11c9639140e682ed23d100fe1218e3f08e6356411c8649024e38ec036803f054e391c6ee8299055a391404b82b31c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23161678815100e4ebc462505d813a4c722c3c5890b0d3fbe2f58cae970b4b7420a4015970a00547f74e698126026473445bd8b7a13d4ac050538e0a1c1c651504f812e024c04c8e94931326249b9504586522fea1f6c53700a20fb2819c5310a5e00f2818c7450e9230924c7c98f1c0940ae3ac9394a04f027c9684c8798be321c1f28c92a0334334a3b9008a01b1c3c9244fe7a0ce41ac9ae4f379e6e42727dac07300aa55b258cc2210f1d1f0610e8b188d23016420b4495892a1bb42ef83a1247912560b8807302061f0434885df092a028407c868a9f63162c65542c1870e509c16046918bbe12542e485cb0df21a4407c87750051125606a84950b92172c81186f90d211f062ef810300e6027c3e084950b92172c81186f90d113eb63bc94530ef53eae0d892b7031d3a4e04b80931d253bb677691e114693ea63c192d28cc71bdc37d8662969f2d3c64a869716c52d3e34a8693169d3e9e27b92909f3b1c642f5881695872b0c1cb4f8f8d4a4e8a17fc59f05fd3e3623f946a904f0d444138f1e9f0f16549fa4f798d464e9a1ffc3ff1cb93dde4428c089d434d0401e86351d41251e451884303da43fc4a3861293c7278c1cb4f759c8a31a27b1c7d326513d1e27b84989e7b19e433e8c2c9e6f55e48274f33a12256042bf4f2fa59a3c02793c34f061d3c7e1a8832c9b0336047fc4f19983a3724626429b853e0a6c7e54f0f86da3c3a388c71125fd3c2638c8644978b0d4c4754ad995b22f1277cc6a5230d36260858d889be307446f84dc983da372243ac1bf10e93bce2ea93c493cb1c3c4f24ef1869a504a45dc7451175391672288249ddb137c97d4e3b88ca38ea408c49d10211f0603987c09d8f13647ce4ea98f063c9a215c72d085509ae050826a9d1718b4aad4209841240aa740c0e725d939e6396900c9cc705746c34e5988e228aa72bc729255d39560498e62831f076c0c745a98e9216a2729c78b21ad3946039949e8dd31c1c3744119886e04623f3c1110fcd393e27a944a97330d2c5cc45f58a5217d2726d1092a51392e27e95309c931c24a2a4e478e063d8a36fc7070dbd22ee38488ba85171a541454e45a5b653621b9c3732929390e2f1937e8a9716142a54e418f0651ca71fc5d1252538f62ef93909c7713b48b84e378e061c245d24e3388be4882716d1670ab6197ca834e1b80c244126fcc277228937d61a595b09be7017c1e684c1082537c615191b49bdf11949104dbb887636ea6f4c6f51f0d1f160e887650f89379e97390329bbf04f409d86309bbb0acc1224dd9879644ca6e9c7030b121474251c8e32222224c25185ac9b9355d48c1896e9b8f18442d684ff08fe372a6e2c82305dd20ee3c2883a940b1c745024dc384824a04a4c4db78bc64b626d8c72126a24b0c96e82b523e536461a6878b29d5293e27f8a4e9b1313c407c4d81a30655d26b2c40713993566396857e9aa7451c0ab4d4d8bea12544d880e29a971ad466d4d358e0a1c1c6334d118e161c8ca9386fe99f3189c85582669497292c366454f8bc2153a675c0632b99338e2bf811b2a090856138821498c7137499d4ba39ede3c740af8de096bb3f2c1948fd495eb0acc1234ad18b3e1cfa41dc83b0ef52b0e87d82ee95830dbc41d941c95670d6c5964a738bee28b6294900891d31c243a288b711d24ecc4218609072d142626c85088f7701341f487bb0155289645f8ac4940308b437c8e3492df165c7fc49118e12517a487c96f1ff122d62ea870926a515be038856e914343543c58010913f200c347489d89fa0adc3ba889d03ca227c450834d037622d4487809d29d24354387811d22d606241c782f922d2495c432490f913a4bc445048ed827a1534a0f48b5913a22841a681bb26424bc2450c89d056e1dd40f2838b113e062479f47b989b21ee244fc1b726de4bf244ec5df1e7d226e0b3921e90eb05946c4486b8df60b6c16c890e90bf51146e6882e90771e141de83bb28a61de23ffce1f094238723fdc06326d210523fcc05f1ffd1fb631387ebab22190a3ecc6a522711f060818a3c8f3b07b45f9479b86a20d6c619477389d61262251c49d094646221d5c11307551dc627092588d7706dc02d81b48d5b01848c046a18cf231ea33fc6a50cc31ca4a6a465b8bd62282317c6970d262d6a2f9c03b04e60ac46cd45778922335a2b7cdbb09ce1e72296c33d0b7d138e02b91168913567c38043af944a37c412c8f9a875b0eb41d784890c164b22244cf9904a637621d6c3ad04b209346f7860b1bd512165d0847d8cde2e8a239c6a9203110f62048ef2885718bc21786608843162457a43d9814213d493143d183be0e221cecef9073a3ad40b48d90873b058c0ae8d7a86cf54fc34543359ce60f4434442ff8a425592176c69913ed0996854940684874e841ca423f86aa510211cc03d0c6a09c4116c4910d1d083e1fb892c83ff1754a1b417f8696053e38790f0829b1d1c383948882971bec379830c8257136c0e888a881f30adc93340c381fe017405a85e525e24612022c0f50669004e5598a2d06aa0d6c5614011869a0efa003c055208900163ab952e8007001406780cd018e12240098e3f0006030c00280c701f2356410780071c960a540a68e471ca605fc0084013800a04247238003052a392c1498e431b8a386a001c003000a033c06680c70912) (ReplayFast.packedGroup 6 0x7c01689a120fe233c40a9503280e25d2016c01f005a032403487850e1e25ac0644069846a007c33c8267142d00be09989ae805b1cc4064807900ee01d42d2925f0afe36d437e91088057245400fc01f005e0db401685cd063e24ccaa180731242249c2a585e5123600ac49c85eb0e263bfc986849f219500ae3ec80c8803f00bc1b6802d0192035c015801f063e550c09f806900e60e2403e899112fe01fc72f85e7014e07a452d87151315029e1b281b080ff260c06d80d7014e265a03ec36d005e0c7c0398069003e00acaa1813f005a173406d80d700fa2944520807f14ae029e30085eb074a132203fc0c906e23b143398a4c80fb162c099931513ba3cbc53040738bbe00b2034c0c900ee01d416b8369062900be1b6802d0eb617343ab80db00ee01d40398069005e00ac00f80d92a8604fc4f68197035217942ef8499036a029c4dc899114a228e453081331af63b7c75a8ef500fe01f4118822f0286051424040a781b600bc24c801f0056550c09f89ed03d208a44bf896712f6029c4c1422981b600bc24c807500e6007c0159543027e0e742c289ed03d201e41149067119e235440a887d114e501c30985e70b06146c9e38950845301d4039839d0b0a27b40f489a5135604cc7e68ef51d7e16ac30940d986da00b43ad85cd0ebe1d5c06480db005e550c4818921126616242f285df1236126449387470a3a03641de834f036a241c8338ff7119a186c40f9443262236e20dac0c901b6035c96086011bd1036649380c901b6035c0f481a9014e241c1d292c10c01029e2c49067119e235443e88a7083a24f430c402d9e1e03240da81e901b200b405392cb06de51944d289b90bce296c38a88251369029e06481e901b6035c05385e70c02062445989a5137211dc4de40a783d23dcc1d289a5137226f44d587130bd6296a016c0a701b203240da81e9005a24cc49089390e2e519c52d402d814e03640da81e9019200b438b907f0b2e2354453822914b6179c7b9946514ce1cd44cb42298192295c1b7893a805b03240f48a51151217542c5878506de1ca4a9d802d0ef62984acd85e702e249ea053c0d9036a07a411480a714a217542c5835d1ee6298450e8a8486bb1c6c3b180c901b6035c2f3860114be06241a793d714f1029e0da81e901b208a421a907f0b2e233446a9069114e14ec38d8763019207a406d80d700ee01d403485e70c02296c30988170c2e282c0c488f70bae0d3c1ae835f2b36318c53c80a70de20ec229dc1b503d20364114859720fe23544538a85119e21f403c80751ee629042ea892f0a3614ec099898284531c6c499892114b6179c2f58f73124d03660da81e9045234bc06c8921127211dc2f385eb124e14a448544778e26296a06ccd2f0452036452b89c912de233c40a897f059e503c4a840d99a5e08a40da81e900f201d406c898f0e26296c2f385eb08ee25644d543a5819201e403b80750749263e2ea859703d226f423b86131f9a04cc4cb4477819201e403b80750bce0e966f4873120b20e946d140d98baa34bc2cb8229036a07a438b906714b6233c46a887d114e186406c898f09fe01e4039841d07be11da4c7c5e700f201d453385290b061cb43398a8281b3179c03c80750bd603641ad89cf12b314a4497c36d0b0503662f585e701b2035c11482eb071e34bc2cb81b500f201dc039949b0d3224bc4e78f431d9606449ac89d7046625644ce8de2925f34bc2cb85eb20ce233440f85e701b2035c11482eb071e1c5c0da807305aa0bc46bc898f03223b2c7a1892e9af30bac18f4d2f819206d469783b314a224cc015801f027e483c4c881331af134be11480c9036a01dc03a80731a5e26e418583a7241e37ea697c9dd1512036406b807700e60bac1ad838f14bb3f541298e04805b032449985d50b161e140f487292a76298401683a714ba1dea016c0c9069a01dc039801f005a34bc6fd4a5d8bce184c50ec8a310fa51d44c84229819206d411483b301921e141a6807700e6007c0168d2f10c924ee06487850e5254ec3bd8a410bce2872114c07700e6483c19941b581920d3406b802b003e08a4a51813f063e27b44998921120e152c0da89392a7650841c4492f80f201dc33992e314b9242e03c80750b061cb4339892e836b419c467888d01920d3403c8075036a05c471f8927245a14a448586731e7224bc2f38ee28453007c015813f05d603241a6839100ea01cc00f802d0f164c2c114893b0ec233b46858cc9232633d26bcc07700e6445476e8d77049235e276ec24b04aa3b7288bc15f02b2330a697cd2f0ec1445603b80731da235d41278ed2a2130dc418a44b78bb612da064c02d003e01dc03980c901b20b241118864a20b05c478f50fb86964c7a6b7c34f1add43c62d38498a1af07b430b4b7986a22de483150d3842e1c0285dc7472919262e96d898a8dbb1d4c36e863ca15b02dc0414f0f8b3a3c3a6f4c07900ee01d46f49058a1531534a9250a5a6061be480450a184e20d1284ec06329052b061a4836f28562b0284bd445107531f684b8cb90cf631f284bc6750cde31e2843c6890d1e0ac493e500b8a1a145451b46df8dbe0b9437086e7201542163a8931aa0e71b143639393019a038428c91a28c5718ac1018642a0db0e0c6e6506b8e520df43c186610d8a1b1c3bb837f23dd217e42f94450cc1)) (q (ReplayFast.packedGroup 6 0x7c78a48f7803e515a468c01f287121b600f9444905f007c7014803803e20ba3ffc01f28a51e8600f8b988beb007c2fa477b803e30da3a6c01f2a951cd600f959c86d7007c1b546e1803e54aa36ac01f268119a600f94268ccf007ca164617803e394a308c01f1c85161e00f8a3c8aef007c8ef454f803e49922a5c01f248914ee00f92688a57007c75c4527803e37da27ec01f20450ea600f83a88993007c900449f803e4352071c01f01c500f600f803c8903007c29344778b123bdc0578d3500ce17546308693118643643948ea906f6161c9ce8e9e881302bc204840b18f202bc63080db0d264444a288c72881302bc204840b803e1ca41be8e570f060d2c8ce85e50de21bb4aa694f101c61454058910b099e0f3420a8ea913360cf484e4409815e34d47bd847706965144010806711862344833866b0812179c205837b281620940b8814d18e1102e5b68bc708162f2a23bcc5d17165144637840b081b1a5c59f440b80ce4e1c9e08dd30bce10263c18f1727122f3a1d2c6330a550e761678429167d0db635284910aee4c0c10986f3055e3aa2010c69500410d7635287830efa1ddc37a86f30e56171c8fb899a815f050c057432b869a177c4c64313a79a2c9a057c0af06ba0cdc1898c67003e283ca7c866f18d10c4e1ae806706da0e741898b3d17121a541954313874a0c4c16792a5151d0e9600f897929f219bc5c6439d8e3e30b459f8b8b16fa0e361a78ea886db007c4e28c0329f219bc602435d86ba2ffc6338b3b296a1a540338b19170d0d7600f835d015e1e0c1b68e570b12288c42f8515058e1b321b9d555180d0db6033836d18de2cf45c486950442244456f436d815e0d7469a836d06e631e45a18b8f0627088434a85d106250dce28e806706e60e3434a8b110fb22c6c7fb863925e90e362e8851d00ce238c8888893114e0f7c335838d270e371c2f38f171cbe2f3a1b9c01f0f0617941a687610dd641ec50c86a513363aa43bb868906e60dd427a80e326ce1e821b6cc030cf2301a1aec35d18ce31ac507866b1ee90d761ae8c6f18e62e2459e8695044252d42c48e4886bb02bc1ae8d3500ce17441b693090b0e3bdc34a8b1886db0db42e8839d0d2a2d0c588946d151d0e762e88067073a2e3c58c8b42873b174428e80672222237447183df1116229c33594dd071b2e34a318dc686db30b459f8b8b0cfe0d961a78b7c86bf18b4334435d9806300460385d1164e1a54aaa94db16e50cde1a685e513190cae11094b50f1d0c4e033878e84730abc10980a725dd02be4fa80ae80ff335c03f899a815f02bc11c82ed8d561c9c316946b212219a211ccc6118ba19ac62f41b58d4a3ea40da86c481b318b4a35955f2122036424c422f803e4a7472b885f058e3ea206cc03b279102be06c8c6f18e619ac0578c7081b308bc34985d301b234d4033823918d61d4c418866b18d23c5ca35882517ea179c23f834f04ba01dc373832a847308bc1f386a50d26174c3c18d3500ce1b1427f823508fe45ba11ac01f0d4a1e0c3628fa9253a433c34483a90de63aa2117cc790ce602bc63b41b5803e1cac8fd83a90eed03666018c0717fe0f9c3498c0117fe555488840afa54e42446a540a78dea56042de8f3080cf1d143a38067014e31d40c4801f0e8a029c03380d90e8e31d451380af036a176c3138523045e172c24b94270626007c3a28747014e31d40338a2701b202bc0da85db0a46172c24b8627045e09c411c8b98815f007c31384910d1e09c4057903308163972057c01f0922189c34782711c6a02bc11a833708160fe4ae241b5814e1d143a38c750bbe029c3a2874718ea14a43a280a700ce1d1c63a81890e8a029c06c86270e8e31d44d485ca81b31d14053874718ea289c03381b50a460bb411a83f708120362176c745014e019c3a38c7503121d14053874718ea06d42ed85230b964f9c2c28745014e06d463d874d0e962d145c894db0b3e320211cc94b03ca176c29185cb0e1e3ca413783390d0e25a41c64235803e38d40c59009092217748668515201611cc137868c815f007c71a818d2012124419e889f0d1a408c28a80af1e4106d605387450e8e31d429480a70e8a31b43a38c7500ce530c47c8c812892179c0da8b908463007c1a581892546125ca16422f881a3e8c2aa422989fa48320dac7450e8e029c63a80670daa06d40978a6f245906d63a68e7a828b0d2c96741438f063be206dcc6b29de31e206cc01f082638d40c6823881af1bfc064c01f1005029e053945100cd029e00f87470d4a2854835806680ff18cc7c0407d84ba0bb2033c0670e9201f45f987850e8e3be4600407d8e922dcc3a4807f180e1b84053881505c6086c3a387491802177c03387810e1601f43b040a78e92019c03f8c070f021d3442188a3014e161406485e70c2213fc35289e721c103263a4806700fe3e3c60340a78e9201fc60392e500cd01fe3a387491802019c3a686e10daa1d2c0538bff0a462b142cb8e47146643ac424812f119e24b443683df0bee01fa053c7490e9a51b4562407f8e8e1d24600852300ce1d343a59557201211fc5fe84b309fe1e0c35289e70ef901f61a58b2680f3303c0dd40778e8e41da03ac3f70a9d01ce3ff8d66803f007c33385e72a5a27ec00f4069a3364d92016c3c507d100ae3c586cc803f007c510802b046a) (q (ReplayFast.packedGroup 6 0x13dc071448596b63064aa984848023052c1ac81830d82145c3c58909002207cc2394555a9361082215c5210b0510863398cba83071e2c0c186c486af19cc64941838f16052c48483590a1e0d5c1ac85170a1e144406e818308421be4376842a830707cc1a685df03061aec05a936e885b14a44d8442b8de618cc93e84990d191086344868b093200ec139439b8ce610821acc6790cfa2642109c2130d19052e0a5872f062622cc0c0835887171e2c0bf43598f16242435b86a306af127c36343138e5e2fd439e8c26861b1484186430f87060e04183430d8b3a154a185d4e300790c1e287851701c50c161bb837901c5090e3aa86cc8297052c11ec6a3085a0c3a11dc3a90d89054e26587f9099d052e11d85210e1e0e2c39781530d321aac3508a0b0bce052c32e8583060a1fba0a5c23b02a61a641c586ab0d421ccc191949b069e148439789091cf20c34185814b1132159c2f189ce82a724243ce823b08561ccc484832302a608f412193bb0daa0c1421883130abe0c1a189c5211e76178c7c5813d2056155484e805f037638ec4bd81090d91090e399832304760e2c39782430bce0c1c47585631e4d090e11d81530a421c3c3978243061e1c3c32c85648487197c2bc41538e5e198c357831102a618c211dc2430bce0e2c11d86990d56282c350430f8c5a362a11dc39b047608f421582430bce0e2c79e872f0e6624242d283230cae410472286a111d62f141a7835906ae209c18782d71356265c18989a8904f24240a981550ae600f481a84e700e2126c2f280b312f23a8c81e809301da11043de439b84860e2c3978909260a198c1cd879d9c8a1a8633e86a084871a8c39985a51e2e0e2c79e87330646195c3ce8ff9207e235c42493ad04861b0c28a9017011e096c707479d92fe1e7418988268e231be432c85828d5f1cbc98286630ace0c4232bc6790cfa2b8462e8c67136a2e2a1c5c5850e661c444e283070d561abc38785210cae0c8c1c546578cba195c6ac8155060a25a48b5438b921226f40f28f3f07161b4449c93e8860f10ac2908909064627241838d59086219644e787570bc2176c7228a9d0d89273e38794e312290c1e11d842b0a4224240a98307007a2094a7187570bb6422436249c9a60a198c71849c58e22148438785850e5e24242be857902a610bc4e286310caa24542f194e2938b1cbc1828e268c63148448495070c62538c3ab85e120e51c46399867d0e2126f6397830d061615cc44c49b98eae1b1a4dac5d928d926ae610867717fd26a6562867715950e6e2f385730735265e5b9867716e925fe5c886771759209e636867719491e76583867715cd1e6e40391ad232d0dce1bd90fa862717549de414f8bae175464240af86e61e2c1898c07069a053c63c8b8f00ce31ac2ea8b43015e1a543c743738626006c6408c31180e2f4463c8b8f06e631ac3cd8c73104e07b4572479b8bd6087ca5b43738e0a17544cb835b0e36019c4d788dd0ed631cc8ac85e70bbe44147a143138626247c1b987118cf256121b9c3730e221e6c33c8f390bce0d6c7fc88cd20d2233c414943f18de177c7a1817114362e2a3cdc97f18051c4600d8c7b28922e4410f92f486e7006c0338bd3179a2f24ab08ff90baa233c9e68b1a8627006c3cd89b5062626a43ce837315a6165c4b78f39119a17ac4d58c2a86e70dcc2c285e3091a04bc6e48aa30e2218244af479d80361e6c4da8bf3158a1e742cb86d29353006c6048c331352165c57349a9a6ee07b45734313936a006c3cd89b9062619e46338c2d1dee0dce6e482d520ce3ce47f38d812536233c46b84e910522124a539065232e0a444d44313936a300c5ff837320ce17544678067062526e600d8c0918da1c5c5c88ae7005f164401749b580362f4c5d98bbf1b922ad24d5c35b20d2456446385e713560cb24d7c5eb21d1209e00688270bce26ae0b8894a935303d485f4885a3da541a3cdc885177e22143cd8bf28d6f1adc95584f319b522167bb8351110a2f4a11cc7830d4a08e475449a5858e438a4d0d407179926763c1896a924f149c493496b8e1e25aa4cbc695168526463398c76931f1a94362401b8036178c38789090e521e0c352867f0ec23ea43bb83a91ec108e611c807e887b04b421e803c8eff1c9c35a877e9317086c10e8b8a93131e141d3893a80e701cc6b6849d095e35aa4c1c2911f95225e1b8889710d901e603c81b892ff2ecc59393ab16e502be0578b8e90bf07842c140af84422d0a00dc0af0036102e1b791e7081611de163840888170dbc8f387851de2102672b885e8037006c2c292e50812319c33c8c6a80371e0c057840b0e1646742048c2908161c7c63387831a6a3dec00d894715b9102e69a840918ce31ac0578477119e102c00dc0671ef6006a23bd0670cd62f24a7b8c68881327d405784092612102c23b401f803e409a4bdc01f20b925e600f900a92eb007c84b4967803e2b024acc01f1311254600f8ea0927b007c70d493b803e3eb2160c01f058124e600f8dde9267007c6a6492f803e362241dc01f1075249e00f8a4a913f007c44f48ed803e23b2435c01f10d50f6600f83d88c63007c31848a1803e2282239c01f08e5217e00f885e9243007c8a1491b803e3b3a00bc01f002d03e600f80f8922b007caae490b803e3dfa483c01f146d240e00f934891f3) (ReplayFast.packedGroup 6 0x124e1f3853e806b00d424942158c6a085221ec78b134901d62928074841f083c21e40d98d4603622a2c13b0a8918c615186308adf10ec2b740c3ab86030a5dec52122e91436286831497231ca49ad422f845e2e4252bc785046a3ea435282c5058e1b1449083750ef21df437b86eb099217ec85e8a5697671c3ca144b99843e1e3a5c8c0111722221631688849723247c380818307363fe446788150cf219cc5b08ba9280e2fa25c3cddd27f52a461709100943b33dc50e8a9096e70d349674b6d86965022536c69914d9029e053868891db1be4476892c92d31c344b4483b8e1a1cd22b6c7310ada415a1b8c3710e5620ea5a2c5df2b0519762f1865d0c312cee35289f696630d3c91c490383be038a396c72d12051f6e90c87da964f1a8c31687591f4a1d9c9c98db2963f27dc739827301c24a4258dd19f08f52c66143880928810a1640482848eff55c4977877e96231ab4a2e4b0f8bae17545a34af580ba46ba56fc5972ad52b06644858b15dd298624885dd1c6a172437c876f260528865308e8a89a302c426840db9442036a1e7c705079d26a662d8cbc85670acc32c4247848e2bd44d44a5b8ee61b1252bc23514ae296c379899a953b162c6514a898d161a34319849895072b3c1a88abe94df057c7584a6788e61a2a2f9c0c90be600f2530c73d2ae1297e78f8a4b20c5296e3c186a51f521b14ad8803b0ee508e63c186a50e52050c11c4a578f061a9411cc2390eed29462ea8bf6949b1794248928b0fdd292e12e8171140129063a28747196d28f63178c8c9473179c34c90a4946f459c8ed86888a5f56c47d244978312177c29784970b95282e326864b1fc917ce2f98a0a91e31c6c3b48dc511e128ceac285932b15289e3a29478881b28cc3498695168d0086010840d18b928865108a27194528ce5a986971909289e1f083e5192928861f183e51911287634a8ce89433518423989ce942f10cc958916701c2084a35cc7290d72534a507c7470e92306a505c48f0d1d27ee584858b194d17d67d88b0a892710b424985f493db129477649e595be17ac57349b98c5a2792497c78b13720f0449783ba910b1a8c4428bf48927124c07149d793ae37824f3c5e109a1058e7ef81631e3927764ee864d0c9e40da4eecfd90c963f8a4e2c6c5138a1a224ebcfd908863f724e7c68b0d1a028406449c99e1a48fc1df441580c610524e2c4bb1e2509ee7c88e8704f63f2a4dec0430082000a4dacde7136a40bc70649b5a05a10dc70349b181c242ca4d5c5df261526a615a8778932f175458f49918dc614fa4bfcfb31bc125e61a7877c92df175c60549398b122a92499c21f2735243e0478fb30a7a52ca476c13d0276242a330c24521ea0acc33048d1843e087458747cb81ce1f2a388c6f30e21225e1b7889686b30d6463e47b981ce37e22dac0ef0f71042e08585b48c53006c63d43f98c520fe244cc0951cd121b63819052841f1494107486b8b9e371a2a2c54511d9209e3a28f828ff300e46cb465b8b9e196a30bc9c30c2d1fbe29489328fc70a9c6e143ab82d20eaa3e2c70927691e3e3a4878e8f3b1a54a5e472fa8562342370c063082d1aee2ea8ca48d6f17545a946b38b9e3062358c5cf18211abe85b85fd10d91aae2c48597156d1a865838abb06aa2b52331c3a90eed197620186468317062c32e85c90dfa400232ec18b0b9519663c1956310061982202c40517b90dfe1bf8dcc8caf175c2ea8bd48c6313a43e24619a836099a2c8c521297105d60ba932c871f525c1c7458d8e2e0b34099859114651596491903b02b24dc22a1c5990b1a2bca202c5d117c50ffe386863f0a850d1e2f18346802306d4008438187021acca68439f8bee0e7a1cccc350d2e2cc21b3d28706cd00462b2801107320ffc484886b0e621c343138e5d0dfe1014ad691a92a4e13dc34545658e0200422aac2412a7e4ffa2a1c5430dfd081e37d820687f30fe43204207840e190a286c2a727950fce28a850d01c50e66399826700210c3e7fc88d71092233c4148353121e2ef48cb41b58f0624240da414b87e61b82008c30f06ae052c2b28011061e0b5c0c186790cae15544b781ed11aa235c3f188a710922a143398cad21f63ba41a7812f0732096c0b7435786f61cac754430f861e00440a586190d4a060a187c14b00220c3c30c83570305186633c86570ce63c621abc7830d890c3e008814b06b2242427f85110c320c3c1ab461982960d6428884ff002253441abc1830aca19e432b835712de175c46a88a70c3207b42aa45658cf2165c32b45558ce63132008c14b06b200441b4834911663e7c3c589090aca0ac431885550cb118c63c584f10d82145c4bd83be8acb1e2c362814b06b200441b488b31f3e2424287851704de06044bd88a08aab052c00883691f3e4a1c16b88b303b64552210c0230169060e33c8420802300440a58371069e060c34c8631073619e42aa40118022060c318878b12121592318c14b06b2167429081830d321e2c48486790842195c2cb8a0b0c62179c6ed86598d9a1a9c24f46578ce62c0a318c14b06b2145c2ce85210d32242450585e71bb611ca008c1830f16242400885658d6241b42048485893e3bc2008c14b00220e6c0c186990f1624241a6867908423fe446788cd102a41a498384850bbe159412187608acb10b416282c70bea)))) (q (q (ReplayFast.packedGroup 6 0x3464794427f914207d4071406f8f160b5c4ea88b306d2060403786a7090a11ca037c3491f3e09c416b946b17a20da43c5896b116656f441d82250fb20974757832507220bac34486ed20f61d8411781a1033a185c0cb8785169e13541df827f1f363f147de8e831eda01bc14f8099128d09fe15c84d5148251649bc839112d220d47c98e7d1ece3edc03782a101d209fc7dd81c524de1ec4837910c906b0e44151883506c237c40e18f6b04ff09fc9ea48358546135441a883d0f4a20fc34f869d0eca19347ca8e751f323d94712827f09423e5a4b4ced51dae3b440018ec1054602640378947838603a466c483b8fda3e7a240c13d09011e1635593e3043e2c5a397d4df16151aae9f18b628beb0d34386878520f1170e12e907085df1c6c177951d118d15c616683552961110e15f821b279d0dbe2ea81330b16251c172c81510fa0b9218ec35b14090b9617286e7278d080e8dd906e82a3110c2b8402b8e0a1c245c54013814204a41ed80130932038406780df09ee274c364878b0591004e09480130d921a0432186a3040604a400986cd0eae1e1c90e86c90d02190401584030c3100ae0a883db0252004c3648685243a1a04321864100ca1cbc3668787005619fc208831d06de170c7ef8251202d170e237951a86df1aac1b785f5202609447ea4151814204a400986c90d02190c320806507b620ea009c3db01421c340a885c30e02004c4e6862500ca245488c86a32a0d004e38680130ccf1e2c5b940138e024a040a885bb0b8619fc6d783db01421c34a8881891ba21e5459c8efb0c4e3974adb868b00ca437470a87d70336199c4b48319130e004c52e49ab965a1a5c60648378222407a3afc3190e4a0c8a333c62701421c343334571937a020a286c6f30df6143487b41518c4e190c2b887590ebe05447a146ab98421aac2c58bde8beb0d6c56f883718b50dbe1b785f48d7f2acc59245718ae21afc4d546678e6a055a2b8c3db0c4e397434580650cce1e520a8c70102521b148d186810bf2190403284f5025219fc050870d1c2a2ce41118d110ae2551c23d826682533974094846b08be13ac9488c3d02a24e9237ac7950d8d054609485170c4e397438084eb252230f405086f502a208146e88a6682a3117c37a846b09d64a44050891b268a171c3ab8767060e05442c041299cba13ac38686270e024a445438523187a252c094867f0e46099a62dcb0b06b62b3a094c6ff214e04a448d4c3d8cfe30f40008266987b30f438086270142145c2fd8a66987b13ac72e85f925212e76038809909be452a0ddc1ed185906de0dd81b7023a45a2468c8d11702086c59a4a5b96a6086c5ce49d9a0d23e72287c50f13a5198e3c189d9046917eead1822486ff0dfc2fd85e5040a089413386191bea3ea21bfc37f0eb21d5c2fd861904490dfe2fd820506fe05fc3318e5d044927663428a5a8cc7430c207891b046a099a2fdc70b0f0e08941bf919d02fe39742dcc48913b10dfe10282730f2a16e21aec6a50f064a7411a8fa90efe0434275837f06ba266c37986631d510d762bb85fb0bbe0d721bfc2350efe13ac7d4810d0d4a1dcc544803b054a15dc1bf8272986f0dac53c4c358f0a2dca619c47f0b61232638388c8985708849274c278e124b5a610c6ab157d15c62b8856b214d23d646788cd111a41a447a4509886e1422608c33b242d2dee3e9885709ca2dec43444bb89761d8258cc2bf1631303e8808498981703349254c0980d601c47044bffa9522cd25fecf2515352fce7ec84e51fc123b620188ed0c812f46943957b067d2f2e54290f91e01263e398898e85b70b6c99f4bc5869e0d4c87d8c2292eb14a4386862712e9254644b895087ff1b541ff4b598c4e4c0a1b3c7450e8e32c2101c20306cd2c4e5c081ed15512566320864300ca2562546c6290bd631ba530c08b0665274e23986c492230884488421d843e087458949b1843a087c546498f85b65052496c5e3027a4274496448b8916372a4c4c5d11965123e2ea8caa8803100405989d2885f175c64b43dd8c5a10bc24783f707b918ce3198f3692eb124484349678b2e50d249cc5d516b10fc62ea83f08e571a6466d4383ab4e00b21c0c72b07023aa43bf838307e523e63c186a525123aa43bb81e507e5052e0a588f88f430d2c9f987a1112f0fdc2478dca8eff1e0c4c745138bca02cc995435f8d6a1dfc2af835e877b0ef40c543f18b9e30f20c5c34b12721be40c543bd8bca0d2c1de938f12710ef60c48a608777123c1f8863329210dbe2c4944683e7144c88540a5869a17943c29337133a02944b3898903e607d41b7834d20f626c41dd436f8bca0d343c2907b266e2f144ba40a5a84202941a68785077a41ec1b7437597a2022a1b7c36f06ea2f2c0588bc5112d2f2e2f2834d1796364a4d2c9a512792f4e3c5907a97a3041c8854939892235fa114c5971271062e2f2849126064b7c0c4818b04512f2e9b7811d2a4a274c1c449a580764ce23d0c9a50f4108c62f18189046204f484e84b685bf56640ab82df14f12f2631b8bc7844a08ba5e2c8032b8126c64d880f90b0e1a2a5dfc7050d2a0884837452594be4c0c41886990a4928e69ae8a3925f12696138872e928b006c130c6a504c110f6352843d081123d69838a6d128914fe3c19288842b0b7410a40a78df2029a292c8f526b9) (ReplayFast.packedGroup 6 0x41c7ee840108ae3f7a200c1071fba100422d8de10206157c247cf6f085f182c7f04401820e0fc67ee84411fb10e363288fce86db37842248fd88627236c13b827d8d0a3f2a13ad0a9090508b62b18ba283ff157c7f041b5867a3f2a0c5c1c503823f842b18f1c820f041c6f0810d029f096c7e7407d9ede37845d18165204a3b7a014c38d005229cc03e40298052053c0c583f1036a185c1a88b7d173506d61a5807d0b9a0e340da81ff0cf2506c95441b58e161e048ce407d871a173403e834b077a06d4954867922ca07fa0dac38d00fa0d2c0a2d47b19f101f61c68029036a01f4248822d028a545435d422d845a01f60da8029029e062c1f894c10c2e4aa41a8871b057e440c03e9410836b053c014818b036a0fc4a60861706a20b545cd8221047f1e7c30294b6836b00a41c6849128d608b40a2866f03690516248835b028a1a64852868d0bce09744639195294d08b6014838d029e062c528827d047e4ba451c402980520e345ed83bd06da00a41c6818b17b60ef435b869f045a0d4c5be8770845b00a40a786b0836b17546544029836a1734217802904ea1c94116427d8baa305a116c38d29021c2c1de8491045a1b7c31a86830a5d08b62988491045a227c37c84010002402213ac38d077a0044247827d19f21494337831304e910be0da94c1029e0fc41c6818b002207fc3858787233a2e6c5db8616871b062c1c692eb1726086c21780110cad0e360c5838d04362e4a1c6cb930316053cadc82bf28b21d4421786570e4a1b7430c879b16fa0e3464546dd86960b5c0c490fb068a0d3c12e8b18885f062c0a795b9057e51643a894072a1e3df440c8619069e20341a58189299e0d0a0a7c42f0de61734ac18bc9029d10be21785cd0db91dc62ea8b6e8de71734217834d131a4bac36ec78b20fa505c5e9878b09221d9ca9083f314991ade2ea8bb4885f516421782250bea1adc67c94588d6f0cdca2c442fa8b210bc19b81fe885f19e438092a8831710bc36e818b0b9a19e4ac186b68dbf14a4843442f83161e24385834d085d14962ea8ca284fb175460a418b83164f4c5398b0e831709f436e93d3161e0ef40c58c5512721b7c2f385250022265a292d0090df2149236fc27d0dba1c4c9e98b0f077a062c62a8353102e23bc414801114be265a36ec5d516ad14c60c385311c691ac62ea8bc08d3f17545f046198baa25ba13ec70b0f0e09f421746178baa1ac2217d2cf27a509f613e86b70cde2c9c2ea8b5484fb2c3c9f293d28317175459441458e360d6c3b488ef1052529c52588d2814f1b548a340a5975e05140538cbf0e8a02946298b67031609742fd870119720afc5df418b96ce029c65f818b196617ac38481450e8a0dec65c8695044209f446e87530d32222c40e868d05c611fc9f7437b99f2561a13ec7090e8a1a541108753277e289a0c5cb6704fa308c1de8c970312177c3848145014e32fc3a2834b0d2e1d4c40e818b19721c0410b92971621062e0528c53028a1c240538cbf0e8a09f461183bd192e1a5c3a9881d04424e7430c8bc517dd0516053827d184610bc2e7818b1965029e3c1827d18460dec65c940d0e1a051431386a50ca6029c9bd437b975e1c243c1827d184619fc1bd8bef0c2e46740a28c9719661a4c85d93d916cd185e5d7827d18461e0c0bf8ca7014a314c37586168ca71bec33f83391335186638485f10ea607a440e92972459185e1b78b0884fb09d465f8783175e09f465c94fd100e20644068b67064a0294629879d04ba1a944cd86f31d521ddc0da81e524a63ea213ecb6704ea32fc5d782cf014a314ca0788130d4a2cec8ac825d2472418c1a794d117dd09d65d78275100e205413e4275814a314c1a98275247220a413ec8430c2d09d613e827516cd09f60528c5306a60e544248709014a314c1a98749072a1e6c4218815105245cc91c8a1b025e05c430c875304fa2d9a30cc25d042e10bca7e8cb91ae228044c48ca68c2f0294629835321fe2c22254c7070dbd129e2f188ed0c31121617388b1103618f44418990814b2d9c5d78709014a325c34b842f094e2fbc2428cb90e1a12a4a0344d58bd64d2c5368a268953207486c875321761d146598c35197d121648f8b67175e1c240528c970d2e10bc2538bef29fa38849ce8819103a22bc36e40a5890a17941a68b67094e2fbc540878b201a560c5d78ca719721a540528cbf0e8a51bc58440a5869a17943c5933717a60294754899b055e0e8c47c44858b9e17542428cb2894f2ebc3c584a700de308c8b9881b114e220c48f8ca716120d344fd85d528ea4f1c7fe8cb30a360f7c967870d1972406471044a7aafe247c65344859b22329a20cc133210a10621b4c71d06d10836943820c86d31c645f842bb8b823e0212fc0490226025403884e7052e1f0c8d391350f4a05e405585a70936126210cc7b7094e12a4270809901d244343e181f10432097c15d906e86c30f1c252877129ae02aa096c6f90df604b214fc4ff21ad09fe04b8fea845f03ac44e406f9f3e01bc3428687107608943c5826f04e20b5c4ea88b306d20d24757839105d6060413f84d51e0e13cc27a84eb045e1e1414f848506c23f247e3860b1ed912167b38fbb0c163ee21b0c3250546121445c883906c237c40e18f6a890b0a8c34f869d0eca19247e18bd10ca63e6214fd275032e)) (q (ReplayFast.packedGroup 6 0x1a6a081cfd9121201b40768093039a181c7f087ff1fc62774298909a814f3f8c4ee86308063039401a8f6f0d36039401a8f6f0772008c78e8d2700aa3f5c91a8de102b63b7c926918e804700d47b781d500aa3f5c02580a702ae40940118edf0062159c7ef81691bc2118c04540319d0e00d47b781d5014e03940ab8031019603b47ec8071006a3dbc0ea95991e9e055c087803705863f543cc8fcb054a0b7c13940a781ca00d47b7924d12123a1c02a8fd702063b7c024898f006a3dbc0ea8d5305b2041c1e58567014e3f7c02c81691bc1041e7ec84412b423f6c3a6891b00b20cca081c0551fae018c4c780e51d0e00d47b789090022040c01d83cd07963f6c7ec80d32a4a1284220874102960fdc630410380c6493405340fd8ff20f2c7ed95a11fb103ee05080631a4e035a072c04b00aa3f5c213951a81a7046c85440d181da347405540558096015421a844f011e378202ace87095e0f7c27f80351ede015407280d3249a034486e40e5806a3dbc06584af01da347491b40d19faa027404f80a123ce3d3c7e584cd0652271a02ac0550719015e2b38fd880ab3a1c068805700aa3e4476f863b00f612bc02680e501f63f648d8846907de14dc7ef40fb8f6a48da072c4af009a0f141f5869f1099032e26e84db1fc61ffc7f04035809600d46f080cb1e3a05648c58ede81a3012c84c40cd895e1eea065c0351bc2033406585e91fb9033601a8de100963f7c0b388bd1dbd032e2b1842e80fb4844743407b8096023a01ac1e900f605ac5d18fdf0ace00d403d81e902d63f7c11681651dbe2e8c072807d03c203447f081c5023603bc854807b09063f5c5f98fd90236349c2ae856901963a1c02d80d680fb039403d81e902d63f7c116803502ca3b7c5d1811b0096349c03e87310aba55140668e870136016c48594a10b3a269453040cd9e9e2fcc7ec8fe1038a03bc020811b012a01ac02590a901fa3f5c80d836110b245240668fda81cb01ec0f4816b1fbe08b45f98fe1038a059476f8ba301de06647438fd9023601040728fdb215203f47eb8a35094a3aca072c09303b6046c035804b215203f47eb901b10b24524066c7a5229648dc14789211fb900d603d81e902d63f7c1168fe1038a059476f8ba3023603bc035804b1a4e1bf437b80cd1d0e024c07d830305ae0b648548fd701fa159c7ec8bf3020603947a7809d031e076ca9b8035124209cc49e8fdd04f60462072cfe1038a03bc0724103851e452c8a4901a81cb05c407240fd823642a403d8567090503ee0668e8700f607a40b58fdf045a3f840e281651dbe2e8c08d80ef22fe56642b38fd917e609d4072c61701973d3c7ea804101263f8403583612036032c7ed40cd80f607a40b58fdf045a3f840e281651dbe2e8c08d80ef00d603340f081db1e9e159c5f98fd9012a3f5402d809b1a4e06bc0d680fb042200f41e180e5083e45248a5829505463f3c3eb8fe281f73f647e587991c2200648a4841f01cb275c6a18482819b016c04d86fb045a2e8c08d807d06060b6405385671faa066409f83c31fb22fcc7a7854d0a8a0254241841f01974524708914b1f960a8c297404b80961862063c60b1fb9012e0838fdd018e3f5c06580cd1bc256343d388570fa63b1c7ec855f0ae63f7c78e804b22423f547a795931dbe183c0c88f6e819b041c7ee8103019a3dbc7ec855f04d1032e06581031ede03347ec855f0ae63f7c0b08f1c819b031c7eb80fb1d0e01340838fdd095e3b1c42c87a501c9032e0638fd7020e3f746f081251fb2032c2b18fdf1ab603f474340cb818e3f5c0838fdd1bc204947ec80cf019603345d1852b1d0e12bc28441258abe15cc0b1404b84be012c20080cf019603342958e871d021e9c3e981251e3a44847a7833b182207d42fb936c824b012c181812510a1031e06780cd018e08bc7b781030db908be2a78de1045e194691a8fde8a9f041c2a78fdc81fb041c7ee80fb01fa37847b7854f84d2104e2af86b11fb1012e30c80c7019e03340258f6f0a9e3f3c20986508097012c1178fde8ac3183c7b745598ae63c72209c1071fba040c7b7804b04d3183c7ef40e581f63a1c07280aa84bf3dbc117c107031b183c7ee404b8c32195c7ec86b71d0e1aec0258fd7020e04143648071020e3f7426c84af045e3f540c68f3e845f040c7b781051f9e024c20081071fba039414a81c30f7906360838fdd095e136403884010b4e06347a785c11dda3f6a0c6c04d020e3f7425781031ede04147e78ff1052a08bc7ea404b8d76040c7b781051f9e1adc7438093020e3f7432b8fd909b201c430c80e5019e0164237804b093612847ed83cd26620aec20885a71e9e15340df8edf1462097c89a8fe30f861a144c1404b8d7604147e786b71d0e041c7ee86571fb2136420080e5031a3e4468e804a831b1aec30c8401019e032c0638d2708de01642b085630ab2551c13483111ca21bfc31f801b1ffe104c67585e1041e52fc300818d015d14260838fdd01ca142443b91491d8d1aee06380cf0c32033432b8fd90d763dbc36ec54f07191aee6f081070d623f7235bc1071fba186432b8fd901f6378407e8f6f0d63158c2da8f1c8d3f215c76346578abe18660838fdd1fc2182c7b7810302120e3230bd0a91fad18162d392908a63452469b452f8d0a3f8a13ec27d1fc514962b38fde8803) (q (ReplayFast.packedGroup 6 0x6440cc8f6f1d0e01340748d7c80633c747ed8de1000e3f5c0238103086a003c3e58e87034606647b78f4f24664132003c02d020610d4003800f00c611ac236845f1bc23f640208f1d00623f6c08cc107146a3a1c42e90af03320522018cde11fb23f7c01883cd09d6105c0948f3502c1010600381aa805b001c0208fd700c605b44848f1d005a3f7c08c81031fba183c58d8f6e8233040c7ee80411fae00b47ef860f1ede046421a800f09ba136426b850101963f8c7ec8fdb1f9e118c6f08313029d06ae031816d823604fa08cc1191fc207640208fd71fba040c007804b08c613e46f0890901e6038c147816c82cf215c3e9841f0032457a0aec6091edd01060208fe1023300b407dcfdf0187181c7ee404180823dbc8cf80c281a734c489040c38096040c01683df00823dbc0618f1d1fba003c6f080fb2b19030e45e847480833f7401682688013106c6f0800f22921eac74080831d0e0024a8d833311be277415580c2805b3f740258041005a3dbc30584131fc101067ee8103086a04647eb846f08c23f746f080f31fb2003c0d181911d0e3d3c0208e810f4e1ea43f287a50156496c24d8fdb2152034c0878f1d038e2dec0bc93351fc1046608c919f1bc1046600781a30231040e95f8102823340a474341038206001c2d241039fbe001c3a0830081f706443d392311e9d039622481068063003c26284b91d0e04647ed400780623f740b38de1000e3f7c07280fb1e3a040c007860f1ede06447a79121215e1eb40ae416781ca012ca4341038096112c22c8fd71bc2018c04540fb800e3f7c0188fdd01f63f642b980fd8c0e3f8207dc0e5000e3f7c0188fdd0a66003c21f852102ce046c30786071ede3f843d981a3208615d46f08e871232040c0208119027a3f5c07e8fdb0daa03ea0b3c0071fbe00c47ee80e51e3a059c6f087b30ac1059e007926d0b6a42bc7b7912102cd05b6a57816783223d3a0a5d1211e39040e763804d095e0e0a072c0070e8200c480e8db70806018c4848fdf1fba003c09d814b020611eca3880e502ce3f6c2508e87034615820b3c9090096424421687ef019209b450c4103820636da072caeb15de19ac57640078b3a001a016d18b1bc1001e0188fdd000e167c072400780623f742a68fd7000e14cc007804b290e3784023958d0f4e1ea43e9884f005a0fa41f78fd9003218dc00d855f15ce159c7f085ef22be3c72003c04b086e113c7ec80071bc103962a68fd70b0a04bc00784ab095e12b47438fb31bc2113c551860d15c900d6ac6849d078e3aec3d44031801e012c018803501ca059c91085192a823f84aab816d1cb2120c72b89e482db3f847ef8609177a3dba0b4ca351fb1059e01a80e51fb610d47eb83c70a66003c96c81af1d0e013425283e9109a215442b87af146a3a040b1cfd908ce3782072c031009613ac28c80e50b3a3f7a072c03109d600d42c2895d093200ec0138610806b00c4025854d0a8e38cc01a843501ca420c27581610bf2252c0ed908e82c324247ec804b01c611cc1478fe313ba139cad940e5806a11b46f08031009638cc7ec854d1fbe018c7ed800f0232454474340358062012c03194971816146449084f1066900c601880351fb2416c25c80e4806b00c482d80311fbe003c26284b91d0e3f6c8878034829344847a7403582323782018c031093614cc2a6814900690576740814f83463a1a0a4c1a5201900d67eb8e591bc200d47b74125a95e3c7208cc447020f0f2426f90e71d010396a35908c806b11540778047001e020c3d387a90fa6213c01683e91fb200642b381491e3900c680e85e114561d64693909f2a35003e693804b006a3dbc0188de1001e058c0ea8fdf02d23b7c0fb8a7f034e3fb2011c6c11f9d003e01a8f6f00463f740188de11a4e03940078e3b0bca159c78e825b02b63f3c0b68ede801f3f8c484800f1d0e00c46f080e700d6024c0118fdd006a3dbc4ee951b249a3f543188fe102160b1429340e5806237840118fdd0d82053a053c6c12a3501e613b82811f9617ec7c8403180463f742f480351ede00c48cf8ede80633f7c0118fdd221e3f5c01a8f6f009604bc0ae8f1d03aa3e1453f904900621d5c2f280791fb60284275849f125d01e67ef800f1d0e12942cb9095158100c60118fdd221e04bc01a8f6f1fbe057478e90490096075453f8f851fae003c74394250372048cacc837123921cfc03c83010b4e14a421a8467132a3f646d789ed1fb5003e0118fdd006a3dbc0d18edf0062126c05984bd098a3f6c7eb83c7001e37847d990a3086a119c7ef8fd909be27f482f884c801f008c7ee8031097a3f6c24d80351ede064c7a781a31dbe044c0d58d2702b605a478e8fdf1b32029c2b183a107623f847ea8fcf09c216ac14a80f1001d00c6898803100ab2bd41994031a262546a011c023006a3dbc02581a303563b7c0188de102b63c740ea805503ed029e0e585631fc1015669383b12a3500c690880239a4e01547eb80231e3a00c406f81071bc2058c0ad8edf0a9a029c1e58461082a42d42198625024242a2053ce87006a3dbc01881d91fc2041c0118f1d1bc2056c76f81d71faa039403680ed0126349c05381a5034e1f5a083c0551fae040e02584268063008c78e80e500aa3f5c74380351ede00c47ef816302ba378476f87b3086a118c0818fd5074e) (ReplayFast.packedGroup 6 0x3f5c24d853300b248920e4c4af086e0342095cfdd000e3b7c024800f1bc240a47eb812b014e12840048fda82573f740078de120523f5c07689d70062157c7ed8fe124b604a63da913f01f3001c76f800f0ace04a2069c04b098249fa004c3cd0142003c025809301a610d4230846f08d63f646f08c091fba03cc74084d900121e9c43b8857083e109400c89dd039213dc78e85631fc2182c7b780f91a59034e0038edf001e034c018855f0ace3f8478e81cf261e42bc3d68e81246a3782069c0d31fba13ac25c811522e23dba069c0d302063782069c0ed01a63f6426c80071dbe01241e6800f24da020c3e791350f4e1ea43d788570f4a21e420f801903923c742b18fe10c163dbc0958f4f039602b492880ab02ee14cc2d3849b064a516c2078fa7163d04ae1e68fd901a603b400780071dbe012404187af10f213643d38857083e00640e48f1d03b6158c7f080710126028402581f509ee038c07cc0f9051e04ac7ea41f59fb2136400780071dbe012407680830f4e215c4ee84248393003c93690af09b244844348f4f1fc2476415d4103809629ea069c4ff1fb210fc32889d6806310d402580310392040a018c43500963f840188a7b01a500c621a83cd09e6012c0fa90910b7600c428c8fdc806313fc26d80311e3a141c305850503ae3dbc0c98e86806310d400385670062123402c841083eb10d4279804b093612e42608fdd1d0e03b426d81d71e3a29ec01841d78126001c76f800f009604440e79123261e0a3c3ea897b0f4a38947b740d39bc2072421a80071dbe010c0078f4f03ae126c25c84c11fba00c474380ed1e3a034c05541d7a2ce18b4848894b150d072621a804b0abe3f7c22c8fdd09725502026c0071dbe044c3d387a90fca1e9402681788357001c76f8f4f1bc2039c021806b02260254007804b1fae40a41d58fdd1fbe37bc7ec8483078a239c74087a70f52215c3f2878d0f4a049c0fc804d1fc605dc34086bd064a098c3b382731f95013602581cb03923f847ea84f50b0e14ec02641a799ba063a0d2cf1d033707040038edf022201b40248099001e012c6928d2926521f5489f90af0f4a1ff43fa8e25027204dc24d84a50a663f5c02c846d082255041e18fe1043200720c5d3291e390456275804b022a06946f04115834e3f640d587a70f5a215c3fb800f0096075c7eb8dbb1fc61b040c5819b1f9e24848f5811483af13ac025846b0a3106ae07780071dbe010c7ec800f0892020a0d3c0071dbe003c7a78113037e069c6f0804301de06ac3fa87f30f5644b40418179029e120a0d5cfd9034e378407780071dbe010c7a784eb001e012c28c843508d6020c7eb87a70f56215c3e980412242406c78e81e317e5069e275804b034b11c428c4163800e3b7c089800f1fbe058c90f8de102da3f5a022c0071dbe126c25e8e251d0d0106025892109d6001c76f87e91eba01047e7857705522d72020c0071dbe044c0df87e902f2169c025892103363f8c00791eb1faa0abc0208fdf008a3f641e984650d1618b47664045837e025403884e7008901068418fd7000e3b7c089800f0296487c30487c91fc2215c2b980411fb1066e00782ab056e3f3c8f58fd482db0f3402c846d1fd1058e0038edf0c1e3f740a580ef0c120eac7f08fd70ae6420c7ec85a7088e21d20a5c1bf000e3b7c0898f1d0296378407787e707561fa47eb8179029f169c841414b800e3c7476f8113001e443c7eb921f24621f220a4ca7d2916487a094cd871e3904662d59250811f11a40474047808e413208ac1dd1fa9040e53d8de08177443c6f040799a123782026cfcb0f723f3a018cfdd1bc2116429289d6805b443c7eb4007801e012c6938103086a00b40038fd7006201e424d84bd1d0e01340538de108ce22f47ec8f1d078a02ec05587b50f62452489f8b7b240a44847f08fe31e9e066c6d7876f097502ee081802d001e10d403c849b006212f474380071fae01340538de108ce3f6472c8fdf009622f478e80bb01d24ad47b7885d032242bc0a440a79d02039c7fd4079805a00c40538e87000e040c69380791ede06440d381a5022a467c7a78435001e378423c8e8121221e9c7a185730fa6052a08ad09f1cb2546a03cc02d0062029c74380071fae040c21a800f02323f641e281151fbe39646f08e8111ce1e9c42b92051fc61b0403c8fce822b001c7eb8103005a00c4275804b014e04647ec83c500e23a1c074804d012610d4007858508f222f478e81c12a4e16042bf87291b5e3d3c08a9121241248a43ea87dd0f4a2184054920504c609f208cce87086a003c232846721223f7c6f085a71d0218243d38fe10fca43f47a781bf27161562053c02d000e3f5c0818d27035e068c0d681991ede1d8484f8f4f037e1af47e780951fc603d414b825b0ade058a020c4e7256900c60038fd7009600c445e8de1008e3f6c0818435001e01047438e8101ce12947fd4041806201047ef8fdb005a040c2328fd909be012c45e8de1000e3f5c00781a31ede03bc40280a713b901060258031117a001c2c2810308f2010474381a31ede18242b98fe08083012c01888bd000e37847eb8fdb001e1f2a018cf1d1fb601040188fde808300b40818435001e39642328de102323f62018cf1d1fb6001c7eb802d020610d4007803108ce3f6451a885910ba1e9485791211e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1160268f6f002a3a1c03c84eb0062012c23280f90faa1e940228518802b015425e8fdd009a3dbc21780151fb2157c0184015809a3dbc00a8f4f037e0254055805900aa12f47ee849b00123f5c050804b015a0a3c07181e51faa0a8c297829a815b10dc26c807129c90056055805900aa12f47ee80091fae10dc26c804d1ede03dc01880a1001e012c0ef80e3051e158c78e81c1002902ae02a84bd1fba0134247405980aa12f47ee804d1ede13d4217405580aa3f740268f6f00123f5c01880071dbe01642af85631fb23c7426c8437203601fe858932880b301347b78055085e3f7202ac04d1ede00c40258def022901360048fd70062003c693804d1d0e016427584bd1c7645c47ec847100e2378403f828f01563f8c98c89dd1b76139c1988805016e0152055c6bd035101566f0914900aa452a03fc03100b213ac0268e87097a45c421a8e3b1fb200247eb80a1000e3b7c007804b07b220bc6968fe117e63d3c78e81130081016602c8fdc80fb03747ee8de101e601ac025807d1faa07349aa80cb0aee38447e5407d856e14ec364405980123f5c007807d0f4e563402c8de080fb00247eb803110ae1f4c76380cd1fb1016603e804d806201342f48078809b378407380071dbe00247eb80510142003c03c84eb009a120c053849b0356074c0b0404d80f2001c76f80091fae01440188e3b0abe126c7f081290155010643487dd10c2406a004c03101a600247434031800e00c4743804d00a602b40208fd70982118c0684041815a0f4c279804d00823d3c02c8fe10396001c76f811300623a1c7ef800f243e1f243e987e51cc605e478e85a7093212f47ee860f00fd02b602c8fe11fbe3f640038edf00823d3c08980311d0e003c0a480d31fad013602c8fe100623a1c23f8d271bc2030c02680f101de3f747e790391edd01fe0bd8f6e80b3001c76f8fdf00623a1c02c84c11fae14dc02884bd1fba112c24d80411e9e044c007921f0fa221541f78637044a001c0188e8700b213047eb8edf00823d3c089849b097a3f740078fdf243e014422585370fa221541f7863b1f21016627a80071dbe01047a7811300623a1c7ef800f009601647eb80b52262009c6f0921f075612643e480b70b4e3caa02cc03101a63a1a020c0411fba3f7c0188e8703261582026cde101e6030a020c04b00623a1c0208fe1097a11fc0c98f6f2262378407780c2808312f415d8027016900c67ef80071dbe003c02580a300623dbc09380791fc213ac0208f4f0b82077c84189211fae14dc0268f1d0222021c24d8daf0e523cca026c5c1034e063c137807f1b5d01060188f6f024e3f8403c8fdf0296078c02087cd02c501063fa804080633f7c05080071dbe003c02c8de101ce00c47ec84471d0202b47a783ab009a01e40a78fd6815b01646f0800f1fbe00c47ec84471d021eb444387a9109e1e9c42b847f01fa3f840038edf0b8201e48418fd70a6e0f140a88422806311fc02c80fd1fc2012c6f08fdf00623d3c03c81d9014236bc40186af021500c61e980e7000e3b7c1d581f500623f5a02cc05900f201ee233807a8117012c68440599fb202b47ef80071dbe003c025808b00b23f5c82489da815b3f647ef80071dbe003c21a807909fe05b47eb853701823c740958fe114fa216442e87fd110e02b42cd8f4f00225662095c10b0e86412457b8bc91cba2bca060cfd9078a001c76f853703d2003c6928d29025604dc95a842301824c3c3ea87dd109e22240a8c3ed0cd6166a09bc5370092216442783e90bae12c430a412b9cc642c453e41278c123f7a07ecde101ce030a02ac0f100aa3f3a061cfdf1fb6030c2f38fdf000e3b7c6f08043001e012c27580fd0a3210d404187a70f5a215c3e98863110e398c78e81271c663f645f98161084a06f40f089dd10b63f54342829a824f13ac0258519086a3f7c0038edf1fae14dc53e8fd921221b440ae80a1001e012c696828f0d523f8c274869d0c920e6c2cd40fd800e3b7c021800f093612f425c8e871fae114c05340ed90e6020a00cc079017601e40038edf0092003c0538e8111ce126c34b87a70f5220cc42b87d30fca1ff40768fcf00323d3c05685330412432436080071dbe044c02589f70f2a0a941928689124206f40bb40199f9e019448480071dbe003c07e86c11fc627dc6ec8fd9024e0f0c00c8fc11b5103f67e78065042e001c76f800f04ba089c3ca820523ca0a9431f83251faa13247f0812b026e0a1c40590d9273620dc8be8f1d01fa3f8a095c0071dbe043c088874d1e3a1a2407ec1db002d03b6032827723523f2a068c3cd1ee24242066c55f01f23f8203ccfdd01da001c76f8049001e04ac7ef80791fae112c29b9237019a1ed400c922680f304ac7ef8fdd000e3b7c02480791fb6128426b845701a101e60958fdf1fba03f40958fdf1fba15840a880310796012c03c81f58142001c76f8049001e3a04053849b21220aec2d3804d1e9d05460958fdf1fba03b40038edf0092028c0078fd9087e1364068849b09423f6c05083cd0c1e3dbc0fa85b7057616f49988f4f0aa2169c0fb8de1009a05420fbc3cd092a004c34841f59fba072607e8fde82573f740038edf009204ac0fa8fd9039248d47eb41c989b207220fac0ed000e3b7c024800f08d2157c2b38fe11e3a03e408887d50f4a1ff491b80ab0272) (ReplayFast.packedGroup 6 0x7c51a84350792137c00c80071dbe04440388099001e012c89095931e9e3f548fc8f91009e121c433879303f207f48f28fca803f00247ed83c909be3ada00ccf1d1fb200247ed80071dbe003c6f0804306da008c51a4015800e3b7c78e80091fb63f6426f800f002a3f7400c8fd7094a3a1c00f8de10906014480d802390ba218485787af215a4c3a00fc0071dbe04440048fdb09be002c7b7800f00a6064c8518f4f1fbe071c21c921f02ce1f2200cc0151fba126c7ec800b1ede012c00c8e87003e3784046846d2a82160200fc0091fb6003c0724019808e005624d80091fb6012c250849d1d0e49fc7eb400b8016031c00581c500123f6c0038edf001e00547eb80510032008c00f843508e211946f08fd901de020c3d58b9c803f008c00a8fd7001600247ed80071dbe007c74384a51c4a1ed43d2913f005a03e47ec401f8046005400f8fd90062385c241401f804600640048fdb001613840e280990ace03e478e90af00da007c3e140318032002c0e280091fb600c44958b9c805b00640048fdb001613840e2809900e200c48d3401f81de25fa00cc0b9000e3b7c00a8fd700a200247ed800f00323c7400f8de10046159c7ec848301d9008e093800a803f006478e800b0bce00240038edf0046044c7a781db003e54dc0c7402380323c740118fcf005a3f2c14e86c11fc500b600c8f1d00463f3c14780151fae002c0048fdb000e3b7c007809f0d823f8c1518fd503c223847ec81491fbe385c74384a51c4a384c6dd402380960a5414882971faa3f2c7f1809f011100660048fdb002a3f5c0038edf00164ca400c8de103363a1c7d980071dbe04440048fdb09c2003c21a846700823f6200cd0af0f5a02e400a8fd7001e46e200ac00b038a001c76f800f002a10d400c8f1d02224ca43ea913f0ffa1fd401180b90c1207c47ef910f1bc2010c09c82bd0a663f3c2d286c312ad008e00580191e3a001c76f8111002a10d40048fdb09c2071404c800f224637b40778fcf1b2a378200cc015221e00646f0401f813a012c14780e309e23f8c151829d036a3f5200cc45d0892015c7ef4015802a3d3c04e801903b602ec0048fdb0016001c76f800f009601ac02180ef01061e9c42b803f051e038c27681688033001c76f800f1e3a443c6f0804301de020c7b187a6802b002c0048fdb000e3b7c2d588750175002e0048fdb000e3b7c7f080151fbe002c26f84d71fb23f7400c801f1bc2010c82687a70fa615cc0c5401f9fc200540048fdb0016137c7ec84d71fba119c8878fd70ae6001c76f8fdf0a6e00247ed800f1e3a04447d9807f1d0d00667ef845d1bc2443c2288fd6801700547ef800b08ba378400c8079008a3a1a00cc0151fbe002c22e8de1005a00547ef800b08ba37847f080091fb610e47ec80451d0e15cc0d2400b80163f8c00c8fd5038600547ef8fe100123f6c04c80071dbe012c0248de1008603bc82680870f5a0a6c3fb801f0046077c743860f1e9e3f741d58d431fad01260058fe300323f5400a8fdf1fc200247ed80071dbe012c024809b00aa0a6c00f830903be3e447a78113009a443c7eb863b078e226c1f688550fa1026e7f080711fb201b42ac404981ee03d4024405580163f8c00c8fd5002a3f7c0e180091fb6026445487f1001e47ac30780499f9e1b047ee40238386003c03c91eb0045002e00c8fd5038600547ef80091fb602640038edf0546002c7eb80551d0e01240748079013602ec043c06b010d026e0038edf00aa3a1c07480191faa0a8c0e180151fbe3f840048fdb0132026c6f0806b088e452c7ec87e70ab1026e21a800b02063f5a043d11d209901560058fd7002a3f7c30780479a863f72005c0191faa0a8c0e180151fbe00247ed8099000e3b7c00783df0a6e011c6f08055001601c47ec807f1d0e0114043849d1fba41242338a08810f00247ed83c7000e3b7c028800f07d2214c3e7813880ff1294043405580123f6c04c80151fbe00647ea81c30546011c6f080071dbe01540228e8701d21294ad591a680ab00247ed8099002a3f7c00c8fd503860a8c0238de1000e3b7c29b83df1fc2015407b80e901ea3f747438fcf00fe213442b8dbb1fb2119c06284c71f22191c2ab88f280ff00247ed83c7000e3b7c29b805107da0fa431d849b15ea3e4202ac0091fb602640e182a3008e37841e380071dbe14dc028914b23620fa424d84a522623a1a023c06b08a603bc88e8046803300547ef8fe100123f6c0038edf0096079402684ef0a963f2c00c8fd700a214dc1e380551bc201ac22980ef008e1e9c3d487ab1096213c1f484a51d0e026c27e8fe304fe4c040df81c10b4e3d3c78e818f02460c144284055800e3b7c00a8fdf00323f5c29b8fe100123f6c007804b00aa3f8c07584fd1d0e0274252808700b3044c7a740559fc20794025804d09de152c00486990d19006602680bb002a3f7c22e80ef000e3b7c0218fe103ca012c02684ef0a9600547ef904d0f521e946a18e870152006413d404d802a06347ef4045886a3eca00ac0151fc2157c7ec804508763f5a022cfe1002a157c7ec92350892378200ac0151fc100c607480ef12fe3a1a00ac55f1fb200247ed80071dbe158c51a807f1e3900260188009008a07fa004c0151d0e01347b780071dbe01e40048fd700a200c40078115093617a46f08483014d)) (q (ReplayFast.packedGroup 6 0xd65478ad30046022c01589f515ce1c0410b84890f0e189c38682bf1d5a088c8d48035167202349e789cf0c562b8c5628ab50d321c6439293db2822436c1a795451c15022e0638a8f0d2a031456980230e0a019c7578ab5273a20740458752818f19e457240c58cf22b941c880350cde2b8a061c0290bae0bfc56d4085855e0212060d29d087902ee34a8c2a817314841ee40b78c5a18ca056c5d9092502ae1a582308153518453340a78b2a5132050c7491189027e2cb8a9c811f456403c408d951e2edc5694087a1a6201a015cb3f010e30b45c5808d1d5e2f34a03808f005634d403390d9118602340438c2d066e0082046c02b0c5231e4389809f103a235c51990ea810f021c5e6808d002231e2046c08d18064f74047802b1a6a019c01088c321b2027e5708b8b167e00ac633813304360ba2047c02b18ce023460185d90ba2023c62e4087811a300c043862928fa2cfa015c08d180618a40158c2d013e2f34043800d03762b8204fc08d1806004463c809b8f0e05fa015cb3f1716023460193f10042317401580670bae1d4c40e89a1011a01bc601408f877a31ba046cb8b011e026c5e6808d1d5e30b2046c08d0c51026e04d8813100e086c59f409b85d6207c3148bcd063a221463b408f98f20c9400880ae811b0d4c1ce408b8f16173438590d0810f179c7b98a8c809b013438040859d52441c47c40358d4618b43c38db3006a1b1a041c70111da0dfc59d407f8fda2cea03ec8ed04cd01ee6198e7280f32cec12e8b310cfd01d638686270fd62dcc1bd403f85c20e9201ad5b7272500c603091d724ad00b610f8b048047008c018802d14ae008a016c35d00472abc03a8023007e2aa455280351cba0f7cad693e508fe2364553402380ea008c03e87870e02397445f85b880472abc016802280eb2abc016807480472ab4133802280eb01d455494bb04cd00fe03c8aad0e461e1c385802d007e2aac6d986a30c5a0d8c28a86c70ece27141da9392807f00b403d4035805a2a8c2c285931e222ab2016d48f155a01e4554802d068e08a2016d48f155a01e4554802d068e2a92016d48f155a01e455485d50e1a24147fc88cf119a21f440f803f154200b43138e5d006a2aac03683df07ea2a9c29c87350dce544c54f403fa91e2ab403c8aa91ff21c3448286271cba08f401a806d07ea2aac5538735007d01f6554807580ea19ec551407580f201d203dc66d154501e6335802d155501d6a478aac807f2a7c3248aad17922aa43809021007d01b6ac7864280b309346af40578e32504202ac6971185014677d8f06809b1bd44fb404b9c56253a024cb2d16d60d4c59b40478f822d9410d8bac808b1e1468c400f9362003a021c075061500fe18f8040806b147447a4031806200d401f8aac806b00d43c186cd0f7e14544828409063101061198006806b00c401f8035155900fe33c8aa90d4a2d643bf82352106397201ad4c9120a11da018c905070100b65fa802d040a00c4a4e89cc80630894016d2dd004719e4554401f9df6449c2bb4019939a4b746d880652449005e3848264802b233c40a9552801f2a5c10d8aa88017243c0db914d010a25ea004c71506d1001e00480071fc100260118fd7002a005c22f801f01f5001e0058f6f000e008c7eb8015002e117c7ee80091fb61284743800f0032378407981931e9e242426b804b03b213e40718573051e0492003c00f0032378400b8435000e3b7c021801500463f5c22f8fdd01e6020c3d78879001243047ed4023803e3f7c00b8435000e3b7c00c8de10086002c7b780091fb6003c6938537006a3f7401187a91d023a1c81c951a8047001c76f801f1fbe14dc00780191bc200247ed83c7002e010c21a800b1ede213c3fe83e9094a3a1c0c98059243d007e00b84350032378400a80091fb6003c23284611fba3f5c079958d0f5e21e46cf40178032378400b8fd708aa008c7f080171fae001c76f80191bc200540058f6f001e349c01680f9215e1eb4ac692c71d023f74078801f1d0d00b600b8fd7000e3b7c0078fdf209214dc56e4023802e3f5c00c8de1002a001c76f800f0abe15ac7ef85530a6e114c56e40178032378400a800b1ede00247ed80071dbe008c7ee84ed211a005c78e8d431d0e039c016845d1fbe157c71d8fe1093613840e780f903ae1f547a7912d023100b60038edf0222242400c8de10012003c0258e810f4e1f4c8af9593039e3f547f084fd19b5005e00a908d121200640058f6f03aa33f400b951a804700540118f1d0ae6159c0e44023801e00646f0845b000e3b7c02180f301061e9c3e987ab09fe242400a83cb00163dbc025930f2242073c7a78fe109f255e403e897a8033005404580231fbe00647ee80091fb6001c76f8fd700a20f1c225849d0a6e0fa4426884b1021008e00a804b011d006603d801580163dbc0048fdb000e3b7c0078fd909be005400c8023221e3f5c2f48fdf209214dc95a88590e821ff457b921f0022043c8b140239fb2378422480071dbe00640048fdb1fb2002c7b7800f1a4e041c51a8e8710c21ebc96380f1003f40e47e7401987e2002c7b780791d0e3f7400a801f01e6006200fc0091fb63f6451a88610f5e002c7b780791d0e00540038edf001e4b1c00cc17b1bc1005600a80091fb63f641e484df0032360c3ea401980123f6c7ec8f1d002a) (q (ReplayFast.packedGroup 6 0xf453c805b00a602cc02f805d21221dcc323942f0eae03fc17d802081ff02547a489b51282262c4a640c980b602c40c282da80c3178ca5f805b816202fc138805b119609bc1a58061113206748b24061812a02640cc918524223d646d582551e99016e05880bf04e20b5c392870b0122025404991010d0e048401e805b00c2399419e81910ada04547378ea50c123a8a030c0b1017e09c4048870b05ae1c948808687024200f403180610c8e4f6c2408fb50126032417e80fe819302c416b8725023a0d2ca3d80218e16440484887731f0216042d081750042040205fc0b105ae1c9408e834b0e16024c04b834516da0cfc05f82f9019206640c8904f1cda393c74c86091d2e1ce48ce8c0f21224aac08340c981620d2c08e80c922260894313947b02490326058834b05ae0cfc08e80bf05f20d140c287250e16024410a8123019200f4880868e824702c41a582d7067e047405f82fb270a0d14392870b0126025c0a58e5b1cee048c34d923b1d1e09546b04123a09e024c0018097299639b4607815909ee27dc00740bf85ae0d2c1a28b6d0e4a1c2c04c8093012e400c74891011c9e064c80380bf01661dcc09640bf812e026480180931d2202fc09640ff90ca016407f801e823b530c05840ab8312125c1a58523015624b421682c0807f02c41a5803f290227ca01fc03f133e25240588095013225cc04d89ef1dd6223c86c9406807f2524058834b122625cc10d811d13e600fc09389ee823b1c2416b8373077a3ba450189eb025e1d142eb934d00a902c609180b1012a025c0a8811d065e0d4c4148843072a55d415f814e823b025404b811d12c905464a18093012e030c4b681ed057e086c1429198824725244e08095012e048a0a7c1ed11fd052e0d09164825b33ec80241239e4625ca08ecf23133102fe25e9150817b1e1c365857b230902c67c78151024602f43ba80b11caa50c43c0870b0122025404b85f703521a2c5448f410c6a17943b080b3097a17cc0d68f55025a183c2b18f56816350c438f870b012a024c39e86870d0a43840f292ef0a9616f40588e611cd615ac9ac92f71ccd02f6091871f0e1602f434293a321c214b497740bd8246053ca1887810e3e1d8c38580bf017a024c04b814b0b82077c2df818f07a2485c607937b1cb604742f287610d02000c0ca8e9b1cda1f6c994414b8e3e1c2c049809726ea4e8c98b81dd070a36fc74882f51f41048e3c0870b0246052c0a880950132025c7a982af0d4a084a0a8c71f1d51053e3c0870b0297067c0d0876082471c7c38580990126025c74a889902464dd487085bf0d06421a091c0930132025c74a8899100200dc091414183ca241a080c093012e019c4f4894d141a281c15f8289119100660808019126a040400c8a63012a02644c9803f14a62674545900f112a20c496a838b13bd00fe099858b202100660a7815102963fcc2d085cf0132025400c85b10b661b9c36c86e30a36403c2f387091fe61e24385859f0e462964a0e8b911cbe4dd44e589a7069e16a441082f10282160c35c86b5007e10ca00ccff30f121c2c04c809311222254437883125aa00641988ec30b3e272c506919d145214144b8866d07be397452440199fe600642d08ff30b3e283200ccff30f121c2c04c8093086a167c4e5919d145214144b883e31d5e0064524415182a2055c19b897c82af3fcc2c28099012a4d0c1f085a112ed054604c80951dd62254418888f10fe3fcc2c293430f121c2ca3a92d5121a467448e83e10b42245a0a7cff30b0a1e2438589851252167c2d080291486284c099815113a2053c8ce8a2e829f0264049814e82a320ac96a4101865604020a7c50507c2150444084b482973fcc2cf8980820f0cc40498097020e3a1474486850c963a32083c0930c9a193c75586851d2504060a581890bbe0d3404880950132024c04b878b1e5238f43788d011a0e339427a81070d0a03fc0808dfe82972d1453a89930126025c4ef92d5105a203414589608293167c7f9414383da2a1209cc669068904de13783f282571c3c2d283011a9d04a61e59324824f178c8b241258d163d1c34741198232397472b81432522548a091cebd2b2904667008380822b551482b410fa3420f02085cabb160e2a5c3a28016820f0dac1a0405980b235741298e7480b3096402c4103849a458207ecd77049a35d207dc78f018503e6908919f036d03de10f821b169503ce2ec821f0d260f9c24240ed8b2a162c63440ebab3240940ab8421036103a6863925681cb14ec49d40d382ca003a068cfaf049a3f4a066c52119c5032e1f28418818f04cc25440758f1601d2062c9f50119030e04680c3159619ec3378035159a1e1c39081b317ea51ac6d984652571030e046878700962b3433a8a24811b022c567808d1596030c00880c50d4619cc56640c5809a39cc3c583870025030e0468acb159e189c855867d006902360468ace81172b3c0458acb011b19ac33b8acd047a00d2045cacf0046022c0468ab10e2e1ca46b98ac715be43ac97a88cf042e21f44ba864728fe2b22046c08b0e1a1ca472e928d0286198c59d408b80222b3a01ac08b006a0044572408b806a2b94442867315c500d6045802b0c4e1c34033878701861d9c72e80351d5e008c55a8885048a2b8c1198a8f2b5a001c00b869715b612e425f83b50d99) (ReplayFast.packedGroup 6 0x37b2041c0031c3101f60019122803b000c00e407b80061f1a03cc003229501be1f3821f0d2603cc37286e70c7a4d5c0564055a9262cca028c9f500c101362c793b680830874065401580c2005402089f5195e27d494e8e4500a101060208e4100de08d2020ca150a0631ca00ac015008217d452b40418036098452b40158082005433c805517421e0c02640558cf21e0c02a8c19009b1a9402640558cf2015410b870105da19cc6564055900e204c8ac90d90cf21d243818079191a500c02a8b5a802b25140208261142a2e2459e8c011c8a31c438a807b18ca162400a90ea80f72854041404186ba01ec00d87830e663de41ab86610cf20c6c020407ba89e0d72020cbe3008232b2037c6271cba42ac948406180de32dc030948f18e901be5d3867919621ccc535807d005201bc64f406180c219f465b4061886a023c0458ba700c202447578be7059a3fcc4e683df0b3e327c014807a811f0ff4048408b811600a464f831905d6023a045cc4b0122018458080810116359464880a703da22943f094c702dd01860308cb0812319d465a408f9602022c5f38eaf18962e9c0f68133011a1f7c7c3408d82660b92045c595160101ee580950b276d01860308679196d01bea368b0080c3523c33d8c7480bb1d543ae83bf23a9014e0ea88f6807f096c6a2402d84161a8ca9f402189de240a00cc03f160a00b40108aef0bae006406180230d261e3a00cc02315360084577803f160a175c00c8ad70e12102c0378b0b157e1d149ec8054807f008400c8ad714ae01d2016c2170e022ff2010c023004200b4869802180322b5c0118a9b004202342058349077a01bc9f88a41157e00a400b869500ba2c12010c01915ae008c403881d00421774248946b014a19bcac18b0480432a6c57f80210032030456b40218b9e1d24011801915ae1c243a98695069a05145824019803200fca7f8aef15fe1d1c011870900422fd4a3586a304ba424454d86970ea6203c029879d1609014e4e690831dc9008601f8aef014a014c0308b0b0e32008c3848019007e53fc57f87470ea6203c57790bb21b22a6c03d872f135e086ca0782bf00420b4c1689093050d01ee54d80230e122bbc00c8aff217622b4a7f8747160a2ff433680bb184e2b941ef83e7025e0c3457b4061804600fc00c8aff00c20234a7f874706ae2afc00b8a9a80c3006401f94ff15de008c0308b050d262e62030c019007e53fc57780230e02085c3c780538d2e2a6a01fc0610c4e42ac13380530186008c352803f069e5344541406180a6030c582802300322bfc54d8bfd0d2a017e2e7878e80a7006457f83910bca0d2c02e8b0500a617ec54d8bfd0d2a017c585806105ae006457f874700460e4438485cf0e5e309c3a988e3025e207444985af285d01860118709157e1c6c1aa89ae80bf0d5c8de83211a3101762f2941b0289014e5828bf500a319bc052401980a22c2c00c9451011500660298b0500a22c2c011801900ba04bc8b9808f1025017601185db096e0f7c2018407006a2bbc1cf85050bae11fc54d8ee70d2e21bc959401980a62c140288b0b00322bbc0288b0b00521d240298b0500461c2454d86970ea620c403c405380a62bbc34980511616175c31b802328a22ff407d405380a229cc585405180a2023449b805300b70d2c0c484970c4e01b43f5813880a72a6c5828051011a1d1401183910442014c17182e9059604bc7744053877a2bbc34980230e125062028c02306a600fe1678429153500f63838fd080431c643a288dd144e222c34c807a803f301ca8f8c3080331a945ac4003803200440014019800619cc44283308007000c4b080031326000c0108a63003227fc00f89bb012a02640498097007a277c1ab8a8b201e0afc10d9572807b025404b8f228043000c04a80971326008479189de8043000c4c98709003227fc00f89bb077a0dcc87d8a3b15160d3c34b85d70e8a4f7a00fc0031326000c4b08019000627fc00f89df06a22df200fc003003e175c2e78a3b077a298a00fc34b0006024404a80990126025c00f83bd14c6501c40c8813101a222c1458eeb14ea129c529401f8696000c3848095013228ec34b801f14c61d1c85d88e321b2224c9cd939d1dd6085c53a865d14a5007e1a5801900060bac04a85df0312007c1908d04803f000c51d8697059a1c2402a90ef21b204bc9ce94851622191c53a40038032000c0488502800700fc08e8003003e4b14058870b012a02642e78787233a05fc010803d12ca266451f8a590e121a5c83a401f92aa26b44c2801f059a10a201ec355012a02648079179287d008604a89bf127e269c4d185eb0d2e053200fc9ad06aa29a2002c1330ae1000e064870b01620b5c39280032202047405f86870d0a09c4048803d00b60d2c00f94cb0ee602f4058834b017e000c34380c90e160b5c3929101023a016c1388091007a007ca658c0f000a014200fc02101620d2c02e4003817e02c4010833d00b600fc1a580990126014c0018ea7003e39c402ec19722c9007e04c809307263a7400f81050bf61c046b580d31cfd014e05880210696052a010c0bf01620b5c04a809914f2008444c8f5b05f246ac9088f511e9a092c6d5402180b602c416b8725023a0d2c3858021037206c42f292ad181d0086064870b01620b5c392910100c2047405f82710122)))) (q (q (ReplayFast.packedGroup 6 0x1c34378875d0eaa1c2cae1833f1212004449380210f0a043c6858cff1a2e345468d83932089019e038808900ce332a044c909007e001c3aa86cd0d8e11940448efd056a08341834089807e001c22f824280e3001c3aa86c704b609641298d170402348a022c775056e050201fc03f0e1e1c2c180403f807e337c044801b008a1c34387803f245e001c6668257199100fe0038071007e02262af80528107115400d40718e161c3c03585a51aad01ae224801a80a7014c12d807080a701ac029801b00e2001c22e8d4480d70edc029c0dd00e202bc00380e701da001c3aa86c708d6119428b84351bfa022412d8d3d1a7e34ec1e284e503a2107c42c9149225a01ac077809b1a1a014c0d181931a6633bc6818329238901ae0e8806b000e38440418d3305fa47b2073c6eb0dde15e437586ef0afa001c03880e701db096c6a3408985f64a3c04440e780e2039c03880070eaa02bc36385171212096c6868ee100ce348a073c0070c1200fa06ec071000e096c69c40db8e1604aa038c6eb0dde01c42be8071015e37f4232807b800e1d5436386a30e1a1c2c1ac407199c2001c66680af0eaa1c2c38780db19be159c66a807109ca169421a851708d61b1c6698909203602244308cd1052a074403d80f5198e075423940db800e3334385870f148e330c08d94a124ae330466482811bc9033e0038d2b049e34ea041c00703a2020c03c82951a4502be00382428137001c07880e719cd019e003825304a23332022c0451aaa3352022c43b0892334a01ac011063d00ae06f80cf0a1d007638686f10eba1c2c6a48d512002002a003c02b003a00d4375804502aa001c37686650862242424f4045806a007401580070dd61bc418883a32af900d600e803505fa00ac1d9870d0e16004400c82250f0a342c67a815f02b2332478d8cec806b0074008870d0e160894022401d910a001a005cbbb0cf22b62003c6ed28c2001c376800b003a00d4adb8e14806b0384ada80351bf900760038105117a002c3aa801d0bd2274a00ec00b000e041400e86eb0de21c2c3778a55053215e4ada83a9093e546418d8cf080bf1e14676400b81be0374003875b0eba1c3c85c92110015001e003802a806b238427d8da480571c2c38682251b420c8c00788d1005604240f68d0e80571bb4adb82c8800f1c2c3868225058a007437586f1000e00ac05280190f0a33246898d1924ea0e8c685831502d634842b3864f1a3d00ae00e8011000f1c2c3868225063e333c68c824b000d007600e9281054e1c3438782450482009401b813f00563324667800f05fa49d46629117198d00ae008870d0e161e1400c8da11a3233b40b2815b07660bf4679401d9ac6009485c401b803602bc033802b1719006e057805f00ce007400d80db15a230ba00dc0670036036c60280af01360072015d4010039006e0578067003a01b400d802b25e600d440a81ed108655d4a008c7e815f036c05740c988fe1caa060c695122102be01a80af0036019c63f80c118e231a402f8b8d003a03b40998bcb03da3abc61740c18192030406dc0970039030600e805f018200d418b806718fe2e346348c2f026607b44af94c31809030602f89310039017e442805e817b1c1c2f580bc80bf019c5e7805f185e032463f8b8d059a0d5403384291681017e0338bcf00be019c6348b8d059a00743c4870b16e631c49528034817b147441340af80da0072033c01d00da19bc015405f82920076069802b0cf2007200fc34b06820cfc3d08181026d007600e8c730b9e017c5c78709003e0b5c033834b16860d5c64082670bd600ac34a822111c64ee444986e70db623044fc89ae80bf034c015866f110a029200fcb43180e007c02f811904cd017e5c7801d18e600ac34a822100bd007e06980ae803b2e3c5a185a71446177c069802b0d2a088400f8325077a0d2c0c480f3092e02f4060801d0a4624b41c5877a803b1c2403388c310fe1d4c40e802b143e31ac06d840f079e4e347a586210c3e044c09a817d226a0072079c01f077a175c630401f9686034c01582210d2a006c6408c07100e2054421878f0052364400f40d380fe099a064c07f00350306356822a817f1794401868509a102f616e90a0814f1ca4352929d014d02ee03f8bc681671fac1bd406d8f0e22fc000806d01661e1c05d83a312ad02ee0368337017901b631380b30f0e26dc39290db0b4202ecad48931040e02fc03f859f0e1a01b432084112a8a0c548e0919d2a9d02fe38682fd0fc618ac388895881671e1c05988e480270e1c00989e081671e1c45f87870d9a02ec0598e5d09861524244841081671e1c36692bf0e6e02fc0598e5d097256b2059c0bb040e1c343808e5d091202cc7fa40bfa57e0c649cb80bf257e0cdc18c40bf80fe1e1c3668c0b071e02f600995ac8177009c88983fb07f244a2059ce0107fd02c634c8f08815b073c03e40a78f061b1c3bc823b0eed026634b803c812b026462180950ce6310204cc0951882523c33a8c28812b27c45fa946b0c5a025c621809504e219e461f870d07b601b439640978c5a51ac5fa86a30e161e1c0d983fd18b24d3c6d991ed05ee1194716409597ee51ac3518b7f0052310c33c8c3f139a4b7471582170d9212e41cc878e812717fc42f9562812338dc5f290ed1749023e0bf82388007000c914408b8006) (ReplayFast.packedGroup 6 0x484c6f990830eb206c4072853e806b006c2a68375053e26d2019c0070e52148447d80b9137219a41af402f800e1ca429085e3091a411c06680b70afa04ec1e5812928c21bfcabc8043042255c2002c01b006600145d68b65005e1664583402f84364bd2002c033178e0d5401a82cd26fa00149b88f892536233446b8159103e00ba01ac96716264dc2019c01b178e00845f68b230066164c83088d5114e2fb44d980ab1576050c001403396e22ee41878599157500be7c482cd0e2e0bcc42493711fce0d54475929929ea13a414b81c501ea35a403c4021814e2f1c00d854300422eb45e3801b0a8600840118bc70036150c0108b710036150ca198bc70036150c5c08021814e0014466881f119e20540108713006600bc5ee8565012900ce00288d71092233440f88cf102a2aec3508ad52736510c12494f4805f029c00288cf102a00bc04693611772176420283bd17ad00860538bed160e163465240158bca00360038fec8017001c33340059ff22da2001c003001600d4002801a8017005401a801b00163fcc2cf80290042003403680331936014c5d083e1059a0132019c035005b19ec00d4021801601b401a801b0cf62bea00ac01500420cdc00540219906002c0368c8d006a2e547f98585003600cc57440158292002a006c00b1d5e00d400d8003000b001433a8c46800b025c00540038006002c01680030016025c23e4003801600540028021001a000c029400d800a008400580530bc6003400a800b299a15c2002c00d03da001400a87090d2a00fc2f182210d2a46642c88844807f1d1401493b0800b00145ad800d001600fc2c285a10b3e006c0208b50807f0e4402a8005001a002c5ad948f00360874112859501023da4a528dd6800b003431b8021002a002c5908005298e15c2006c00b00a22a54006802108862ae2006ca95001a2ba434b874504420afc3cd93cf01862ae41a582d70bae00da006ca95001a2edc061400da7ba002a001c029059a0d5401f8af10006208442188ef207643141ca839725f20a4c2f686090116045c088932680070d543a28709102a22dc9cd8923000604c4006839505062a52006c1ef03d60b344228841108e208c83488a7207643149ae92f90c1244ac150807c8007248c098939b009e085c49283550e360b340068ac3072e17bc0fd8845104640ec001851f117618e43118afb25ba2bf201fc355001615c487f8133108620540368933193500165908b51000a2a52010c02116b601b40054035a91e002a010c007001601b410d82bf0f0e00d403083670f3600fc1a582d7233a0084a62803784360afc3848203210100d6005872506ae3aa41b2803e8017002c00ac0a700c1002e01a80670ec6005401b801f188a2f8c0058cad047a01ea005c763002a007c0228763002a00d401b801f00ce31145f183550c06002c4748237004201c464d901d00f74df4a198afa80e30b341aa86030b1a162473d929926e23f9c475813103de13a405640678cf2005201bc011002900d600a80bb006a33e401a95a50e0100d65e3801580ce2e9400a8c8f006e32bc3498b5f044200d45f2878f18360d5c52093b9184e1b9409783cf07be0f8c1f3801b061a327201acba5006e32bc5af822100ce005464786930e0a4e6c40e8035174a00dc6578b5f04424e6c40c886f00ce0054647869307c6141433684b31f1a0292033c01527f900de03f801f8c4e02ca00ec0070bca4bc200ac0070bca4bc45af8ba5003a306c00a8bb71891007600380150ec61d1453293c319f232bc3828b5f0d2a2e941108071003e327401488e311864ee444188ad0dca1b9c31e8ef307be006c00e81f300cd007e0038015278629943b18cf9195e2d7c34a8ba5044201c416b801f06f20ddc1f9889727e61dec01b895080e32e9462487630e8a2f949fc8091059a08fa033c34b05ae0c1419f8a7904de0604071401d8a16122a00ac00700c24fb40338061174a005460d807f195e2d7c4ce82211892201c40a88430cda007405240678052001c0308ba50bca4fb48de8a0f18360d345af82cf1892019c08c8caf0d2a05ca033cba518360b3c5af8be506a210a202fc007233901761f2801a80a701b45f140458cf22e8201fc06d183100d69d480148067087c065402d80da2e82010ca3d0c5e1a545a4401daae21c9c47d80851049002e16683550e2e2b0c17794430c121e8ca024007ab8601ec00580070eaa007423886cc803b001c00e8d4504ae348200eca4700161d6c3ae870f01f20074386870b00bd007600e870b00690076005800701b600742388242803b002c00386eb0e1e1bbc6789169023615fc23382428017002c01f8053000e1d6c3aa86cd0d8e56d428b80448017002c00e80cf19a1002e01f8053000e1d6c3aa86ef0d9a1b1c28b800b282e17e4239400b800e1d5436386cd0de200843ae8341003a014c016908b1c960efc005402d807e001c3aa86cd0a2e00743868659253e2192010c02100a6029c6d74021805a027401f8053000e1d5436686c70a2e0ac4010402d8dda1a3a00ec01d005a00fc057851700ce1bb437587550dde024cab3824700660acc183401d805a00fc057851700a613bc2f380070eb61d743aa86c7056a011448381d9077e017400e400b8e1a1c2c005402d800e1d54363802d0eb6014c05784ef007e145c02282b5000e)) (q (ReplayFast.packedGroup 6 0x3fc044809501260d4c03b40c9a5ba029203bc5cd0ed603cc3a385cd11ba41a43b586d900ed00fe07f80a70bd6178c04980ff010a007c01f92a5003101de2e6807701921db200fc0a70226007c09141258e8e238c44981248247048c002823d005904a695d80b6824f03fc00641258c361b5c26a4123800a19bc052411393861e42084c10101fe0422003c4f7000d00562ec8113002a150207ec0b7043602ca02dc0fd00b5048627590f080231cc4008411d8e8a237444584d526961c6423f946b0149001e00390f08037116c00d411b888a006a040c0810035046633a801a822f113400d41158876006a089c58f0035044622e801a821f169c1c440038b8e000a084c5c90005041e2e58002820b124400141018312000a07fc5df000503f62ed800281ab14a4001403b80da00ea015c0d5005503ee38e90e481f3029c67c40f5814e3292079c719014903c607880050d2a0102078c0a719f2031434b804081df523c15640ed817e01b461c40e792b6039c0b281591b1a09346c740e781fa0964537403b807600942d1922281cb35d41298ed081c74ee404240a1830e000a005c7191f3a02844774005800a002a01fc005007d006600280188093001402440dd800a26aa06dc0050d7d029600280a481b300143c240d7800a40c2067c005169d03360028bfa8197001464440c5800a2e5a05fc005187502ee0028b82817300145bb40b7800a2e7a059c00516ad02be0028b36815b00145b540a9800a258a04fc00518ad02760028c98813700146124093800a32aa048c005181902360028b2c8113001460a4085800a2ec2027c005164901060028b168027148c001401185ae0102002c013014e00140c180850026013c0028679002219cc60e8ba9059e0d6c2148bc7189900460098011000a19e43398be8810b004c00286790ce62d82009c733014e01d40088012809f029c02787331c02007a027c011000a1ccc0428bc7044a0c6c027928727f5013e0428bc70e66004418d8225000a022437e86f7009e4fea044c34b170e0cfa042cbc70f220044893808504de3bec70a85fb023e1ccc18d8332810b004489394fb1df6047c1a5833f0686089437d81890d161a3c05486010d8209ac08483ac800b00444388679047a001203fcd6f0005008651680028027189c399807f004242ac0094079810a000a02dc5c50005004e3808e010026007e02d801e808b1be4044401587c2006a005c0190016313c48f801480674654196400b975600cc0058079197900ce60f800b072226a45be8b628017002c0228c1e80172eac167800b000600649fb92a51946023480e801b0b2a00cc5d5800b00064fdc048400b8016313c5d585df013651442fb8f2d183e05c44bc8092813732f404e809b183d02760058079189d026e5b1800b189e2edc5d5408d969e32542eb8bab0d561e3a03cc0af00f2026c64a8b4f0bae02343a283970be21b3c420409b815e01e41de800327ee02341cb884310822234834876d102e1a6436c93832ade16b203cc34f07221d8c4d4835517d60b5c53c818521f64fdc03c80af14ee1cc404d85e30a4201f4582813d29c2284204dc0151609024e4f1808d83da2c1200ac09f19460054627809b197a023460f80af0125023662781ed0baa55d4421808d1755026e65187290f060dbc5d54015869a005465185d5169e026c65e8bab0266011494a8c1e813702b47f78745169e328c2ea886d015e177c60f88b710860274aba809a813b3fbc2ef809c815b1d145a78c95013e328c43680ad10da328c2ea809f169e1d142ef8901013502be2f38f731fdd02b600180ab8a3a17542514093989e07b497088ab1092313c0f6919916c500ce2f18521169e00cc049809d83da026e627800d869a0032049c613114620543c288068067179c8048fef197a1ca40194091960a0b3c9528ca30bc61d24877812f0e52123404885e7006502462c28709160a24044ce8c4e80f30afc5b14045a8a2000c3a3872917564de43c1837d0ca600cc1ab80450d4a05fc9fb80791f022fac06c8b4f1946237434480a50a3a186c3e2408f9b4e16ac70e408ba1f6000a003c00715210226003850c810b001c5b9407d800e035a03dc00702a501e600383a480e3001c8434067800e1f5a030c0070cbd0156003891480a7001c9e54051800e4a32027c0071b3901360038120808b001c9f64043800e1d82020c0070dfd00fe5d882cf184900d610f8a5a8043008439980d2805f177400140218cf200165e3801b000a2f0c5c0859311a24bd2002c02f000a00843c1803502fe2ee201ac01b000a00bc192867114422fa2017cbc7005e00d41a88bff26fa1b4a01ac02f000a00843c1817f165500be00380210bc61c5c002937d21d6233c46b8829109200bc01192f516f203141a591bc805f1c5c5e3873326fa43ac46a88a7119e20a401085e3000a1ca401a802f007e1234066917f0ae61df201fc7290ac600ce3528dc0805f0c84019802e806b001c3c1808e80674a7400385211f1600cc5398729006a2ecc1d280d70c6a04ec3bd820f142e05c42c18f1f0bce1acca764035800e14847c580330e52178c37d8035085628dc8b3933313ce1a2434790870332068c19c81e7017d00d600385211f1629cc39485e70bfa17fc2af8035233a19a43b78d9a806b001c37d8f8b0bc6421c90b80352666) (q (ReplayFast.packedGroup 6 0x23e00380ec800b025c002408d800e1d7a044c0071625021e0039184810b001c8e0400180020012041c00711a101f6a3d800480f7001c6de40798366001203bd0db000901d6392800480e71e1c0024071800e0252037c007187101b60038ad480d3001c6264067800e2f0a032c0071669016e0038c5080ab001c5fc405191ca0012027c005291e01440278eef00aa3c0c0418a711b090156028804f1dde018c6ca8d8500aa019412c8ed880ab012c6a040519e0a024408d81151e1648d4781404fa742001c12b8ed9009e3c0c03283cb121200348ed865509c6026c2ad80550631013e04184e31b0901260038318807f161401dc73b000900ce0038033000900d616b8a7902e238fc0804033805a01b45c04025800e0c640064017849a096412b8deb1e360342009c43300964da2006d2bf0009001e0028337000a001c02d806d044a3fcc18b804b0f12221400680790d8a17a40098ec92aee00cc1d182c526d20674090868904261bec53c4013800a016c7f98789000e1b142f4806d002e089418b812f004a0ecc08f80e7000a0b1c02d83b3062e004a012c0071d91004e0758ec3292d001e002805b00da005c112834d1fe60c5c025878900d201bc15c83b307460b1c7a28079000e221423986a7023e06041a18c3704ba0b2c012840d002604bc0d892110075004e01a80490096004c5aa866f16a500969528048800f001401f834d1fe6016c0378067058e0ecc034806d002e089418b8789000e06bc05a8025139200ee07385630759001e002805b0f1201bc03c8007007e0ecc0348017009e00ec0384007800a3fcc02d83170e6e001a01dc00500b601b4112834d1fe60c5c39b804b0f1200ec02886e113923eac0734071800a01c4039406f800a01a43c486cc80d3001402d806d044a3fcc18b85e90d82219444290f4802f001403680a7009e012c014805b062e01240348ab715e62be43498745002e2a4a034c00500da029c02780691032206c4578883000a012c014805b062e01247f98585001e2874085806f07ce14d2034c00500da029c025802900b60c5c0248a1d021622143378a99280e2af2027c04f000a01b45758ec30059013e0938005009e012403680f71fe616143a38075026601a47804075800a01b402580290092103400b8b46809f001403680a700b60c5c0278bd880e33b0c04040358092012c01a406380da001202ec0ef0009000e2f385eb01fe000a02dca450009013e3a2804900962f5c58e80c117a901260028ec31d5e00b408c806d110a2ea2020c063170900fe0028ec31fe61e2453885e90d9900f6a4780048067040c07240219baa020c7df401f81060454714401b803e006c0108083007e36b2010d0510b563d7a00dc01b022e023a00fc01f0036045c711401f9c72020c82a4019820229e2009d01505cd001602580048013004c02d4005801200a400f800500320324044401980420016053801f01ae00a49918009010a02dc4718893114e04a4002851d0bd6444405583df10d60312002c1270009002e08284ce800b0014005801f014e01040429323001200a43a288b71086547c05c400b801600a400481130f1d002e014800b0012007c04480c70031001600f80cd014e027c3a280bb264600240148753103a00cc979800480674c8c00f8009014e027c3a280290ea6207406680870175002e00580af014e002c04f8745017602541ef9323001200cc00f80cd2aa6207401e8753017e174428880768017029c00f800b0112024c05b82cf06a610a4059400b814e007c06b83df2646002401080b9010a0d4c0208033001617649ef400b818a002c07c800480170314005851109a6028c00f80a70082021405c835328822024146403380ba034c00240218012029c00f80d7116a006200ec23311e1002600e86970012029c06780f1015a189c00f80750fd6190c04680af17ea27dc10b80b10149007600480cf0c4e029c04e8b4d01e2007c03a864301ba02fc10b80ca801301f419280a7001203e400286950ea21d2c05980ad2a120174050946b014a187438c80a9005e0074374851b0042041c2f3817100661cc403886fb001a01ec0248a4e80670c9406d804f00663932054c7190ea21d2c28e85eb083a1ba4a55887b064e2762050c47f11b2041203ec0f9000a1a5400f808c803b0b3c0784009814e007407c8005047a0294004861d0d2a007c04680ad01b6013c16a874f0466281417788210bce16a4010401d803a1cc407c800507761a540538511047a029430e801f015202cc0468049015a1c6407882cf0bca144c36a80bd01aa041408380a100f9032e87982790f35032607e878e800704040014077805e0414265404b80ee012a04dcd8502223c2a048cd8500d63c1203bc0772976034a03bc347009752ec091403f9c5e16ac71c402b83da4662005c0a7007e002c34980050c4e179400f80ff0eae034c3218641005618144f0400b8bca00fc05f809d01e2048c00f85e501220d4c07f85e3019614743a787570016012c052403f81fe1d1c2e685e32646237400f80a701e6147401f809f01760334167878f024a1e5c10b80d90e32032201fc0ff0b9a178c991803f014e03cc0a6801f00ee038c04d81230c4e0472071c74706a60c9c0718113842e1c0406c40778b9a1d1c3a9884900ee0e5415f80ac81e7178c991803f003e) (ReplayFast.packedGroup 5 0xf403180050002000c01680088007029c016800300022c0c09980811976001c1128b6104360afc17480110f36206c29e8013183a220c6e78023002a012c643400980963282003c021000200140344001809619bc0018001014e018c5b28b0701ea016c0238133057e0ba440a884328d100060318025000e000c337801b00020d4c1a7800b02660022005c073000619bc384800f152e030c15f834b05ae017c00c833f0b862baa004c007000619bc00d800106a60d3c03a803f0012210c00582e91036220c780808b00562caa005c007000619bc00d800106a60d3c10d801716190026001881510fa0ba4780821b01162c32000c0010e32015c3b482bf11de2a5c40a813304ae0ba2003c06300e619bc001808300360074033806d02660ba440d888300ea0894000803f1e0203fc021800d003e012c3548f010076009c90e8009000e021c02c800b00de17644a940278d822cba00fcf6100ba0eba006c04b00e619240068edb295a1552006c6490d520354006401d803600043a2866f00060b341199539003a0d6c031806500aa501c1a5881d00fa0264047401d80020b34119953901f6208440a940700c6019200dc04b0002000c038801b059a0d5400e401b8096007c337801b0046018c609402380e6017a00fc04b00e2000438c866f0006008c322401b8cde000c00f80270036012c031840c804f012c337802380c6296a00dc04b00e2000438c87450c8a018c5a98bdd18260afc1a582d700ae006c01b401f8096018c642401b8ba601fa001c0030042018c0028ba88007018c01080a7175a1c64000804b0042029c5d68029004e006c01180890cb653cc06a8b75162a000c00f40278b0a0142010c03d0059006e01e8032802f0b5c00c90df0069004e02587fa8003009403986490d321b1c0008013250e005c022868a800300f400086990c92006c03986c70d8a043447e8765010a282a00fc2bf1421006e03981470d890036029800c802f0bf4006401385f20032008ced314e235d2005c02f00150026004803d009e00c401e804f0a7a004400f804080230034024803d00260024027853d0ab6005c00889cd01d1005e17b8060802701e4004c073001a023403b804f007a01ac006804f007a01cc048853d0abe00242ad843301c2014c06f92b10ace459c046804900261bec18a807b0696042400d819d0085004e006853d0012012c21980e100a6023402692570023005c0104009a2ce14f401c802707ae0f2c1ea8049027e004c008800901be043c00d40918a7a007c020806b8a9a018c3fd40419c3e01ac8254031a6d200c4020405180e60142003c007273d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35817 : (runProg 6 (evenMask 217) (s35817,get4 s35817 0) p35817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h52 h64 h76 h78 h84 h86 h90 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,Z7639,(R u1 Z3 1)⟩,⟨(R u1 Z825 1),Z4466,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1751,Z5524,Z1751,Z1751⟩,⟨(R Z2451 u112 112),Z6833,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u20 Z161 20),Z3712,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z1873,Z5707,Z1873,Z1873⟩,⟨(R u117 Z2757 117),Z6955,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3984 u76 76) u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,(R Z4882 u76 76),Z1378,Z1378⟩,⟨(R u48 Z2032 48),Z6246,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,Z7141,Z2965,Z2965⟩⟩,⟨⟨(R u78 Z628 78),(R Z4275 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1597,(R Z5346 u90 90),Z1597,Z1597⟩,⟨(R u107 Z2240 107),Z6741,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3291 126),(R Z7449 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3574,Z7718,(R u65 Z20 65)⟩,⟨Z882,Z4506,Z882,Z882⟩,⟨Z1788,Z5576,Z1788,Z1788⟩,⟨(R u57 Z2516 57),Z6859,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3758,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4786 u76 76) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,Z5774,Z1928,Z1928⟩,⟨(R Z2850 u56 56),(R Z6995 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4010 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5214 u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6386,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),Z7220,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4322,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1635,(R Z5391 u90 90),Z1635,Z1635⟩,⟨(R u107 Z2276 107),Z6766,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3337,Z7503,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7765 u28 28),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4558,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1824 52),Z5612,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6887,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,(R Z4812 u76 76),Z1196,Z1196⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u120 Z2914 120),Z7068,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z493,(R Z4196 u86 86),Z493,Z493⟩,⟨(R Z1496 u125 125),(R Z5253 u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2162,Z6509,Z2162,Z2162⟩,⟨(R Z3121 u116 116),Z7295,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4371,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,Z5433,Z1658,Z1658⟩,⟨Z2336,Z6789,Z2336,Z2336⟩,⟨Z3385,Z7547,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7834,(R u65 Z69 65)⟩,⟨Z1025,Z4642,Z1025,Z1025⟩,⟨Z1846,Z5661,Z1846,Z1846⟩,⟨(R Z2660 u116 116),Z6919,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),(R Z4843 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u7 Z1992 7),Z6018,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z7098,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z553,(R Z4247 u86 86),Z553,Z553⟩,⟨Z1574,(R Z5298 u86 86),Z1574,Z1574⟩,⟨(R u107 Z2221 107),Z6719,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7373,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4416,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5472,Z1723,Z1723⟩,⟨(R u126 Z2391 126),(R Z6808 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3434,(R Z7594 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3528,Z7654,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4473,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z5531,Z1756,Z1756⟩,⟨(R u48 Z2461 48),(R Z6841 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z189 u76 76),Z3732,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1100 u30 30),Z4730,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1897 u53 53),Z5715,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6964,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3992 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1385,(R Z4896 u76 76),Z1385,Z1385⟩,⟨(R Z2053 u56 56),Z6278,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7158,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4292 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1602,(R Z5355 u90 90),Z1602,Z1602⟩,⟨(R u48 Z2254 48),Z6745,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3303 126),Z7470,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7735 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4515,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),Z5588,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2541 121),Z6864,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3763,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1163 71),(R (R Z4793 u76 76) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1934,Z5782,Z1934,Z1934⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7012,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4019 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5225 u86 86),Z1461,Z1461⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6411 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7238 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4332,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1641,(R Z5403 u90 90),Z1641,Z1641⟩,⟨Z2308,Z6772,Z2308,Z2308⟩,⟨Z3352,Z7513,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7783,(R u1 Z40 1)⟩,⟨(R u20 Z971 20),Z4567,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u52 Z1828 52),Z5630,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z3840,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z4818 u76 76),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7073,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4203 u86 86),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1530 126),(R Z5260 u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2173,(R Z6534 u28 28),Z2173,Z2173⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7310 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4382,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5444,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),Z6795,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3412,Z7565,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨(R Z1047 u53 53),Z4647,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1853,Z5667,Z1853,Z1853⟩,⟨Z2665,Z6926,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z336 7),Z3879,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4851 u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),Z7104,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z561,(R Z4256 u90 90),Z561,Z561⟩,⟨Z1580,(R Z5306 u86 86),Z1580,Z1580⟩,⟨(R u107 Z2225 107),Z6724,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3233 u64 64),Z7407,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,Z4423,Z758,Z758⟩,⟨Z1734,Z5494,Z1734,Z1734⟩,⟨(R u48 Z2403 48),Z6812,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3445,Z7605,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7674,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4482,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5543,Z1760,Z1760⟩,⟨(R (R u48 Z2475 48) u64 64),Z6849,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩⟩,⟨⟨Z194,Z3738,Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z4773 u76 76) u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1905 117),Z5731,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6972 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3998 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R (R Z5196 u86 86) u90 90),Z1391,Z1391⟩,⟨(R u120 Z2068 120),Z6330,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3018,(R Z7192 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z679 78),(R Z4306 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1606,(R Z5362 u90 90),Z1606,Z1606⟩,⟨Z2258,(R Z6754 u28 28),Z2258,Z2258⟩,⟨Z3320,(R Z7491 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7748 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),Z4530,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u107 Z1808 107),Z5596,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2548 121),Z6870,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u78 Z288 78),Z3782,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1171 71),(R Z4799 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1943,Z5827,Z1943,Z1943⟩,⟨(R u120 Z2859 120),Z7039,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z450,(R Z4031 u76 76),Z450,Z450⟩,⟨(R Z1472 u30 30),(R Z5237 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2128 121),Z6427,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7251 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4346,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1646,(R Z5417 u90 90),Z1646,Z1646⟩,⟨Z2319,Z6779,Z2319,Z2319⟩,⟨Z3372,Z7518,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7803,(R u1 Z44 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4582,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u52 Z1832 52),Z5642,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2629,Z6895,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z324 71),Z3860,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z4825 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z1975 u118 118),Z5994,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2936 57),Z7082,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4214 u86 86),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1554,(R Z5269 u86 86),Z1554,Z1554⟩,⟨Z2185,(R Z6558 u28 28),Z2185,Z2185⟩,⟨(R u62 Z3191 62),Z7326,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4391,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2354 62),Z6799,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3420,Z7582,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),Z4676,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1862,Z5682,Z1862,Z1862⟩,⟨(R u52 Z2674 52),Z6940,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3883,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R Z4860 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u71 Z2013 71),(R Z6130 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R Z7128 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z599,(R Z4262 u90 90),Z599,Z599⟩,⟨Z1586,(R Z5321 u90 90),Z1586,Z1586⟩,⟨(R u107 Z2232 107),Z6732,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3246,Z7416,Z3246,Z3246⟩⟩,⟨⟨(R Z779 u14 14),Z4432,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1739,Z5508,Z1739,Z1739⟩,⟨Z2415,Z6817,Z2415,Z2415⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,Z7699,(R u1 Z16 1)⟩,⟨Z869,Z4492,Z869,Z869⟩,⟨Z1764,Z5560,Z1764,Z1764⟩,⟨(R (R u48 Z2480 48) u64 64),Z6853,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3753,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4779 u76 76) u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1919,Z5752,Z1919,Z1919⟩,⟨Z2825,Z6979,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),(R Z4004 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5207 u86 86) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2078 u112 112),(R Z6362 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3029 57),Z7204,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4311 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5372 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2262,Z6759,Z2262,Z2262⟩,⟨Z3324,Z7498,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7755 u28 28),(R u65 Z32 65)⟩,⟨Z943,Z4546,Z943,Z943⟩,⟨Z1820,Z5602,Z1820,Z1820⟩,⟨Z2567,Z6875,Z2567,Z2567⟩⟩,⟨⟨(R u7 Z305 7),Z3822,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z4805 u76 76),Z1182,Z1182⟩,⟨Z1951,Z5855,Z1951,Z1951⟩,⟨(R u117 Z2865 117),Z7047,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4046 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1484,(R Z5247 u86 86),Z1484,Z1484⟩,⟨Z2157,(R Z6494 u28 28),Z2157,Z2157⟩,⟨Z3116,Z7259,Z3116,Z3116⟩⟩,⟨⟨(R u78 Z703 78),Z4362,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1652,Z5425,Z1652,Z1652⟩,⟨Z2325,Z6784,Z2325,Z2325⟩,⟨Z3378,Z7534,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7820,(R u65 Z65 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4587,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1836,Z5653,Z1836,Z1836⟩,⟨Z2655,Z6900,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z4837 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1984 7),Z6006,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z7090,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z547,(R Z4230 u86 86),Z547,Z547⟩,⟨Z1563,(R Z5276 u86 86),Z1563,Z1563⟩,⟨(R u107 Z2216 107),Z6713,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3203 126),Z7347,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4403,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5463,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),Z6803,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1080,Z4690,Z1080,Z1080⟩,⟨(R Z1868 u116 116),Z5696,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6948,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3955,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,(R Z4867 u76 76),Z1372,Z1372⟩,⟨(R u71 Z2021 71),(R Z6194 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4268 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1591,(R Z5339 u90 90),Z1591,Z1591⟩,⟨(R u107 Z2236 107),Z6737,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3259 u125 125),Z7438,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z811,Z4451,Z811,Z811⟩,⟨Z1744,Z5515,Z1744,Z1744⟩,⟨(R u107 Z2440 107),Z6824,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,Z7620,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R Z7646 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4467,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨(R u48 Z2455 48),Z6835,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z163,Z3713,Z163,Z163⟩,⟨Z1089,Z4706,Z1089,Z1089⟩,⟨Z1876,Z5709,Z1876,Z1876⟩,⟨(R u117 Z2758 117),Z6958,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3986 u76 76) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1379,(R Z4889 u76 76),Z1379,Z1379⟩,⟨(R u48 Z2035 48),Z6250,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7147,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4282 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1598,(R Z5350 u90 90),Z1598,Z1598⟩,⟨(R u107 Z2241 107),Z6742,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7450 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3575,Z7719,(R u65 Z21 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4508,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1789 u43 43),Z5579,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2521 57),Z6860,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z4787 u76 76) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1930,Z5777,Z1930,Z1930⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6997 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4012 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5216 u86 86),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z6406,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7221,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4327,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1637,(R Z5392 u90 90),Z1637,Z1637⟩,⟨Z2282,(R Z6769 u28 28),Z2282,Z2282⟩,⟨Z3339,Z7506,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7770,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4559,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨(R (R Z2608 u116 116) u118 118),Z6888,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),(R Z4813 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1961,Z5958,Z1961,Z1961⟩,⟨(R u120 Z2924 120),Z7069,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z496,(R Z4199 u86 86),Z496,Z496⟩,⟨(R Z1497 u125 125),(R Z5256 u86 86),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2164,Z6511,Z2164,Z2164⟩,⟨(R Z3123 u116 116),Z7301,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u7 Z713 7),Z4372,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨Z2339,Z6790,Z2339,Z2339⟩,⟨Z3386,Z7549,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z4643,Z1028,Z1028⟩,⟨Z1848,Z5662,Z1848,Z1848⟩,⟨(R Z2661 u116 116),Z6920,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3876,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4844 u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u7 Z1993 7),Z6030,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7100,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z555,(R Z4248 u86 86),Z555,Z555⟩,⟨Z1577,(R Z5301 u86 86),Z1577,Z1577⟩,⟨(R u107 Z2222 107),(R Z6721 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z749 71),Z4418,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5482,Z1724,Z1724⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6809,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3437,(R Z7596 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3530,Z7661,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4474,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5532,Z1757,Z1757⟩,⟨(R u48 Z2463 48),(R Z6842 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1101 u30 30),Z4731,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1900 117),Z5716,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6965,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3994 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1388,(R Z4903 u76 76),Z1388,Z1388⟩,⟨Z2057,Z6294,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7163,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z641,(R Z4294 u90 90),Z641,Z641⟩,⟨Z1603,(R Z5357 u90 90),Z1603,Z1603⟩,⟨(R u48 Z2255 48),Z6749,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7474,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7737 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4516,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1797,Z5590,Z1797,Z1797⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z269 u14 14),Z3764,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1165 71),(R (R Z4794 u76 76) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1935,Z5788,Z1935,Z1935⟩,⟨(R u120 Z2856 120),Z7021,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4020 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z5229 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6414,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3057 121),Z7242,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4338,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1642,(R Z5406 u90 90),Z1642,Z1642⟩,⟨Z2310,Z6773,Z2310,Z2310⟩,⟨Z3353,Z7515,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7798,(R u1 Z41 1)⟩,⟨(R u20 Z973 20),Z4568,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1829,Z5631,Z1829,Z1829⟩,⟨(R u52 Z2619 52),Z6892,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3854,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z4820 u76 76),Z1235,Z1235⟩,⟨(R Z1971 u118 118),Z5978,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7075,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4206 u86 86),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5262 u86 86),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2175,(R Z6538 u28 28),Z2175,Z2175⟩,⟨(R u62 Z3181 62),Z7312,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4383,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5446,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),(R Z6796 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,(R Z7568 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),Z4648,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1855,Z5670,Z1855,Z1855⟩,⟨(R u52 Z2668 52),Z6931,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3880,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z4853 u76 76),Z1341,Z1341⟩,⟨(R u71 Z2007 71),Z6110,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z7112,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z564,(R Z4258 u90 90),Z564,Z564⟩,⟨Z1581,(R Z5312 u86 86),Z1581,Z1581⟩,⟨(R u107 Z2226 107),Z6725,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3234 u64 64),Z7408,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u48 Z768 48),Z4427,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1735,Z5497,Z1735,Z1735⟩,⟨(R u48 Z2404 48),Z6813,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3446,Z7606,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R Z7688 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4483,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z5545,Z1761,Z1761⟩,⟨(R (R u48 Z2477 48) u64 64),Z6850,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3739,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4774 u76 76) u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1908,Z5738,Z1908,Z1908⟩,⟨(R u62 Z2789 62),Z6975,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3999 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R (R Z5200 u86 86) u90 90),Z1392,Z1392⟩,⟨Z2069,Z6350,Z2069,Z2069⟩,⟨(R u57 Z3019 57),Z7196,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4307 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1614,(R Z5363 u90 90),Z1614,Z1614⟩,⟨(R u48 Z2259 48),Z6756,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3321,Z7492,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,(R Z7749 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),Z4532,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1814,Z5597,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6871,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z291 78),Z3783,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1172 71),(R Z4800 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1945,Z5830,Z1945,Z1945⟩,⟨(R u120 Z2860 120),Z7040,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z456,(R Z4042 u76 76),Z456,Z456⟩,⟨Z1476,(R Z5239 u86 86),Z1476,Z1476⟩,⟨Z2136,Z6450,Z2136,Z2136⟩,⟨Z3071,(R Z7252 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z700 78),Z4348,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1649,Z5419,Z1649,Z1649⟩,⟨Z2320,Z6780,Z2320,Z2320⟩,⟨Z3373,(R Z7523 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7808,(R u65 Z62 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4583,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1833,Z5645,Z1833,Z1833⟩,⟨Z2632,Z6896,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z4826 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1976 u118 118),Z5998,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2937 57),Z7084,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4216 u86 86),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1557,(R Z5271 u86 86),Z1557,Z1557⟩,⟨Z2186,Z6586,Z2186,Z2186⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7337,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4392,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5453,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2356 62),Z6800,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,Z7583,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u86 86),Z4686,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1865 u116 116),Z5685,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6942,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3885,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R Z4862 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u71 Z2016 71),Z6174,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7130 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z615,(R Z4263 u90 90),Z615,Z615⟩,⟨Z1588,(R Z5328 u90 90),Z1588,Z1588⟩,⟨(R u107 Z2233 107),Z6733,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3254,Z7417,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z787 78),Z4439,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1740,Z5509,Z1740,Z1740⟩,⟨(R Z2427 u43 43),Z6820,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3470,Z7615,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,Z7706,(R u1 Z17 1)⟩,⟨(R u20 Z875 20),Z4494,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨Z2507,Z6856,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4782 u76 76) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1924,Z5762,Z1924,Z1924⟩,⟨Z2842,Z6981,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z415 65),(R Z4006 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5210 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7209,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4314,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5374 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2266 u43 43),Z6760,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3326,Z7500,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z7756 u28 28),(R u65 Z33 65)⟩,⟨Z958,Z4547,Z958,Z958⟩,⟨(R u52 Z1821 52),Z5606,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2576 52),Z6884,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,(R Z4807 u76 76),Z1184,Z1184⟩,⟨Z1952,Z5856,Z1952,Z1952⟩,⟨(R u117 Z2866 117),Z7049,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4190 u86 86) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1485,(R Z5248 u86 86),Z1485,Z1485⟩,⟨Z2159,Z6498,Z2159,Z2159⟩,⟨(R Z3118 u116 116),Z7264,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z704 78),Z4363,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1654,Z5426,Z1654,Z1654⟩,⟨Z2330,Z6786,Z2330,Z2330⟩,⟨Z3380,Z7536,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7823,(R u65 Z66 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4626,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u52 Z1837 52),Z5655,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2657,Z6905,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z3868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z4838 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1986 7),Z6007,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7094,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z548,(R Z4232 u86 86),Z548,Z548⟩,⟨Z1566,(R Z5286 u86 86),Z1566,Z1566⟩,⟨(R u107 Z2217 107),Z6714,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3205 126),(R Z7356 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4404,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5465,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2380 126),Z6805,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨Z1082,Z4692,Z1082,Z1082⟩,⟨(R Z1869 u116 116),Z5697,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6949 u28 28),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u71 Z361 71),Z3966,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R Z4877 u76 76),Z1373,Z1373⟩,⟨(R u71 Z2022 71),Z6202,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4270 u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1592,(R Z5340 u90 90),Z1592,Z1592⟩,⟨(R u107 Z2237 107),(R Z6738 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3260 u125 125),(R Z7444 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z814 1),Z4452,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5519,Z1746,Z1746⟩,⟨Z2443,(R Z6829 u28 28),Z2443,Z2443⟩,⟨Z3503,Z7622,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R Z7647 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4470,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨(R u48 Z2458 48),(R Z6839 u28 28),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z180,Z3715,Z180,Z180⟩,⟨(R Z1097 u30 30),Z4707,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,Z5711,Z1893,Z1893⟩,⟨(R u117 Z2761 117),Z6959,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3988 u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R Z4892 u76 76),Z1381,Z1381⟩,⟨(R u48 Z2041 48),(R Z6255 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7153,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4283 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1600,(R Z5352 u90 90),Z1600,Z1600⟩,⟨Z2242,Z6743,Z2242,Z2242⟩,⟨(R u126 Z3294 126),Z7455,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3579,Z7720,(R u65 Z22 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4510,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1790 u43 43),Z5586,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2535 121),Z6862,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨(R u71 Z1158 71),(R (R Z4789 u76 76) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1931,Z5778,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6998 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4017 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5220 u86 86),Z1447,Z1447⟩,⟨(R u121 Z2117 121),(R Z6409 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7224,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4330,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1638,(R Z5395 u90 90),Z1638,Z1638⟩,⟨(R (R Z2294 u76 76) u112 112),Z6770,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3341,Z7508,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z7776,(R u1 Z38 1)⟩,⟨(R Z968 u84 84),Z4560,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1826 52),Z5626,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2611 u118 118),Z6889,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1217 120),(R Z4814 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7071,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z499,(R Z4200 u86 86),Z499,Z499⟩,⟨(R Z1498 u125 125),(R Z5257 u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2166,Z6518,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7308,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4376,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5441,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2342 u125 125),Z6793,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,Z7556,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z4644,Z1044,Z1044⟩,⟨Z1849,Z5664,Z1849,Z1849⟩,⟨(R Z2663 u116 116),(R Z6922 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4847 u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u7 Z1995 7),Z6038,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7101,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,(R Z4251 u86 86),Z557,Z557⟩,⟨Z1578,(R Z5302 u86 86),Z1578,Z1578⟩,⟨(R u107 Z2223 107),Z6722,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3231,Z7398,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z751 71),Z4420,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5486,Z1726,Z1726⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6810,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3441,Z7598,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3531,Z7667,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z4475,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5540,Z1758,Z1758⟩,⟨(R u48 Z2467 48),(R Z6843 u28 28),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3735,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1102 u30 30),(R (R (R Z4768 u76 76) u86 86) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1902,Z5726,Z1902,Z1902⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6970,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3995 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R (R Z5194 u86 86) u90 90),Z1389,Z1389⟩,⟨(R u120 Z2059 120),Z6306,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7182,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z644,(R Z4295 u90 90),Z644,Z644⟩,⟨Z1604,(R Z5358 u90 90),Z1604,Z1604⟩,⟨Z2256,Z6750,Z2256,Z2256⟩,⟨Z3317,Z7489,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7741 u28 28),(R u65 Z26 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z4522,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u107 Z1799 107),Z5592,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6866,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z270,Z3778,Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R Z4797 u76 76) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1936,Z5823,Z1936,Z1936⟩,⟨(R u120 Z2857 120),Z7022,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z436,(R Z4026 u76 76),Z436,Z436⟩,⟨(R Z1470 u30 30),(R Z5233 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6425,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7249 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4339,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1643,(R Z5407 u90 90),Z1643,Z1643⟩,⟨Z2316,Z6774,Z2316,Z2316⟩,⟨Z3355,Z7516,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7799,(R u1 Z42 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4570,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u52 Z1830 52),Z5638,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2620 52),Z6893,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R Z4821 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1973 u118 118),Z5986,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7076,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4207 u86 86),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5263 u86 86),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2177,(R Z6550 u28 28),Z2177,Z2177⟩,⟨(R u62 Z3182 62),Z7314,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4384,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5448,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2348,Z6797,Z2348,Z2348⟩,⟨Z3415,Z7572,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3672,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1062 117),Z4674,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1857,Z5671,Z1857,Z1857⟩,⟨(R u52 Z2669 52),Z6934,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z4854 u76 76),Z1358,Z1358⟩,⟨(R u71 Z2010 71),Z6114,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z7122,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z567 u28 28),(R Z4259 u90 90),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1582,(R Z5315 u90 90),Z1582,Z1582⟩,⟨(R u107 Z2228 107),Z6726,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3235 u64 64),Z7410,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u48 Z777 48),Z4430,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1736,Z5498,Z1736,Z1736⟩,⟨(R u48 Z2409 48),Z6814,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3447,Z7612,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R Z7691 u28 28),(R u1 Z14 1)⟩,⟨Z859,Z4484,Z859,Z859⟩,⟨Z1762,Z5549,Z1762,Z1762⟩,⟨(R (R u48 Z2478 48) u64 64),Z6851,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3741,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4776 u76 76) u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1911 117),Z5741,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2790 62),Z6976,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4002 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5202 u86 86) u90 90),Z1393,Z1393⟩,⟨(R u120 Z2072 120),Z6354,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3020 57),Z7199,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4308 u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5365 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2260 48),Z6757,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3322,Z7495,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3608,(R Z7750 u28 28),(R u65 Z30 65)⟩,⟨Z928,Z4534,Z928,Z928⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6873,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z296 u86 86),Z3799,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1174 71),(R Z4801 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1946,Z5831,Z1946,Z1946⟩,⟨(R u117 Z2862 117),(R Z7043 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z460,(R Z4043 u76 76),Z460,Z460⟩,⟨Z1478,(R Z5241 u86 86),Z1478,Z1478⟩,⟨Z2145,Z6470,Z2145,Z2145⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7253 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4350,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1650,Z5421,Z1650,Z1650⟩,⟨Z2322,Z6781,Z2322,Z2322⟩,⟨Z3375,(R Z7525 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7809,(R u65 Z63 65)⟩,⟨(R u20 Z982 20),Z4584,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u52 Z1834 52),Z5646,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2651,Z6897,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z4832 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨(R u57 Z2938 57),Z7086,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4223 u86 86),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1560,(R Z5272 u86 86),Z1560,Z1560⟩,⟨Z2187,Z6602,Z2187,Z2187⟩,⟨(R u126 Z3200 126),Z7338,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4400,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5454,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6801,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3424,(R Z7588 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z4687,Z1077,Z1077⟩,⟨Z1866,Z5686,Z1866,Z1866⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6946,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3886,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,(R Z4863 u76 76),Z1368,Z1368⟩,⟨(R u71 Z2018 71),Z6178,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7131 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z618,(R Z4266 u90 90),Z618,Z618⟩,⟨Z1589,(R Z5334 u90 90),Z1589,Z1589⟩,⟨(R u107 Z2234 107),Z6734,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3257,(R Z7424 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z798 78),Z4448,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1741,Z5510,Z1741,Z1741⟩,⟨(R u107 Z2438 107),Z6822,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3471,Z7618,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7712,(R u1 Z18 1)⟩,⟨(R u20 Z877 20),Z4495,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1771,Z5572,Z1771,Z1771⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4783 u76 76) u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1925,Z5766,Z1925,Z1925⟩,⟨(R (R Z2848 u53 53) u56 56),Z6986,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4007 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5211 u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7217 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4316,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1633,(R Z5376 u90 90),Z1633,Z1633⟩,⟨(R u107 Z2270 107),Z6761,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3328,Z7501,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3612,(R Z7759 u28 28),(R u65 Z34 65)⟩,⟨Z961,Z4548,Z961,Z961⟩,⟨Z1822,Z5609,Z1822,Z1822⟩,⟨Z2585,Z6885,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z309 7),Z3824,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1187 20),(R Z4808 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1954,Z5862,Z1954,Z1954⟩,⟨(R u120 Z2912 120),Z7050,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4192 u86 86) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1487,(R Z5250 u86 86),Z1487,Z1487⟩,⟨Z2160,Z6502,Z2160,Z2160⟩,⟨(R Z3119 u116 116),Z7265,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z705,Z4366,Z705,Z705⟩,⟨Z1655,Z5429,Z1655,Z1655⟩,⟨Z2332,Z6787,Z2332,Z2332⟩,⟨Z3382,Z7538,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7827,(R u65 Z67 65)⟩,⟨Z1023,Z4630,Z1023,Z1023⟩,⟨(R u52 Z1838 52),Z5657,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2658,Z6911,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z4839 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1987 7),Z6010,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z7096,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z550,(R Z4235 u86 86),Z550,Z550⟩,⟨Z1571,(R Z5287 u86 86),Z1571,Z1571⟩,⟨(R u107 Z2219 107),Z6717,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3206 126),Z7364,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4414,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z5467,Z1706,Z1706⟩,⟨(R u126 Z2382 126),Z6806,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z7592 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3708,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1083,Z4702,Z1083,Z1083⟩,⟨(R Z1870 u116 116),Z5700,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6950,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3982 u76 76) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,(R Z4878 u76 76),Z1375,Z1375⟩,⟨(R u71 Z2023 71),Z6218,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7138,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4271 u90 90),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1594,(R Z5341 u90 90),Z1594,Z1594⟩,⟨(R u107 Z2238 107),Z6739,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3261 u125 125),(R Z7446 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),Z4462,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z5521,Z1749,Z1749⟩,⟨(R u107 Z2444 107),Z6831,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,Z7631,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R Z7649 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4471,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5530,Z1755,Z1755⟩,⟨(R u48 Z2459 48),(R Z6840 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3729,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),Z4708,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1894 u53 53),Z5712,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2764 117),(R Z6961 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3990 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R Z4893 u76 76),Z1384,Z1384⟩,⟨(R u48 Z2048 48),Z6270,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7155,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4290 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1601,(R Z5353 u90 90),Z1601,Z1601⟩,⟨(R u48 Z2253 48),Z6744,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7461,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7734 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4512,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1791 u43 43),Z5587,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6863,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z266,Z3762,Z266,Z266⟩,⟨(R u71 Z1161 71),(R (R Z4791 u76 76) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1933,Z5781,Z1933,Z1933⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7003,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4018 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,(R Z5223 u86 86),Z1459,Z1459⟩,⟨(R u121 Z2119 121),(R Z6410 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z7232,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4331,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1640,(R Z5396 u90 90),Z1640,Z1640⟩,⟨Z2295,Z6771,Z2295,Z2295⟩,⟨Z3351,(R Z7512 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7782,(R u1 Z39 1)⟩,⟨Z969,Z4566,Z969,Z969⟩,⟨Z1827,Z5627,Z1827,Z1827⟩,⟨(R (R Z2612 u116 116) u118 118),Z6890,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z3837,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R Z4816 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1965,Z5970,Z1965,Z1965⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7072 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z514,(R Z4202 u86 86),Z514,Z514⟩,⟨(R Z1499 u125 125),(R Z5258 u86 86),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2171,Z6522,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7309,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4380,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5443,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2344 u125 125),Z6794,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,Z7560,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z87,Z3665,Z87,Z87⟩,⟨(R Z1046 u53 53),Z4646,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1851,Z5666,Z1851,Z1851⟩,⟨(R Z2664 u116 116),Z6925,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3878,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u28 28),(R Z4848 u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u7 Z1996 7),Z6058,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7103,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z559,(R Z4254 u90 90),Z559,Z559⟩,⟨Z1579,(R Z5305 u86 86),Z1579,Z1579⟩,⟨(R u107 Z2224 107),Z6723,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3232 u64 64),Z7402,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z754,Z4422,Z754,Z754⟩,⟨Z1729,Z5487,Z1729,Z1729⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,⟨Z3443,Z7599,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3534,Z7673,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z4476,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z5541,Z1759,Z1759⟩,⟨(R u48 Z2472 48),(R Z6844 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3737,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R (R Z4772 u76 76) u86 86),Z1129,Z1129⟩,⟨(R u117 Z1903 117),Z5730,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6971,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z387,(R Z3996 u76 76),Z387,Z387⟩,⟨Z1390,(R (R Z5195 u86 86) u90 90),Z1390,Z1390⟩,⟨(R u120 Z2062 120),(R Z6310 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7189,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z651,(R Z4296 u90 90),Z651,Z651⟩,⟨Z1605,(R Z5361 u90 90),Z1605,Z1605⟩,⟨Z2257,Z6751,Z2257,Z2257⟩,⟨Z3319,Z7490,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7743 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z919 20),Z4523,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u107 Z1805 107),Z5593,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),Z6869,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z286,Z3780,Z286,Z286⟩,⟨(R u71 Z1169 71),(R (R Z4798 u76 76) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨(R u120 Z2858 120),Z7038,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z440,(R Z4030 u76 76),Z440,Z440⟩,⟨(R Z1471 u30 30),(R Z5235 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2126 121),Z6426,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),(R Z7250 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4340,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1644,(R Z5410 u90 90),Z1644,Z1644⟩,⟨Z2318,Z6775,Z2318,Z2318⟩,⟨Z3359,Z7517,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7800,(R u1 Z43 1)⟩,⟨(R u20 Z976 20),Z4571,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1831,Z5641,Z1831,Z1831⟩,⟨(R u52 Z2623 52),Z6894,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z4824 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1974 u118 118),(R Z5990 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2933 57),Z7079,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4212 u86 86),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R Z5266 u86 86),Z1553,Z1553⟩,⟨Z2183,(R Z6554 u28 28),Z2183,Z2183⟩,⟨(R u62 Z3188 62),(R Z7322 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4390,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5449,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6798,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3417,(R Z7578 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),Z4675,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1859,Z5681,Z1859,Z1859⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z6936 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3882,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R Z4857 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u71 Z2012 71),Z6126,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z7123,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4260 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1583,(R Z5317 u90 90),Z1583,Z1583⟩,⟨(R u107 Z2230 107),Z6727,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3245,(R Z7413 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u48 Z778 48),Z4431,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1738,Z5501,Z1738,Z1738⟩,⟨(R u48 Z2411 48),Z6815,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3449,Z7613,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z7693 u28 28),(R u1 Z15 1)⟩,⟨Z864,Z4490,Z864,Z864⟩,⟨Z1763,Z5550,Z1763,Z1763⟩,⟨(R (R u48 Z2479 48) u64 64),Z6852,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3752,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4778 u76 76) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1914 117),Z5745,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2792 62),Z6978,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4003 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1427,(R (R Z5206 u86 86) u90 90),Z1427,Z1427⟩,⟨(R u120 Z2075 120),Z6358,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3022 57),Z7203,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4310 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5371 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2261 48),Z6758,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3323,Z7496,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R Z7753 u28 28),(R u65 Z31 65)⟩,⟨Z935,Z4535,Z935,Z935⟩,⟨Z1819,Z5600,Z1819,Z1819⟩,⟨Z2560,Z6874,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z3818,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z4803 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1948,Z5837,Z1948,Z1948⟩,⟨(R u117 Z2863 117),Z7046,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4044 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1481,(R Z5245 u86 86),Z1481,Z1481⟩,⟨Z2151,Z6478,Z2151,Z2151⟩,⟨Z3107,Z7258,Z3107,Z3107⟩⟩,⟨⟨(R u78 Z702 78),Z4352,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1651,Z5423,Z1651,Z1651⟩,⟨Z2323,(R Z6783 u28 28),Z2323,Z2323⟩,⟨Z3376,Z7533,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7818,(R u65 Z64 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4586,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u52 Z1835 52),Z5652,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2652,Z6898,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z3864,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R Z4836 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1981 7),Z6005,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z7089,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4224 u86 86),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1562,(R Z5275 u86 86),Z1562,Z1562⟩,⟨Z2188,Z6638,Z2188,Z2188⟩,⟨(R u126 Z3202 126),Z7339,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4402,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5458,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6802,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4688,Z1079,Z1079⟩,⟨(R Z1867 u116 116),Z5693,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2680 52),Z6947,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3935,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R Z4866 u76 76),Z1369,Z1369⟩,⟨(R u71 Z2019 71),Z6186,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4267 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1590,(R Z5338 u90 90),Z1590,Z1590⟩,⟨(R u107 Z2235 107),Z6735,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3258 u125 125),Z7428,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4450,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1743,Z5511,Z1743,Z1743⟩,⟨(R u107 Z2439 107),Z6823,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3472,Z7619,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7713,(R u65 Z19 65)⟩,⟨(R u20 Z879 20),Z4505,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1787 u43 43),Z5575,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2515 57),Z6858,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3757,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4784 u76 76) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1927,Z5767,Z1927,Z1927⟩,⟨(R (R Z2849 u53 53) u56 56),Z6988,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4008 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5212 u86 86),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2091 57),Z6374,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3045 121),Z7218,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4319,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1634,(R Z5380 u90 90),Z1634,Z1634⟩,⟨(R u107 Z2271 107),Z6765,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3333,(R Z7502 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7763 u28 28),Z35⟩,⟨(R Z964 u84 84),Z4551,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z5611,Z1823,Z1823⟩,⟨Z2596,Z6886,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z310 7),Z3825,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u20 Z1193 20),(R Z4811 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1955,Z5868,Z1955,Z1955⟩,⟨(R u120 Z2913 120),(R Z7058 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4195 u86 86),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1495 u125 125),(R Z5252 u86 86),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2161,Z6506,Z2161,Z2161⟩,⟨Z3120,Z7267,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z707 7),Z4367,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,Z5431,Z1656,Z1656⟩,⟨Z2334,Z6788,Z2334,Z2334⟩,⟨Z3384,Z7541,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7831,(R u65 Z68 65)⟩,⟨Z1024,Z4631,Z1024,Z1024⟩,⟨Z1845,Z5658,Z1845,Z1845⟩,⟨Z2659,Z6918,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z4841 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1990 7),Z6014,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z7097 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z551,(R Z4236 u86 86),Z551,Z551⟩,⟨Z1572,(R Z5290 u86 86),Z1572,Z1572⟩,⟨(R u107 Z2220 107),Z6718,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3209 126),Z7372,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4415,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6807,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3433,(R Z7593 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3710,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1086,Z4703,Z1086,Z1086⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R (R u52 Z2687 52) u56 56),Z6953,(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3983 u76 76) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R Z4881 u76 76),Z1376,Z1376⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z7139,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,(R Z4274 u90 90),Z625,Z625⟩,⟨Z1595,(R Z5342 u90 90),Z1595,Z1595⟩,⟨(R u107 Z2239 107),Z6740,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3263 u125 125),(R Z7447 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z823 1),Z4463,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u107 Z2446 107),Z6832,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3517,Z7637,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35817 ok35817)
