import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6039994379) (lf 828743704692031500) (lf 57349)) (node (lf 12013854883) (lf 100066027552796) (lf 12013854883) (lf 12013854883)) (node (lf 1777861) (lf 1035944469373550644) (lf 1777861) (lf 1777861)) (node (lf 62129856929895) (lf 134702523547656) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 963886874261880843) (lf 828753600833699860) (lf 1663115)) (node (lf 24741897609229) (lf 1080958476085461032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1035927976967716918) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 137999044444186) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1728659) (lf 1035922479140667416) (lf 972867685371740196) (lf 1728659)) (node (lf 101717107957927) (lf 7114276904) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565912) (lf 12885639232) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326247) (lf 1130511270018580522) (lf 3326247) (lf 3326247))) (node (node (lf 1946329101) (lf 1035951066443415576) (lf 1946329101) (lf 1946329101)) (node (lf 4362477601) (lf 9150539918246993887276) (lf 4362477601) (lf 4362477601)) (node (lf 7181475939) (lf 131955623329876) (lf 7181475939) (lf 7181475939)) (node (lf 3178841) (lf 134703731048522) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597573) (lf 126450682626059) (lf 6051252709085342334988) (lf 1597573)) (node (lf 125905692565667) (lf 8486367050803601473564) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1117015860944044084) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 1130534357481406472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7526974222789667537028) (lf 123152416636939) (lf 972858889278717972) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 918834384642424872) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 8486421110491804434490) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 1130514567882424352) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 426008) (lf 972868784883367974) (lf 117108525670533)) (node (lf 1531963) (lf 819749693805723692) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 9150666030031676768320) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522869) (lf 138002265882672) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 864776894657396764) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 126455380754476) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542244) (lf 123152416637018) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440993) (lf 6124949611188743929864) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 125351036878859) (lf 909804095509233676) (lf 4630683653)) (node (lf 127005875298467) (lf 116558702215196) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 7822284278442500816950) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 1103492968776024076) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 85764591550488) (lf 7969741122048971030554) (lf 1433745)) (node (lf 26941189365801) (lf 954868679756480552) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 123157785346106) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 137999715794980) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 105559156588568) (lf 111063023091786) (lf 18143619751945)) (node (lf 483373) (lf 7527091331768779194412) (lf 483373) (lf 483373)) (node (lf 52232909938767) (lf 9150611993433217990732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260741) (lf 134704671424600) (lf 3260741) (lf 3260741))) (node (node (lf 53328528793625) (lf 8264916049926136627228) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953940565910645915652) (lf 918836583665713204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 126458870415456) (lf 16577847527) (lf 16577847527)) (node (lf 3457387) (lf 720650710391455752) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 954868679756480523) (lf 828750302298767380) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 125354795368476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 8486457137089800208438) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 137998641790996) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 94560953106456) (lf 891813892027105312) (lf 5435957257)) (node (lf 3557187619) (lf 1117004865827602472) (lf 3557187619) (lf 3557187619)) (node (lf 135804653068487) (lf 8486457142587358347328) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195163) (lf 1103490771497566246) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 116554273030168) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893667069982) (lf 9150422824656682041388) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 8412724220483030745172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490125) (lf 1103490773510832196) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454621) (lf 1035913683047710748) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 1026926274868150324) (lf 1630279) (lf 1630279)) (node (lf 2040049) (lf 1103458883646619656) (lf 2040049) (lf 2040049)) (node (lf 3375481) (lf 972852292208689160) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548869) (lf 864776894657298439) (lf 7453151215494289850380) (lf 548869)) (node (lf 8338730055520019054755) (lf 7896044218846057807900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760544960648) (lf 14227767348) (lf 118760544960648) (lf 118760544960648)) (node (lf 61030076833871) (lf 1103489669972656136) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000833945388945089052676) (lf 14227767303) (lf 7969741118750436147220) (lf 81000833945388945089052676)) (node (lf 3020201997) (lf 105557411659816) (lf 3020201997) (lf 3020201997)) (node (lf 5704933395) (lf 136351656640566) (lf 5704933395) (lf 5704933395)) (node (lf 16711884985) (lf 1130512368456482842) (lf 16711884985) (lf 16711884985))) (node (node (lf 29138736029715) (lf 100059182432280) (lf 972868784883105830) (lf 29138736029715)) (node (lf 12416639143) (lf 123152416636968) (lf 12416639143) (lf 12416639143)) (node (lf 123709622509781) (lf 9150593972437638709312) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 1130522265135022122) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 15033171992) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567416) (lf 8855401020266358947884) (lf 12953567416) (lf 12953567416)) (node (lf 6913024067) (lf 8412724221582542372950) (lf 6913024067) (lf 6913024067)) (node (lf 3359067) (lf 1130534361910591562) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 7305631306099873546252) (lf 1335443)) (node (lf 1026915284114751620) (lf 105563585773596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1117018059967332404) (lf 1679437) (lf 1679437)) (node (lf 16175186156) (lf 1130491476795719692) (lf 16175186156) (lf 16175186156))) (node (node (lf 139275) (lf 15301640199) (lf 7231844337501482516506) (lf 139275)) (node (lf 4228243499) (lf 12214255656) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 9150539925943575281722) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326211) (lf 1103473179177041956) (lf 3326211) (lf 3326211))) (node (node (lf 116558232961156) (lf 1008906378532012056) (lf 7969903260431649685546) (lf 116558232961156)) (node (lf 34638576050203) (lf 954857684640104492) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 8412670172889455689804) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 138003205521456) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 1026906483658653724) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 136350985551916) (lf 15235342531) (lf 15235342531)) (node (lf 15906676901) (lf 126450951569498) (lf 15906676901) (lf 15906676901)) (node (lf 3391845) (lf 630578719991365640) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 954863182198259723) (lf 101164465651724) (lf 11074084997)) (node (lf 126456052375714) (lf 117658213859356) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062962225558880396) (lf 8486367065097252634678) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 1130525561656688652) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 837755296490422296) (lf 828752502127362080) (lf 1695883)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 8855473085556978401338) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 1103512761596231716) (lf 3162383) (lf 3162383))) (node (node (lf 1261056276323049492) (lf 105560230330392) (lf 1071975470918910040) (lf 1261056276323049492)) (node (lf 532509) (lf 8412535047308448284716) (lf 532509) (lf 532509)) (node (lf 12913153249393488019486) (lf 1117004865827848268) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227975) (lf 138004682702958) (lf 3227975) (lf 3227975))) (node (node (lf 35736342700049) (lf 8855211860285916020764) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182403) (lf 1008908577555300404) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781927) (lf 136354475212896) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 720650712538939400) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 105560230330375) (lf 7969714097152671875092) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 1080949679992946716) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 116560447045686) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 1130507970007253012) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 123151745089560) (lf 999900283084193824) (lf 9731940489)) (node (lf 12282388643) (lf 1008922871206674472) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 116561118134336) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 134701315129382) (lf 3326235) (lf 3326235))) (node (node (lf 711654513434574986) (lf 1080980466318344216) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372719) (lf 864785692495446060) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315872) (lf 9150593983432754987092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260753) (lf 1103500669115629636) (lf 3260753) (lf 3260753))) (node (node (lf 1008911880453079196) (lf 10469408796) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736550504854511622) (lf 1116998268757737524) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1630363545429098570) (lf 1103466580228128776) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473785) (lf 999900281473581064) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 85769020735499) (lf 8781316788803793485836) (lf 548875)) (node (lf 55528894275619) (lf 8855274910680699322396) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 1080981565829988404) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 1130514566271811592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293082253) (lf 125351037190155) (lf 891813891221798932) (lf 95118293082253)) (node (lf 130303739076749) (lf 123151745187880) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 8412580091001303466042) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 1130534358689366042) (lf 2056413) (lf 2056413))) (node (node (lf 46731190542357) (lf 116553870114840) (lf 909828290939273254) (lf 46731190542357)) (node (lf 16577454263) (lf 1117018059967332392) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930391) (lf 8855464081656258527296) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244337) (lf 16845832240) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 1080990361923141656) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 11543461932) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 125358687682646) (lf 15504023779) (lf 15504023779)) (node (lf 3490139) (lf 134706147213392) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 94565113888779) (lf 6272631652368769122316) (lf 1089541)) (node (lf 1368103) (lf 112160655638556) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 131948912394292) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 1130494775330652172) (lf 811091) (lf 811091))) (node (node (lf 647179) (lf 15435874315) (lf 6125057707475405668378) (lf 647179)) (node (lf 7449600047) (lf 963872580610506792) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 8412679170193105797178) (lf 121510599237781) (lf 121510599237781)) (node (lf 3547567) (lf 137999715532836) (lf 3547567) (lf 3547567))) (node (node (lf 14429708435) (lf 1080963973643681816) (lf 118759604551728) (lf 14429708435)) (node (lf 102816351084699) (lf 1026915279751774252) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 116561923440716) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 138004682096688) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 1116978477548240924) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 100061598367796) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 868442) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539301) (lf 828743704423596040) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 954865381221548043) (lf 6125012668180596998164) (lf 13221601413)) (node (lf 22542605918217) (lf 10469720092) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 7822338321638029361206) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 1130491477332590612) (lf 1859795) (lf 1859795))) (node (node (lf 927837191354318986) (lf 85767946993688) (lf 747685502295261216) (lf 927837191354318986)) (node (lf 62125695639569) (lf 12885426216) (lf 62125695639569) (lf 62125695639569)) (node (lf 14564384979) (lf 131953878499386) (lf 14564384979) (lf 14564384979)) (node (lf 3293455) (lf 134701314867238) (lf 3293455) (lf 3293455))) (node (node (lf 50029859676187) (lf 954875276826345496) (lf 50029859676187) (lf 50029859676187)) (node (lf 11658630516849915559964) (lf 7084387488397454164012) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 123160269340878) (lf 963886874530332756) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162443) (lf 1130512370872401982) (lf 3162443) (lf 3162443))) (node (node (lf 87046200935750735069642768) (lf 837755296490618908) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369674949) (lf 1080966172666970164) (lf 15369674949) (lf 15369674949)) (node (lf 9076870067985174806694) (lf 131956697071716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441009) (lf 7453223270889304653832) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 954875276826345479) (lf 7010501419716539875348) (lf 1138699)) (node (lf 837765199746654346) (lf 94561490010152) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040845519) (lf 8412724203990356328502) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 1103500665894404116) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 327704) (lf 7453250307880231714852) (lf 1204243)) (node (lf 3557187621) (lf 1117009263874179112) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 963875880487796800) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 1103503965637296166) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 1008923970718318616) (lf 1286173) (lf 1286173)) (node (lf 864796144299327646) (lf 8855301941074556616748) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709890961569) (lf 125358553464916) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424597) (lf 1130534361507938372) (lf 3424597) (lf 3424597))) (node (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 1035940071326974004) (lf 15503909063) (lf 15503909063)) (node (lf 16175177957) (lf 1103472077786349576) (lf 16175177957) (lf 16175177957)) (node (lf 3219847) (lf 909801896888844296) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411561483) (lf 7305604284502109274124) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 7896071240443822080028) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 737332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436039342) (lf 1130522262853320712) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112710479093893) (lf 737287) (lf 1071957876316946452) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 131948911951912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 9150449853951027707962) (lf 14430134467) (lf 14430134467)) (node (lf 137455329968348) (lf 137999447097376) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 46732801122309) (lf 125351036878872) (lf 1071957877524906022) (lf 46732801122309)) (node (lf 136352328261814) (lf 131948912394280) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 126456722931776) (lf 16711885013) (lf 16711885013)) (node (lf 3375413) (lf 138001863180336) (lf 3375413) (lf 3375413))) (node (node (lf 990878240020267148) (lf 16643981336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570617411) (lf 1026915280154820652) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 9150666042126304673878) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 1130534363252768862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 105557411659783) (lf 7969732107153134878732) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8486457122796149047324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 16107044916) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023669) (lf 134702523580428) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 1138794) (lf 738675006653104154) (lf 647215)) (node (lf 12819226791) (lf 102261695397928) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 102261695660090) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 1103489671851704356) (lf 3260681) (lf 3260681))) (node (node (lf 14362591378) (lf 963872580610506776) (lf 107764488208452) (lf 14362591378)) (node (lf 1126002723126591642) (lf 1116987273641361452) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034775) (lf 1117004865827717196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 134703463465030) (lf 3547567) (lf 3547567))) (node (node (lf 1564831) (lf 6862963500321660567580) (lf 1564831) (lf 1564831)) (node (lf 55531042086981) (lf 100062672109620) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219110) (lf 9150612004428334268512) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457383) (lf 693629112627183624) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7231862348606289805445) (lf 102261695397899) (lf 693635711844433940) (lf 7231862348606289805445)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8486421108292781178934) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 1130494775867523092) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 85769020735512) (lf 747685504442744864) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 1008918473160097832) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16577667287) (lf 9150503900445091135552) (lf 16577667287) (lf 16577667287)) (node (lf 3277077) (lf 1103486373450989606) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 112157300195352) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211743) (lf 8412553061706957799468) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926440472734) (lf 117661971955796) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375437) (lf 1103500668712976446) (lf 3375437) (lf 3375437))) (node (node (lf 123705863954589) (lf 963856087936040988) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 954868679756480564) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040039) (lf 136354877866086) (lf 2040039) (lf 2040039)) (node (lf 3391859) (lf 7969741112153366380552) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 112157300195335) (lf 738671708118220820) (lf 614411)) (node (lf 26941055131685) (lf 963864884028997672) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 9150593966940080570422) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1117028512710705334) (lf 1130491477735243802) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013707411) (lf 954857684640038936) (lf 101166076264484) (lf 12013707411)) (node (lf 1499191) (lf 1035945568885194792) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1026926274868363328) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162407) (lf 134701583302698) (lf 3162407) (lf 3162407))) (node (node (lf 1946378261) (lf 1117010363385823256) (lf 1946378261) (lf 1946378261)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 123709958062240) (lf 1080980466318524500) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359063) (lf 1103503967784779846) (lf 3359063) (lf 3359063))) (node (node (lf 11476967587) (lf 8412535038512355262492) (lf 11476967587) (lf 11476967587)) (node (lf 13356277897) (lf 963886874261880884) (lf 13356277897) (lf 13356277897)) (node (lf 15906676909) (lf 1103475376321282056) (lf 15906676909) (lf 15906676909)) (node (lf 102258473893899) (lf 6051198665889813790732) (lf 102258473893899) (lf 102258473893899)))))) (node (node (node (node (node (lf 90117) (lf 125351036649483) (lf 7010429357724455305228) (lf 90117)) (node (lf 15235080355) (lf 7084387479601361141788) (lf 15235080355) (lf 15235080355)) (node (lf 14564237449) (lf 116555346772020) (lf 14564237449) (lf 14564237449)) (node (lf 62129856929871) (lf 138001058430984) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155085) (lf 116554273030155) (lf 7231871355800711905300) (lf 1155085)) (node (lf 3288703013) (lf 1116987273641295912) (lf 3288703013) (lf 3288703013)) (node (lf 5839167571) (lf 126456051843126) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 138001058578458) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 1080958476085461016) (lf 8781623046772594769956) (lf 12013756563)) (node (lf 12416639155) (lf 131948912263208) (lf 12416639155) (lf 12416639155)) (node (lf 12691900403601495457816) (lf 8412724209487914467392) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3522857) (lf 1130512369530224682) (lf 3522857) (lf 3522857))) (node (node (lf 88521223397525) (lf 123152416636952) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 116559775957036) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806339) (lf 136353669906516) (lf 6778806339) (lf 6778806339)) (node (lf 3211609) (lf 138002265931850) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1204363) (lf 327687) (lf 6125039685380314759180) (lf 1204363)) (node (lf 125905692565637) (lf 864776897476165660) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532298) (lf 15033172020) (lf 113263389532298) (lf 113263389532298)) (node (lf 202317723713616) (lf 1103463281961631756) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7527046280383705464964) (lf 15033171979) (lf 6051252716781923729434) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 963870381587218472) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 918836585679126586) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 137999447359520) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 864791188308672536) (lf 8781623047872106397734) (lf 85771907383428)) (node (lf 4228341787) (lf 837764092583641132) (lf 4228341787) (lf 4228341787)) (node (lf 1558297154224275530) (lf 131954281152576) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359031) (lf 16442327088) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 954848888546983964) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1116987273641803820) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1080987063388209242) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490145) (lf 630578717843881992) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 7113965579) (lf 76971183046668) (lf 4630814725)) (node (lf 127005875364007) (lf 8265105201110486532124) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886822541) (lf 7896071254737473241142) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 1130514566540247052) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 774704900767711256) (lf 101165405175834) (lf 1695889)) (node (lf 35737416622125) (lf 963875879145439272) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 8486529196882861523002) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 1103500666968145956) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233365) (lf 1008911876090232856) (lf 972888582535184458) (lf 48930482233365)) (node (lf 483357) (lf 7822239236948668891180) (lf 483357) (lf 483357)) (node (lf 12913153249393756520526) (lf 125358016593996) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3342661) (lf 138003206307928) (lf 3342661) (lf 3342661))) (node (node (lf 35736342732825) (lf 8412490002516081475612) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295802051) (lf 954865381221548084) (lf 14295802051) (lf 14295802051)) (node (lf 16040911047) (lf 1080987063388291168) (lf 16040911047) (lf 16040911047)) (node (lf 3506539) (lf 828750301493461000) (lf 3506539) (lf 3506539)))) (node (node (node (lf 22541666164741) (lf 105559156588555) (lf 7231844334202947633172) (lf 22541666164741)) (node (lf 90068884532267569981440010) (lf 1035913683316555804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 954863183674900534) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 134702523645972) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 3489988632) (lf 909828290536620064) (lf 3288604689)) (node (lf 3959873587) (lf 13690830888) (lf 3959873587) (lf 3959873587)) (node (lf 14967038151) (lf 954868681233039424) (lf 14967038151) (lf 14967038151)) (node (lf 3244315) (lf 1130512369261789222) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 1008922871206674456) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 102266124582956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 8486511196778003169364) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 1130512371275055172) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454609) (lf 85769020932124) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 1035933474257109044) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355549855972) (lf 1130480481410842632) (lf 136355549855972) (lf 136355549855972)) (node (lf 3408249) (lf 909828288926007304) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155655) (lf 85767946993675) (lf 666609716033650700) (lf 155655)) (node (lf 1351717) (lf 837755298638151708) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1008923970718318644) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 1103490769484300296) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 8781397857995132813332) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 112155286732840) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 7822284280641524072506) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 1130514567479771162) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46731190509587) (lf 102258474123288) (lf 855785095410728998) (lf 46731190509587)) (node (lf 12819292339) (lf 1117015860944044072) (lf 12819292339) (lf 12819292339)) (node (lf 14564384981) (lf 123158187999296) (lf 14564384981) (lf 14564384981)) (node (lf 3309867) (lf 1130525563669954602) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230797) (lf 1080989262411497496) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272032) (lf 9150548925446248644652) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913024035) (lf 1008923971389489238) (lf 6913024035) (lf 6913024035)) (node (lf 3391835) (lf 134704670638160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 918828887084204043) (lf 7453205258689818394636) (lf 1597587)) (node (lf 125355399856260) (lf 8412634117704157593628) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 15301640244) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 1103472078054785036) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 15301640203) (lf 7305631313796454940698) (lf 253969)) (node (lf 7449468971) (lf 864793387331960872) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 116560715481146) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3350935) (lf 1130494776941264932) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 1026920777309929496) (lf 8191264189316566958122) (lf 954848892909928580)) (node (lf 105015911276715) (lf 963864884029063212) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 8486457149184428113996) (lf 15101305045) (lf 15101305045)) (node (lf 3309885) (lf 134705073340464) (lf 3309885) (lf 3309885))) (node (node (lf 10805829787) (lf 1035913683047612444) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 837769590141796404) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 1080990361923141722) (lf 15369543845) (lf 15369543845)) (node (lf 3424613) (lf 6051198663690790535176) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 100061598367755) (lf 7969903243938975268876) (lf 13221568645)) (node (lf 126456052433063) (lf 1035913683048022044) (lf 126456052433063) (lf 126456052433063)) (node (lf 1062970472097464460) (lf 864791191127326774) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056419) (lf 1103512759985618956) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 864776894657298456) (lf 7231862355198526914592) (lf 1433759)) (node (lf 62125695672361) (lf 1035933474257109032) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104422856315822162) (lf 126456320278586) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3211535) (lf 1130534359360454692) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275853246472) (lf 1080969471201902616) (lf 1071978769453793374) (lf 1261056275853246472)) (node (lf 434221) (lf 8486322023603420708908) (lf 434221) (lf 434221)) (node (lf 12913148743045081579550) (lf 13691076684) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260743) (lf 1103489673596534846) (lf 3260743) (lf 3260743))) (node (node (lf 53328528744465) (lf 9150359765465805717532) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295867589) (lf 1026922976333217844) (lf 14295867589) (lf 14295867589)) (node (lf 15503777959) (lf 126459138850916) (lf 15503777959) (lf 15503777959)) (node (lf 3309935) (lf 828752500516749320) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740061023700435124228) (lf 105560230330379) (lf 6125057704176870785044) (lf 9740061023700435124228)) (node (lf 102816082649251) (lf 10469851164) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 117659958689846) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 1103490770289606676) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 125351036780568) (lf 1071957877122252832) (lf 10805715085)) (node (lf 12282388627) (lf 1026937269984591912) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 8265105220901695832128) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 137999850012710) (lf 3178785) (lf 3178785))) (node (node (lf 837756402579759242) (lf 1117009263874179096) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 105015911309487) (lf 8265006130714777223212) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401054597152) (lf 123159530176596) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342673) (lf 1103503967650562116) (lf 3342673) (lf 3342673))) (node (node (lf 1008911880453079184) (lf 6863008536317934354460) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 12885426228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 1130488177992351752) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506553) (lf 1071957875511640072) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 6051225687487578062860) (lf 286739)) (node (lf 29140078370853) (lf 9150422815860589019164) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 14362001460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235982) (lf 134699301863432) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112710479126669) (lf 7114276875) (lf 101165002522644) (lf 112710479126669)) (node (lf 95119165653132) (lf 125351036878888) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430150867) (lf 8486367067296275890234) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 1103473178908606496) (lf 2007277) (lf 2007277))) (node (node (lf 29138736029701) (lf 117653515960344) (lf 101166210482214) (lf 29138736029701)) (node (lf 9076653869361651925158) (lf 15301640232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 9150611986836148224064) (lf 16711885015) (lf 16711885015)) (node (lf 3260721) (lf 134702925594672) (lf 3260721) (lf 3260721))) (node (node (lf 720662262378037388) (lf 15435874328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 9150593961442522431532) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1035945569153761366) (lf 15369789635) (lf 15369789635)) (node (lf 3162463) (lf 138004682096720) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 1080958476085461003) (lf 7231862344203410636812) (lf 872488965)) (node (lf 56628540153895) (lf 954848888949997596) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104516) (lf 136347495776308) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 1130496974353940492) (lf 811059) (lf 811059))) (node (node (lf 253959) (lf 131948912394251) (lf 738675004505620506) (lf 253959)) (node (lf 11745452199) (lf 102260621656104) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 963872581952913466) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 134702523777060) (lf 3178761) (lf 3178761))) (node (node (lf 14429905043) (lf 12214255640) (lf 130854232637488) (lf 14429905043)) (node (lf 1126004372998078634) (lf 1035922479140732972) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832803997) (lf 117661435084876) (lf 14832803997) (lf 14832803997)) (node (lf 3309887) (lf 134702926594110) (lf 3309887) (lf 3309887))) (node (node (lf 1302683) (lf 10469310492) (lf 1302683) (lf 1302683)) (node (lf 46734412128323) (lf 1008906378532012084) (lf 46734412128323) (lf 46734412128323)) (node (lf 65428391780423) (lf 16107044954) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359079) (lf 5903651732698609958920) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 102260621656075) (lf 828747003763834900) (lf 11074183301)) (node (lf 26940786663433) (lf 8412724189696705167388) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 918834385582129206) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 1103472078591655956) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1008892084880637976) (lf 828753601639006240) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 954875276826345512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967054551) (lf 136351925076026) (lf 14967054551) (lf 14967054551)) (node (lf 3326223) (lf 137999849750566) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 963882476215304216) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 8265105231896812109908) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195211) (lf 1130514569895690302) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919820304) (lf 864776894657495068) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295801989) (lf 1116994970222805044) (lf 14295801989) (lf 14295801989)) (node (lf 16175128805) (lf 136354743648356) (lf 16175128805) (lf 16175128805)) (node (lf 3457393) (lf 738665111048454152) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 954875276826345483) (lf 7231862348601457147924) (lf 106507)) (node (lf 837764100167843978) (lf 837764092583575592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1071978770998051014) (lf 8486511180285328752694) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781975) (lf 1103503964429336596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 94561490010136) (lf 101166076002340) (lf 1812111379)) (node (lf 3557187605) (lf 14227767336) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348761) (lf 8855401031261475225664) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326241) (lf 1130525563401519142) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 1026938369496236056) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 9150449846254446313516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709958095064) (lf 1035944469642133588) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473749) (lf 1130514570432561222) (lf 3473749) (lf 3473749))) (node (node (lf 2885984291) (lf 7896026204447548293148) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442498) (lf 1080976068271767604) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177933) (lf 1130493675550572552) (lf 16175177933) (lf 16175177933)) (node (lf 3416479) (lf 8781623031379431981064) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 112155286634507) (lf 7453178237092054122508) (lf 1138821)) (node (lf 55528894275589) (lf 864776896402423836) (lf 55528894275589) (lf 55528894275589)) (node (lf 113813212455107) (lf 1026943867054456884) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317645164718) (lf 1103503963624030216) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552835717) (lf 737291) (lf 7453367392674450538516) (lf 112711552835717)) (node (lf 129753983254668) (lf 136347495333928) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430134419) (lf 105565599039546) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 134702523744288) (lf 3162371) (lf 3162371))) (node (node (lf 83417800140907063963435012) (lf 126450682724376) (lf 882796791798988838) (lf 83417800140907063963435012)) (node (lf 16644513974) (lf 868392) (lf 16644513974) (lf 16644513974)) (node (lf 16711950553) (lf 1080969471202246720) (lf 16711950553) (lf 16711950553)) (node (lf 3391797) (lf 134703462531120) (lf 3391797) (lf 3391797))) (node (node (lf 990879889489035404) (lf 774704900767809564) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6644359235) (lf 8855464070661142249516) (lf 6644359235) (lf 6644359235)) (node (lf 1035953273856082082) (lf 131955757547606) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342687) (lf 5460866824533992112136) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 116553870114827) (lf 828753600296828940) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 954848890023739420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 16643981364) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 1130507969470382092) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 16107044871) (lf 7969732114849716273178) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1080966172666970152) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 1080966172667232314) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 1103490771363348516) (lf 3293449) (lf 3293449))) (node (node (lf 14362787986) (lf 1008908577555300376) (lf 972885284000301124) (lf 14362787986)) (node (lf 9224227823600260169882) (lf 11543150636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034719) (lf 13690945612) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178821) (lf 138001998348358) (lf 3178821) (lf 3178821))) (node (node (lf 1826975) (lf 7084324429206577840156) (lf 1826975) (lf 1826975)) (node (lf 46734412128261) (lf 1080963973643681844) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911075) (lf 125359358771296) (lf 16040911075) (lf 16040911075)) (node (lf 3359083) (lf 7231817306008113594376) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 102263910383674) (lf 7969687075554907602964) (lf 73735)) (node (lf 58827831877675) (lf 123155772080156) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 8855355989767643299894) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1103475377126588436) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 1080949679992307736) (lf 8191102054232423186464) (lf 5435957261)) (node (lf 91882494649641645356941328) (lf 1026932871938015272) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609976631495) (lf 112163071557696) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408153) (lf 1130507971215212582) (lf 3408153) (lf 3408153))) (node (node (lf 85231410240267290920763402) (lf 1117004865827602456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 8486340038001930223660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122609909481630) (lf 1035944469373599828) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391821) (lf 1130522266477199422) (lf 3391821) (lf 3391821))) (node (node (lf 123708011454623) (lf 85767947190300) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 963875879145439284) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081637) (lf 16107044970) (lf 16712081637) (lf 16712081637)) (node (lf 3424627) (lf 828755799051681800) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 112157300195339) (lf 7969732111551181389844) (lf 1155211)) (node (lf 3288703019) (lf 94564040146984) (lf 3288703019) (lf 3288703019)) (node (lf 12396716465226540220432) (lf 123157516910646) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2039929) (lf 1130493676758532122) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 963864884028997656) (lf 972878685588357156) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 117654858416168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865689) (lf 105560230543424) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211559) (lf 138000118186026) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 14362001432) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 112161729380396) (lf 4362592305) (lf 4362592305)) (node (lf 123709823844512) (lf 1117009263874359380) (lf 123709823844512) (lf 123709823844512)) (node (lf 3408215) (lf 1130525565549002822) (lf 3408215) (lf 3408215))) (node (node (lf 12013838499) (lf 8486322014807327686684) (lf 12013838499) (lf 12013838499)) (node (lf 1777863) (lf 116554273030196) (lf 1777863) (lf 1777863)) (node (lf 15906480301) (lf 1130496974085505032) (lf 15906480301) (lf 15906480301)) (node (lf 105557411430407) (lf 6124985642184786214924) (lf 105557411430407) (lf 105557411430407)))))) (node (node (node (node (node (lf 155653) (lf 131948911722507) (lf 7231790286609372577804) (lf 155653)) (node (lf 12013887651) (lf 7527109337371195686940) (lf 12013887651) (lf 12013887651)) (node (lf 1613961) (lf 1080980466318344244) (lf 1613961) (lf 1613961)) (node (lf 62129856929839) (lf 1103486371437723656) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 42334217805837) (lf 1026937269984591883) (lf 7305658332095684329492) (lf 42334217805837)) (node (lf 26941055082509) (lf 11543085096) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 12214681654) (lf 6107603027) (lf 6107603027)) (node (lf 25233924184) (lf 1130507970409906202) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161240211) (lf 1116987273641295896) (lf 828755801064947750) (lf 14161240211)) (node (lf 105015777091751) (lf 737320) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987498008) (lf 8486511185782886891584) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162411) (lf 1130514568553513002) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 1080987063388209176) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 8265105209906579554348) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806307) (lf 1117010363385856086) (lf 6778806307) (lf 6778806307)) (node (lf 3227993) (lf 1130525565817438282) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 327691) (lf 828750301761896460) (lf 1335435)) (node (lf 94569074278532) (lf 8855301932278463594524) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163810721930) (lf 1035953265466703924) (lf 112163810721930) (lf 112163810721930)) (node (lf 202317723713584) (lf 1130484879725854732) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7527046286980976582794) (lf 125351439925259) (lf 6125039693076896153626) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 1008906378532012072) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 112162668904506) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260675) (lf 1130525562998865952) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 918834384642424856) (lf 101166478655530) (lf 954848892909928580)) (node (lf 3959775259) (lf 864785690750517292) (lf 3959775259) (lf 3959775259)) (node (lf 1558297154224275482) (lf 136352327729216) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408183) (lf 16844980272) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 963856087935942684) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 11543593004) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 15033172058) (lf 195719848296484) (lf 195719848296484)) (node (lf 3514795) (lf 7231754255613330292744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 425991) (lf 882806691430170636) (lf 9463472261)) (node (lf 100067236438178) (lf 8486466129995403804700) (lf 100067236438178) (lf 100067236438178)) (node (lf 1062970472097464516) (lf 8265006136212335362102) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023651) (lf 134699570298892) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 85765396856856) (lf 6125057710773940551712) (lf 1302667)) (node (lf 62125695688745) (lf 105559156588584) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641470535) (lf 125356808634426) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293453) (lf 1103503965503078436) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 1026926274868150296) (lf 1071967774337515594) (lf 48929945329673)) (node (lf 532533) (lf 7896026213243641315372) (lf 532533) (lf 532533)) (node (lf 105784551419033653416149022) (lf 1035940071595622476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162439) (lf 134705074077790) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777241) (lf 8486276978811053899804) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543875) (lf 963872580610506804) (lf 15369543875) (lf 15369543875)) (node (lf 16040911015) (lf 15033253984) (lf 16040911015) (lf 16040911015)) (node (lf 3162479) (lf 7231844327605877866504) (lf 3162479) (lf 3162479)))) (node (node (node (lf 22541666230281) (lf 1008911876090232843) (lf 7305631310497920057364) (lf 22541666230281)) (node (lf 96218878664867) (lf 8855473069064303984668) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 8855392018564662329398) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 138001058529300) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 105557411561496) (lf 101165807829024) (lf 5436088337)) (node (lf 3691405347) (lf 963886874261880872) (lf 3691405347) (lf 3691405347)) (node (lf 16577716439) (lf 8855392024062220468288) (lf 16577716439) (lf 16577716439)) (node (lf 3277083) (lf 1103492970520854566) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 1026937269984591896) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 7822284272944942678060) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287299617) (lf 1008922871877861460) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211601) (lf 134703328395332) (lf 3211601) (lf 3211601))) (node (node (lf 864779649745649808) (lf 1080949679992504348) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027664488512300269574) (lf 105560230330420) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076604459) (lf 1103463281693196296) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 101164197216264) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 1026906483658555403) (lf 7969660049559096819724) (lf 155659)) (node (lf 29139809902627) (lf 8486340029205837201436) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829979623499) (lf 1026938369496236084) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143666798638) (lf 1130512367248523272) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81000834017453136398098442) (lf 117653784674315) (lf 972858889278455828) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 116553870114856) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151171) (lf 864793389076840506) (lf 5839151171) (lf 5839151171)) (node (lf 2056379) (lf 137999044706330) (lf 2056379) (lf 2056379))) (node (node (lf 46732801122323) (lf 105557411659800) (lf 882806693175001126) (lf 46732801122323)) (node (lf 12282388647) (lf 15033172008) (lf 12282388647) (lf 12282388647)) (node (lf 136903762043093) (lf 8486529200181396406336) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178801) (lf 1130534359763107882) (lf 3178801) (lf 3178801))) (node (node (lf 88521223348365) (lf 15301640216) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953567392) (lf 117659287601196) (lf 12953567392) (lf 12953567392)) (node (lf 7181459523) (lf 9150593984532266614870) (lf 7181459523) (lf 7181459523)) (node (lf 3440987) (lf 134705073340496) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 94564040146955) (lf 720652911562194956) (lf 1597603)) (node (lf 1026915284114751620) (lf 8486421093999130017820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1080990361923141684) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 1130493675819008012) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 126450951569415) (lf 720660608143589402) (lf 647185)) (node (lf 4228243495) (lf 918836583665713192) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 963872580879171642) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 1130496975964553252) (lf 3482023) (lf 3482023))) (node (node (lf 116558702747780) (lf 1035927976698888216) (lf 111063023042608) (lf 116558702747780)) (node (lf 105015911276699) (lf 94564040212524) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 954875278302806092) (lf 15101305037) (lf 15101305037)) (node (lf 3162431) (lf 138003608223792) (lf 3162431) (lf 3162431))) (node (node (lf 1319071) (lf 85769020833820) (lf 1319071) (lf 1319071)) (node (lf 15235375299) (lf 864791188308672564) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 15435874394) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 6124985639985762959368) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 12214255623) (lf 8191264172823892541452) (lf 10000375941)) (node (lf 1035927981531652258) (lf 85769021243420) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854107422429315212) (lf 8855301946572114755638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 954848888546885656) (lf 738678305187987488) (lf 1695903)) (node (lf 62126769446957) (lf 105560230330408) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104419557713788998) (lf 1080966172667363386) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244303) (lf 1103475378334548006) (lf 3244303) (lf 3244303))) (node (node (lf 10330573015638421438472) (lf 1116998268757737496) (lf 972885277557784644) (lf 10330573015638421438472)) (node (lf 434205) (lf 8855256905078282829868) (lf 434205) (lf 434205)) (node (lf 123710025162959) (lf 131955086458956) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293511) (lf 1130511271360757822) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293657) (lf 94568469331996) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369609413) (lf 1035930175722176564) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941351) (lf 15301689444) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342703) (lf 7231862342004387381256) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740061028098951421958) (lf 12885426183) (lf 738671705970737172) (lf 9740061028098951421958)) (node (lf 6862972516324592599178) (lf 131951865233436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 1008906378532306998) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 1130514567077117972) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 7113867288) (lf 828753601907441700) (lf 10805715081)) (node (lf 12550824099) (lf 1035944469373550632) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 8412679173491640680512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 1103500667102363686) (lf 3211553) (lf 3211553))) (node (node (lf 837755303000948874) (lf 14227767320) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911309471) (lf 8412580083304722071596) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025212065) (lf 8855464092651374805076) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375445) (lf 1130525565414785092) (lf 3375445) (lf 3375445))) (node (node (lf 1008911880453062800) (lf 7084369465202851627036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14430036163) (lf 963882476215304244) (lf 14430036163) (lf 14430036163)) (node (lf 1630363545428901930) (lf 1103469878763061256) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539321) (lf 7453367386077380771848) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 94560953106443) (lf 828747003226963980) (lf 548883)) (node (lf 55528357437477) (lf 102265050841116) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 126450683035700) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235950) (lf 137997836746760) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552868493) (lf 131948912263179) (lf 972878684514615316) (lf 112711552868493)) (node (lf 129753983303844) (lf 126450682724392) (lf 129753983303844) (lf 129753983303844)) (node (lf 14295916739) (lf 864793390150582330) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 1130494776672829472) (lf 2007261) (lf 2007261))) (node (node (lf 46732801155093) (lf 6040223768) (lf 972878685722574886) (lf 46732801155093)) (node (lf 136902151184567) (lf 126450951569448) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 125357211287616) (lf 15101272277) (lf 15101272277)) (node (lf 3309873) (lf 138001460478000) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489084564) (lf 868376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 123156845821996) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 126458199326806) (lf 15369789603) (lf 15369789603)) (node (lf 3277151) (lf 1103503968992739416) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 11543085063) (lf 7453223273088327909388) (lf 1409359877)) (node (lf 56628540203047) (lf 8265096193911231774748) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 868404) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 679987) (lf 134699570036748) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 868359) (lf 7231862351899992031258) (lf 385055)) (node (lf 12819226795) (lf 1008908577555300392) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 117660227125306) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 1103486373316771876) (lf 3211529) (lf 3211529))) (node (node (lf 14429905055) (lf 864793387331960856) (lf 104465953325118) (lf 14429905055)) (node (lf 1126004372998078618) (lf 94565113954348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832738461) (lf 1035940071327088716) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 138001461477438) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 774704901304713244) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 1026920777309929524) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 16643981402) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408231) (lf 6051225685288554807304) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 1026922976333217803) (lf 7231817312605183361044) (lf 13221666949)) (node (lf 26940786647049) (lf 8486511165991677591580) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 8265060179407863906358) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1130493676355878932) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 1026906483658555416) (lf 7231871362397781671968) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 963882476215304232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 8265060184905422045248) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 134702523793446) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 1008918473160097816) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 837764094731173932) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340830) (lf 8486466160781729382484) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244363) (lf 134702925742142) (lf 3244363) (lf 3244363))) (node (node (lf 87046201075363972919787536) (lf 918820090991247388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369543813) (lf 12482723892) (lf 15369543813) (lf 15369543813)) (node (lf 1892581) (lf 1080990361923174502) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 7969732104954111623176) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 112156226453515) (lf 7305649324896429572116) (lf 221195)) (node (lf 837765199679471754) (lf 864785690750451752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192781) (lf 1008906379203444790) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 1103512760522489876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220755) (lf 819749693805658136) (lf 972867685371478052) (lf 1220755)) (node (lf 3557072917) (lf 117653784674344) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882073) (lf 117660629778496) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195173) (lf 1103512761730449446) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 1035945568885194776) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 105564659515436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764448) (lf 8855473099850629562452) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490133) (lf 134703462613062) (lf 3490133) (lf 3490133))) (node (node (lf 2886000675) (lf 819740900128636956) (lf 2886000675) (lf 2886000675)) (node (lf 14564253893) (lf 1117004865827602484) (lf 14564253893) (lf 14564253893)) (node (lf 16175177901) (lf 1103473177297993736) (lf 16175177901) (lf 16175177901)) (node (lf 3383707) (lf 5682263784414951669772) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 123151745089547) (lf 693631313797922828) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 8265006121918684200988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113263389532354) (lf 1035951066443415604) (lf 113263389532354) (lf 113263389532354)) (node (lf 131407076245678) (lf 1130525561388253192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552966797) (lf 1138778) (lf 882786896194338836) (lf 112711552966797)) (node (lf 1433647) (lf 426024) (lf 1433647) (lf 1433647)) (node (lf 963886882651390098) (lf 7896125300132025040954) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3187075) (lf 1130507970812559392) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 131948911951896) (lf 7969876236634862157862) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 16107044904) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 1116998268758081600) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3473717) (lf 138001997414448) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 85765396955164) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 136353804124246) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 5903588682303826657288) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 117657073008692) (lf 7969741114352389636108) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 8855392004271011168284) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849485) (lf 7084387493895012302902) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 1103490769752735756) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 16107044875) (lf 828753601236353050) (lf 1187979)) (node (lf 16040583343) (lf 12482723880) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 1116994970223067194) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 1130514568150859812) (lf 3326217) (lf 3326217))) (node (node (lf 14362787998) (lf 12482723864) (lf 108863999836230) (lf 14362787998)) (node (lf 532539) (lf 6863008545114027376684) (lf 532539) (lf 532539)) (node (lf 53332690001999) (lf 8412724216084984234060) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195205) (lf 138002266783818) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 11953868503918561476612) (lf 12214255668) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504007367) (lf 1035951066711900256) (lf 15504007367) (lf 15504007367)) (node (lf 3391851) (lf 6051252706886319079432) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 1080966172666970119) (lf 6051252713483388846100) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8486529180390187106332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 112162400469046) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 1130496974890811412) (lf 2007253) (lf 2007253))) (node (node (lf 2214731785) (lf 1116978477548142616) (lf 101165807566880) (lf 2214731785)) (node (lf 1466419) (lf 1035940071326973992) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 8265096213702441074752) (lf 14967038163) (lf 14967038163)) (node (lf 3490073) (lf 1103489671985922086) (lf 3490073) (lf 3490073))) (node (node (lf 85232590831888008332066826) (lf 13690830872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935570990) (lf 837764095804915756) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1843297) (lf 1117009263874228308) (lf 1843297) (lf 1843297)) (node (lf 3440973) (lf 1130525565012131902) (lf 3440973) (lf 3440973))) (node (node (lf 106113677893777) (lf 1008892084880834588) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 105559156588596) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974501) (lf 16643981418) (lf 1974501) (lf 1974501)) (node (lf 3506547) (lf 7453250292487068925960) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1269899) (lf 1117004865827602439) (lf 8191093040436098662420) (lf 1269899)) (node (lf 26941055131661) (lf 1035922479140667432) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 8855464076158700388406) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 206716307161176) (lf 1130494776270176282) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269907) (lf 1008900880973791256) (lf 999900283352629284) (lf 1269907)) (node (lf 1396180759832092722) (lf 14362001448) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 66526963769369) (lf 1080969471202115648) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 138001058709546) (lf 3227943) (lf 3227943))) (node (node (lf 2214830101) (lf 737304) (lf 2214830101) (lf 2214830101)) (node (lf 4362592289) (lf 8412670155297269645356) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 14227947604) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 1103512763877933126) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 819740901202378780) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 1008922871206674484) (lf 14564253833) (lf 14564253833)) (node (lf 1080994217999302828) (lf 134699301601288) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 112155286503435) (lf 6272559594774731063308) (lf 112155286503435) (lf 112155286503435)))))) (node (node (node (node (node (lf 286725) (lf 196619) (lf 7305577262904345001996) (lf 286725)) (node (lf 15235113123) (lf 7822257242551085383708) (lf 15235113123) (lf 15235113123)) (node (lf 1777801) (lf 1117009263874179124) (lf 1777801) (lf 1777801)) (node (lf 62129856897071) (lf 1130507969201946632) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 80999653353768227677749252) (lf 116555346771979) (lf 747678907372978196) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 102258474123304) (lf 3288702989) (lf 3288702989)) (node (lf 5704933443) (lf 131953610063926) (lf 5704933443) (lf 5704933443)) (node (lf 16712130745) (lf 1130511268944838682) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 11543085080) (lf 101166210220070) (lf 1220629)) (node (lf 12819308727) (lf 1026943867054456872) (lf 12819308727) (lf 12819308727)) (node (lf 12691900407449987481624) (lf 1008911876761583680) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3195179) (lf 138000118448170) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682651) (lf 1117015860944044056) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115624272032) (lf 8412679162496524402732) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181492323) (lf 14362034262) (lf 7181492323) (lf 7181492323)) (node (lf 3277145) (lf 1103512764146368586) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 864785690750451719) (lf 7231844329804901122060) (lf 1597579)) (node (lf 125355869642914) (lf 9150449837458353291292) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263322349706) (lf 1080989262411497524) (lf 113263322349706) (lf 113263322349706)) (node (lf 202317723467824) (lf 1130488178260787212) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7527046286980775231620) (lf 1080989262411497483) (lf 828750302701420570) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1035927976698888232) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 7896161328929044070458) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 1130534359092019232) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747794) (lf 100061598367768) (lf 909820588183650346) (lf 116558702747794)) (node (lf 34638576115755) (lf 918828887084269612) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154224209946) (lf 8265096220299510841420) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473719) (lf 134704670638128) (lf 3473719) (lf 3473719))) (node (node (lf 6375596059) (lf 1008892084880736284) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 131952938975276) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 15301640282) (lf 15369789605) (lf 15369789605)) (node (lf 3375461) (lf 7453115184498247565320) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 425995) (lf 909828289194442764) (lf 10000343173)) (node (lf 126455515504802) (lf 963856089278496796) (lf 126455515504802) (lf 126455515504802)) (node (lf 990904631520952460) (lf 8412580088802280210486) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 137998105182220) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 819740897712504856) (lf 738678303040503840) (lf 1433739)) (node (lf 62126769446959) (lf 1008911876090232872) (lf 62126769446959) (lf 62126769446959)) (node (lf 65427317907527) (lf 1035930175990972474) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326221) (lf 1130525563267301412) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233353) (lf 1035933474257109016) (lf 118759604551760) (lf 48930482233353)) (node (lf 532525) (lf 8264961094718503436332) (lf 532525) (lf 532525)) (node (lf 12913153249393756454942) (lf 126457528238156) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 138003608961118) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 774704904928591900) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 102260621656116) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781959) (lf 131956428636256) (lf 16577781959) (lf 16577781959)) (node (lf 3244399) (lf 7453205256490795139080) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79790579942186610048679940) (lf 1026926274868150283) (lf 720657309608706068) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 126454307012636) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 9150539923744552026166) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 1103486372243030036) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 116553870016536) (lf 972878685319921696) (lf 5436219409)) (node (lf 12550856883) (lf 116554273030184) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 9150539929242110165056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293467) (lf 1130514568285077542) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 1035944469373550616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 7896071249239915102252) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 8855446078252865290324) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244369) (lf 138001863278660) (lf 3244369) (lf 3244369))) (node (node (lf 1008894837821505680) (lf 1116978477548339228) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 1080969471201902644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 1130484879457419272) (lf 58830516477995) (lf 58830516477995)) (node (lf 3449251) (lf 972878683709308936) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 85769020735495) (lf 8191020978444014092300) (lf 286731)) (node (lf 55528088969251) (lf 837755299711893532) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979639883) (lf 1035945568885194804) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503521126143398363182) (lf 1103492968507588616) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95117487743109) (lf 117654858416139) (lf 882806691967041556) (lf 95117487743109)) (node (lf 130303739125901) (lf 117653515960360) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151123) (lf 8265006138411358617658) (lf 5839151123) (lf 5839151123)) (node (lf 2056429) (lf 1130525562596212762) (lf 2056429) (lf 2056429))) (node (node (lf 29139004497941) (lf 112155286732824) (lf 891813892429758502) (lf 29139004497941)) (node (lf 12819292327) (lf 1035953265466703912) (lf 12819292327) (lf 12819292327)) (node (lf 15101272279) (lf 1026926275271098432) (lf 15101272279) (lf 15101272279)) (node (lf 3211569) (lf 16443179056) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 126450951569432) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953518240) (lf 1116987273641672748) (lf 12953518240) (lf 12953518240)) (node (lf 7181459491) (lf 123159664394326) (lf 7181459491) (lf 7181459491)) (node (lf 3473755) (lf 138003608223824) (lf 3473755) (lf 3473755)))) (node (node (node (lf 873787397950750852) (lf 1026915279751708683) (lf 7969714092754625363980) (lf 873787397950750852)) (node (lf 125355869642884) (lf 918820093004709916) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 15435874356) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1103473177566429196) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 15435874311) (lf 7969714100451206758426) (lf 385035)) (node (lf 7449468967) (lf 954865381221548072) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 8265105217603160948794) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 134701180649508) (lf 3514795) (lf 3514795))) (node (node (lf 12282224787) (lf 100062672109592) (lf 12348686384) (lf 12282224787)) (node (lf 105015911211163) (lf 1008900880973856812) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 9150539935839179931724) (lf 15101304989) (lf 15101304989)) (node (lf 3211583) (lf 134706147213360) (lf 3211583) (lf 3211583))) (node (node (lf 12819112095) (lf 1080949679992406044) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 918834384642424884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 131948912394330) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 666607514862911496) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 12214255627) (lf 6051225691885624573972) (lf 11074117765)) (node (lf 26940786663461) (lf 1080949679992815644) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097415308) (lf 105565330604086) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056371) (lf 1130488178797658132) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 963856087935844376) (lf 7969732118148251156512) (lf 1695919)) (node (lf 62126769446953) (lf 1080969471201902632) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 12483117114) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 1130496976098770982) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 12885426200) (lf 1269787) (lf 1269787)) (node (lf 368669) (lf 100067101294636) (lf 368669) (lf 368669)) (node (lf 123710025162911) (lf 136353133035596) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342663) (lf 1103490773108179006) (lf 3342663) (lf 3342663))) (node (node (lf 87045020344130017658339344) (lf 819740897712701468) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13758931077) (lf 102261695397940) (lf 13758931077) (lf 13758931077)) (node (lf 131407143297191) (lf 9150666049822886068324) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 7305649318299359805448) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9664798852) (lf 12885426187) (lf 828752501322055700) (lf 9664798852)) (node (lf 783720904639398026) (lf 136349911810076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 12214550582) (lf 16040714439) (lf 16040714439)) (node (lf 16712130775) (lf 134700107169812) (lf 16712130775) (lf 16712130775))) (node (node (lf 87970662154376) (lf 131948911853592) (lf 7969741127546529169444) (lf 87970662154376)) (node (lf 12550824083) (lf 116555346772008) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 8486466149786613104704) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244321) (lf 1130522264866586662) (lf 3244321) (lf 3244321))) (node (node (lf 837756402512576650) (lf 117653784674328) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299327662) (lf 864785693569187884) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025179297) (lf 9150611997831264501844) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391829) (lf 1103512763743715396) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 14430101703) (lf 1008918473160097844) (lf 14430101703) (lf 14430101703)) (node (lf 1630361895557480490) (lf 1130491476527284232) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 882780299124572168) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 105557411561479) (lf 7231817308207136849932) (lf 548899)) (node (lf 55528894308389) (lf 7822284264148849655836) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 136347495645236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 1103500665089097736) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293049477) (lf 131950724382810) (lf 999900282278887444) (lf 95118293049477)) (node (lf 129753983303820) (lf 7113965608) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916691) (lf 8855301948771138011194) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 1130496975696117792) (lf 1941725) (lf 1941725))) (node (node (lf 46732801187861) (lf 123151745187864) (lf 999900283486847014) (lf 46732801187861)) (node (lf 12886417590) (lf 15435874344) (lf 12886417590) (lf 12886417590)) (node (lf 136904298930389) (lf 1035933474525855808) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326257) (lf 134703328297008) (lf 3326257) (lf 3326257))) (node (node (lf 990879889489084556) (lf 16107044888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033746499) (lf 8486529189186280128556) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 14362165334) (lf 15504007363) (lf 15504007363)) (node (lf 3293535) (lf 1103512765085892696) (lf 3293535) (lf 3293535)))) (node (node (node (lf 2483101701) (lf 11543085067) (lf 738667310071709708) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 8412670146501176623132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495237412451287052) (lf 1117024657037197364) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1666396739890462770) (lf 137998104920076) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 868363) (lf 7453223280784909303834) (lf 647199)) (node (lf 16040452267) (lf 1035930175722176552) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 1008908577555562554) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 1130507971080994852) (lf 3227913) (lf 3227913))) (node (node (lf 12215107730) (lf 954865381221548056) (lf 909834889216999492) (lf 12215107730)) (node (lf 1126004372998013082) (lf 1080958476085526572) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 112157300310092) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 134703329247300) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 1035927976698888244) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219142) (lf 8855464099248444571744) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424615) (lf 6125012661583527231496) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221798021) (lf 1035930175722176519) (lf 7305604288900155785236) (lf 13221798021)) (node (lf 1333091880732508196) (lf 1008892085552283676) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6376005711) (lf 8412634131997808754742) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 1103473178103300116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 1035913683047514136) (lf 7453232291282698944544) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 112156226453544) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564384967) (lf 8486421113790339317824) (lf 14564384967) (lf 14564384967)) (node (lf 3227925) (lf 138001058676774) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 1026932871938015256) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 8264979109117012951084) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160269275294) (lf 9150548947436481200212) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342667) (lf 138001460625470) (lf 3342667) (lf 3342667))) (node (node (lf 106113677910173) (lf 954848888547082268) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 918839882200645684) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974503) (lf 15435907174) (lf 1974503) (lf 1974503)) (node (lf 3359091) (lf 828753600028393480) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 1026932871938015243) (lf 7453223277486374420500) (lf 352267)) (node (lf 1417261) (lf 954857684640038952) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 8855446061760190873654) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577650871) (lf 1130534358286712852) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 864785690750451736) (lf 882806693040783396) (lf 10403094675)) (node (lf 1387137825643986964) (lf 1026938369496236072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 1008911876090445888) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309861) (lf 1130534359494672422) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 117654858416152) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 918828888023990316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709958095008) (lf 126458065109076) (lf 123709958095008) (lf 123709958095008)) (node (lf 3539285) (lf 138001997496390) (lf 3539285) (lf 3539285))) (node (node (lf 11208532131) (lf 8264961085922410414108) (lf 11208532131) (lf 11208532131)) (node (lf 1630405) (lf 13690830900) (lf 1630405) (lf 1630405)) (node (lf 15906676941) (lf 1130494775062216712) (lf 15906676941) (lf 15906676941)) (node (lf 85763786211339) (lf 5903624713299868942348) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 1335429) (lf 125351036780555) (lf 7969687071156861091852) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 8412580074508629049372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927853687049044106) (lf 1080987063388209204) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974385) (lf 1103512759717183496) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 1026943867054456843) (lf 909808493958610964) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 864791188308672552) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 918836584605384762) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 1130512368859136032) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 136347495333912) (lf 7969885243834116915238) (lf 117108525670547)) (node (lf 16644571321) (lf 16643981352) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 12885770304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 134703730999344) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 837755296490520604) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 125355869110316) (lf 13624713411) (lf 13624713411)) (node (lf 195719848542276) (lf 1035951066443415642) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408225) (lf 6051162634893771505672) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 6040223755) (lf 7453250294686092181516) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 102266795671606) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 1130512367516958732) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 16643981323) (lf 7231871359099246788634) (lf 1302673)) (node (lf 1071961176664260774) (lf 918839882200645672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 12482986042) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 134701180911652) (lf 3178765) (lf 3178765))) (node (node (lf 117659959279762) (lf 963875879145439256) (lf 1071965575314260038) (lf 117659959279762)) (node (lf 483381) (lf 7084369473998944649260) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 123158993305676) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227973) (lf 16443179088) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 7822194192156302082076) (lf 1318945) (lf 1318945)) (node (lf 11953940561512599404548) (lf 864793387331960884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007335) (lf 8855473106447699329120) (lf 15504007335) (lf 15504007335)) (node (lf 3441003) (lf 6125039683181291503624) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 12482723851) (lf 6125039689778361270292) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1026906484061798428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 8412670160794827784246) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 134700106907668) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 10469212184) (lf 882806692772347936) (lf 3288473609)) (node (lf 3691421747) (lf 112157300195368) (lf 3691421747) (lf 3691421747)) (node (lf 14430134471) (lf 8412670166292385923136) (lf 14430134471) (lf 14430134471)) (node (lf 3522841) (lf 1130511269750145062) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897477251082) (lf 963886874261880856) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 8855274919476792344620) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018385) (lf 14227816532) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457357) (lf 1130534361105285182) (lf 3457357) (lf 3457357))) (node (node (lf 123705863938193) (lf 1026906483658752028) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 1008911876090232884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040037) (lf 136355548954736) (lf 2040037) (lf 2040037)) (node (lf 3252619) (lf 101164196954120) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1400971) (lf 13691347020) (lf 747678905225494548) (lf 1400971)) (node (lf 3020251173) (lf 94565113888808) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078771728) (lf 125356540198966) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 25233924214) (lf 1130496975293464602) (lf 25233924214) (lf 25233924214))) (node (node (lf 1466515) (lf 1026915279751708696) (lf 7969876235535350530084) (lf 1466515)) (node (lf 1396180759362289702) (lf 123151745499176) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12691900407449987498068) (lf 1116998268757950528) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3309863) (lf 1130507971483648042) (lf 3309863) (lf 3309863))) (node (node (lf 2214830093) (lf 1026943867054456856) (lf 2214830093) (lf 2214830093)) (node (lf 35738356162593) (lf 8855392013067104190508) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 9150666041026793046100) (lf 6913040483) (lf 6913040483)) (node (lf 3490135) (lf 1130534361642156102) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 8855256896282189807644) (lf 11476983971) (lf 11476983971)) (node (lf 1630345) (lf 1026937269984591924) (lf 1630345) (lf 1630345)) (node (lf 1957999) (lf 137997836484616) (lf 1957999) (lf 1957999)) (node (lf 116553869885451) (lf 666609713886167052) (lf 116553869885451) (lf 116553869885451)))))))
set_option maxRecDepth 524288 in
private def p37534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156a932cea523fa3d1a931c1f50471498678e925f8b6a49761cb83eaa4b716d41f35259a3a60ad40148274a4af0174346823723ee07bc77d82b504e94956271855aa4a7117c23192519e42466478e524da3323dea8f1d1e30d1a49341c7830f06dd493e74491991d15493615c868d035e4732925cb1904b62aea921c0e708b2490a920d2410175491692284591c291c3e04382d30d821fc43875249808e01ba8f1c2b90d1a0c148f152478fbe1b3291bc1f7246d4916152922b1c2a490e05d862124831b4416b87158d4e1c5291ec00907cd48ce03a80771cfd48ae07380df1c2947a603d818d23d147be05d91ef0d651b963e486e4a3b31a3405f80eb23b1475e346825b15790dc6347868d23ae48cc03d8371241a0ae414a81ff04e948361b88ecb246648ac77b920d04a248f2906c3711d963bdc0f8805d23ae09dc347868d241a02ac05a819d1e620a5415a837706e648fe17c8379247548369068f30a47b480c710520d86e23b2c77b81f1246601ec8eb82770d1e1a3414a82b504ea00a49098e9100ea483490480e31d4e48647a4520f89ce04e2906c2b5246601ec915845123ce03440de8f98a4130a8402e868d017647d436683790d460dbc37e82f9046d0dc60dc868d06e247e615c91cd861e0dda1b8d20902e248ac7a483711d4e0e140f24371a466475c798828b1e1a3bdc02e91cd053e01dc13b868d23f20dc41b7837923da3e4a905d20b0df147369198f31009e48ac8e68ef704a648328e6c2b903ee4734122520986e2483c753868d24120dba91bc5d50455483e907923d1c41483e91b82b91dee3cc4346837106de0de4907523da466013c915806ea4770b4c8c88236a4731fbc37c5237837e1a341b99217071d48d63f886e0a467475c918c68f0d1a0a5c14d807f056a48b2915d1d70d1e1a3405e80c124560a5c917c29b245b07e413a522ba3ae1a3405f80c106e63cc41bc91e1018602f413b809501d603a42118f931d4e0e3c7108f8923f20c1402d80791dee0a8412991eca2e310a48cc843b1efe3dc47c9805f08aa0e4c9138f9908d2155c2ad855d098245c2914c7ef0e89489e22a805f034e02ec36486cd0d3a1a8c3b1874908f214e41f252258176488e37092218fe21b2a8ebd1d71e91487e37581d0a43b038c90e51db8d1a476a90ec1cf0176486e8f786ea82d701f40b551eba3d605d403d8e4ca4331a340d7838506e5475e8eb921783721a341838376a42b03a40375213836a474a8ebd1d7045e3c3434680c1018e032c15c8ef71e6209e413e8ecb1c9a013c04f8171060e0dbc1bc83851d4e4834907d20f028239dc908c0f5026d483e12980e323f201740e786ef0d461adc036520d80de3882905c7ef0d651bb637686d58fe21b528ebcf491e6206e454291d70d1a089c765824f1dee482c1828376a4172a148eb82b91dee3cc412782271d9548261c28f48a40f1fd43eb422f8d1a01fc11751878102461a902c6a70dfd480e022806e8f7b1fcc3de5201860e04da8ffc6ff01761a9c368422f856a09c2113c227003e08ba8fec68d060e0e141b751fb8d1a05ba8fcc19d0d1a067c748816f80fa05ba059c0b5016647de0fa823682df03f40b751f585a647ce05d91f18e1a47be3f786c8a3db039c169870d0d3a1b2405d845308aa47928f5c17102e605d473b8e4d23d3013404f51e788c211748f2cf7f23323e228ebc37123c2479415c8ef71e622a1412991d71c4147961b8868d23c706e41bb51d7a3ae01ba8f0c68d23bf02fc0608376a3bb07dc12247d383ee091a356c6ad0fa5476e06091d9871e0dca8ebc68f0c9618ec024804b0b594756348864d0c760f4425b51d38d1a474603e816ea39f11b42ad51cd860a3d221b8c3071e910dbe1b880cb06dd1ca632e83cb0a6212da358c6b10e51472e32e850d0d15472610082030cad024e29a8092a38f129c3ba86810d5f1abc3f551c58fc61c6e3f9871aa38719c432c83150d1547068c4802ea37f1dc425351bd83f2013c11447238fea1c8a8ddc345166146e624284a68fb71f6c31b47718fce1dc236ec6af0db946de3b687898fea1e228dac7890fea1f828d9c1e10af546c63b687798fea1de28d7c68d066a0cdc176826ea35b195c8d5c0290056166a049c1dd0126065a8d4c66b09e6132a31ec64b0c7a45828d3c2b304dd46961de80190e761fbc34d51a38cfa159c3d0c7e50fce1e828d0c4830949467e0fd81f90671467629681e903ce06bc1c4519b81f2048a20fc3a5083d46660408467074a109a8cbc0f50245465609180290455464e16a91918df21fbc38643398d1a0ce28c7c4e30aa51cb63f7872ca31b030c06681e6a31716f42e38656a31307ec0fe8656a30f11a4213518581da06b40f2518388e203428c0c52d089545fe0d8855288fb114c23e517d81da45ee0d681e6a2f303b403747938fde1e4a8bbc0f5024907b6296844e83d307b405f81e8a2eb17ec34c51738d1a333a8b8c3e522df11e48b6c74522d71fbc3b1441f8102119c20f51698d2215ea8b3ce110a3e38722aac1b103ce15b434c45518aaa03342a851658cca13f434051638bf6193431f91618a6a1a628afc2b704e117b620685eca2bb19fc2d0915b8fc61ea63f987a8a2b314b434c5157881a14a28aac66309ea1a02082c10502d1454e24a8497005d45460ff82b30499453e29c848b0a45) (ReplayFast.packedGroup 6 0xbe43608e3701d64c8c98a873302e2044408781e70a2a2f0a360c1a501e601d41a9868d02ee1ccc98a807f03f209cc13a8277056e021c79886c124a64c82399c1a500ea1cca31dc3530d2218ec347864d00a60c7c9408e3701ea06b48cb8129027205c424f8e59052e089c2d5850b096d3966039805300fe07e4112822b005e09dc2ce85ab0722021c78c86c307821cfe3ef873e8d071a4431d868f0c9a396407a86831dde051c74a8ed304aa3aac02981230252063425b85ab044e08ac993c1f9052d1a0e72c8ed723fa3b6c341931985463b4a8fec0f524011a0e98c8e3100e6396476b91fd020e019433d805b01ea1a0c992c38d063d4c5e19483628d0713a40df81ad029204e436f84c109ae134c39c8ee31de61fb423086830176198436983e90e9f1cd43a751fda3fa3b6c0d29316a3fb4afc73e819f23fa3a5298cce591dae19ec18f831b060e4a06026838d1dbf06348cb4e599dae018c032867b00b6396498c814502823bbc74a91fb23fa39f476d8075034a4a04087831f06360de417c8ed304aa0a8c7558edf26463b3c194873386b6056c39987990dcd3b7e73e80751c623b7c77552819cb247ec73e81451dde1a449928e31033205dc9934edf88020fec76f8ee308621154940527fa4fe02ea993ce310d221a3c2008edf089e3bac21889d4a64b39648fd8e7d02823a548fe8edb034a01d40a28eef00ca016c769825505463aac18f831b06f20be49918ecf06520d6c1fd87331dd63b8c3cc845525c14c8e027828b03f20892990c7f1263f1b2c05d5223865202ec911815aa63702ec98d8478a63b02ec23f931ba2d61b2298cc0f3262f47ec73e53159df60ca478a531380fe4bc2988c0f5037204da987c05b01aa021c034930d91da1b0a985c32904b94c2624585390a494c1e29c8dbaa60b1214252530380ee0972618cc31067e3332980d2ef0175346e16482cb1a354bfe19f8ccea5fb1a3c14d52fb8d1a4be619f834519294bc634692f0a5ef011c8bc52f58ed61cd436346c58e161e6436252f3867e283a355c6ab0ed54bc60ff82b304e94bbe3e486cea5db02fc92452eb8e924ba61cb83e4a38f121427d91c68d5f1abc3ba47a18f4215a28b9d2e522e54b9e1278eb6901f203c769478b8fe61e2a972c33f18694b8e2b487a10d011f963f387e4a5c31b4405d52dfa3f63a123b7c7f30edd2a5e55c833f152d4b7613a8efea5b31a3496c52db8c42333296ccc95190a0d5468f52d783c20e3296ac61f0c294b4e9518f52a5a33d4c22f8f5ea59f01f4346827304e200a406591d2a59b00e403551fb836647ea965c0eb23d14b2673f85e51d15476e05f80ed23b54af602492bca2cf459c6f552c7853e0a8476752c588e2155a961c39700314aa6230845d25514b06074927aa57f03dc9094e51867e26e2727ce511c9e38940b98e269c9f05ec0ba8e4e9ca3394473c81771c514af603780c3257718742eb8618a40306e490052098c2a187430f84512481464e15e82a100ba07d490484510c3a18642d7861f2326498a95cc7ef0e094ade3468b63253f0cfc59d436f86e20dbc407469d8d3a4a7c71952b59e0a466478151d783ea48248eb8b1aa56701fc15a868d04e209d413b81ef24114ac60fa85b5047d4abe92391f6a55b1f7c37e520381be03646f151e1849e094c6f9469d850a09f4756436f8d1a06e418391fd06de47841bb8379018e033c15a869d01c6036495092031c511a768fd92330d221a7473f8e97026e007407a806f1cba06546fd817304a6050446052598dde23b63ef86b68d3b47ec34e8e7923f604dc00e802b01ea01bc2138e4f1bd63a2c12981410bca23b234ed1fb0d221a3409b813d003a00ac07a806f084e0654956869d0d661bac95992591bce4ac47365259a55e4962959c68d1bde3a84958c2530bca2ae4580815513594abe0b981410286384470c85e509a6459c5265259a4b237bc0b981cea55b017415286c90df202ec22f8463253a094c931860916354a7670891991c19496602e82532539203e1b882a523c61a34949925903720c1c8fe836f06ee0de406380cf056a3b3c09b91fb1cfa3a540cf92ab0d2200ac07a84271cb2065477381730bca203c52680bb0a3e1b24779869d0aae1bac2ae81d2a4b31a34038807500ee39f476781b524b14aae22f846325533b9c8cc8ee2a54f039c05d52a5819a0dda951d1991eed4a8607180df1bdd4a7e13c8e2ca53b00d4033529b9dce16d47b952998fe21b028f9d1f305a94a5e17c91f6a52b39f474585b523323a22949c0e71dd54a467bb92851f1d4a3e71f92851c914a362d092078c6e481c3d3528b8fe21c1a923d2470df94a260f0838ea50f0174931528588da4952941c15719914a0605d808924ff1b243f786bea4fb0144051527b80f6011404f52798d1a332a93bc691008a011c0cc527588be118c7b9523d8e9e1aae05d86ab0da51a9e37c86ff0d3a1a9c359874d247949ce36680ba9b5748ac152868d246639fc7818f071bf6118c3108dab1992055c351c0bb0d921b3434e86a30d661d2491ed23d00d549c605d83e70d9a49be3ef8748a4db0a2c138526b8dfe1e643a6526980ba017c771526780ee0a94346926708b218846ea8dab1992096c16a870d0d3a1b2437c80bb24c6055c73e52679dd63ddc93184630dfe1a9c3a683e707d20e5c2608f8308d2)) (q (ReplayFast.packedGroup 6 0x179453f4f4986fa032c756c30904891cce954837d019a032c30c91e3037e0e3492592d3262647ac8fd868f0d1a493c3998e911e1a4b7414a81f706fa032c12283091e911cce8fd837d262648cc0ce80cd0196031402d934b23ea09549a882451d5a4b6401681f70bca1cca9a8d1fb06fa4c4c919819d00b64d2c05d86cf0f921cc417c8360a49f47ec1be93132466067402d8f5f2696493c8fa534b8c06347a969c2cb059a2b42925c1bf06fa4aa48f1838d25a6348c989868d06fe0b249258efea5a70df498980cd01964aa430c91e323d606fc1c68d2306fe3d7c9a5845908be118c969534b86fe47ec1be93132466067402d91f3249f095492752a98d1e4aa43145275a4ea3dfc22d8f88a68f1b2405d532b800e01aa96ec37f06522d42927d24f1d6d4aa6990837ca49f3cd4184932aa3d74cd41518efe8d5702ec8f986c90fde1c349968eff04f23ada1bec1ad0d563a5406e91fb1cfa01d48f5819d00b606ec77992a901761b243f78763019a032c1be86190c3e4c9477546ab81960df40d681bb018a016c34692dd0d563a9406e93471e5a0dfc9a581ef03ea493a9a3c6ab03764c661298f2ca49f09d478546aba3d60334065837d0c3a16bc0d691fb033a031402d868d26321aac73c80dd23e2488413a802d03de109c8ff80791d1548869198e7f03ea47fa8f8c45d08c2493a355d31923d60334065837d0c3a16bc0d6819d00b601d435591f126ae47fc22e8461244147c606580c50d1a07bc0fa93468d57037403a931925ba47ac06680cb06fa186430f819d00b64d4435580bb06fe47c416c5351819a032c30e80c50d1a1174230934d06fe4d2c0f781f504ea4ad29a6c5c31e394c660d682531d32037435584571e491aae8fd8e8100ea06b474c91eb033a016c35580cd01960df430c861f264a3c9296ed1eb019a032c1be861d0b5e06b40dc81bb033a016c96f8e9d25ba3d7403a80dd263247fc1298f14a63311742308f5323323d428f5c1b923d60ab41508f14a3d706e498c8eda86fb06e41be91e7a3ce0abc1588edaa3cf3bdc1568f5e86fb4d6c0d681b9037647ec0ce80cb018a016c346837d1dee3a447538f5f1f32479c03a80bb0d921fbc35991eb1e1a09d40fc8ecb04a24d428f5d1fb1d2201d40ce805b23ce02ec36587f10e0e1b8406680bf018a0ca40fa825d04ee47ac0ad815f002a147c7c4919908463dfc21492271f250df69ad81b9037647ec1be8ef31eba3a3c9a68f0b06524d4c22f8463249b49347c25353a69a3c2c0fa91fb1d1e01d40ce80cd018a016c05d86cb0d9a1fc43ef87070e92098c2f28f852332109c7bd839124b54d368fd8e8f00ea067406680cb018a016c3468275005a07e42138ec71f0a094401b845f26bd0df69ad81ad0372067402d8465071a0df49b0807501761b343ef874926a64d3474a8edb1dce4d8c769536586fe34029a6c0cb26ca4d3412982511cc14d960dc81ad071a032c062868d03de07c496e82751cc23a5c782936386fe147c680534d88ca067402d807501761b3c3e487950d9a1f7c37e81b9035a0e348ff82370b6a0be49b29363269a3a8428f9342a6cb16bc232819d019a032c062868d1ea63d4477f851f04ea00b41f984c10a954d8e9a6837f26c64d0a9a6c07508ca34049a693638a3e3c829b0c1b9035a0e3423291fb033a032c062868d1cfa3a1473c8e811cfe094c1bf827510de07bc9a6437d837206b41c6846523f6067403b837d1cfa3a1473c8e8103ea094c1bf934ca6bf02ec9aec6c90fde1acc0355355864632fa9a9c0cd0196031402d868d0816109c016839104ea3b3c92d92b486fb11949ad819d00b601d405d86cf0f921cc40d681b90c96190c1be91990ba2031406681b9035a11940ce805b00ea02ec36787c90e620df4213839123321b343ef874926a63a5492d8e9ea6a706ec0d686910aee031406681b908ca067402d807501761b3c3e4873106fa108c21486c90fde1d8c34693530652332c6608563254616d477553539eae158c23c437d833a1a349aa837d26a63d4a1bec32906fa0d7a9aac68d26aa3a729adc1ad26b303749abc0e11d454d5675083290bca147c65c51ffa3fe08e29a9c51f0bca0c9465c5351806e01aa9a7c45f08c6488290dd21b01754d269a4823ca69b0abc02d80df01761b2436687ef0fbe1c3437e82d90472180468f534b85420334065861d0c3216bc30f82392693464416c534784ea3a5a3ecc7f30fb218da9a2c76308f14d0e3468c6f06aa32fa9a0c0dd00b601b299fc32906b54cf64768710a5bb032c062868d03de07d496e533b898215742a853398b5e187299bc05b00d14cd6154829f1e294cce2e7861ca663016c01c8068a65f0ac4786532d86fe0b62756d3131d5a4cae06591dca65316bc12353258ac611fa990c0cd01964a062e2861ca48f11948f3522da48e08f2910cea123323a7a90dc6cf1e531f243984eef8176486c0ea468388ba02ea031c68304a6018c7884eb1803202ec910869e8e171e6438540638d0609441298063053a0a9c730c68d1d623bec03f922c80c71a0c129867b00c63a640a08e6123fa4c9272cc0f50c751b063608e908e67109c75e463b8376134c09c406384a2094c03180650c751b061948f0c8c773ac431d8f15070a0c7a31dc05b0c7639840a28f2923f606b474080f306a61a3418f831b06f2) (q (ReplayFast.packedGroup 6 0x1a3c34682b51ea618a47908621064633429aec51f1f0603840a88f89248e069c03a837d00b61a349ae8f05055602ec36586cd0d9e1fc43ef87c90e0e1bf4398936d270647347a953839f063e24347868d065218a4790937b8c4233429b6c2ab06fa1a34773936d1ea60ddc17c8f6ca6db3b9c0fa82ab034e01d4194825d068e0d7a9aec05b0d1a01fc97882751dce07e4157935c9edb016c8fb82531e413cf611b86ab85f204da0a8c6ab02a202048cc846b0846109c7bd842907220e7c7b680391f1e01d402d80e108aa3cf414e82bb057a3cb47798f5d04a606949af4f3d88aa038430c861d0c3e16bc23d916d02b105463558f8500ea016c7c780e108a60544067829d05760af415b8f2d1de63d74785825303ea069479e4f478c26187c13d91f282a31aac7c28f8f08a603841be805b0d1a3d1c30c861f02a23c2c9b680b5034a3d741bb837305f20c3c1bc8f2d1de6464612982d9232247da9b6c61d0b5e1aac7c2837d0d1a4e0c7ae837726f64db49c2c45300b60e5c1f353838c3a16bc22980e100ea016c15480bb0d961b343f887df0dc21c1c3a4841102b24db62e18f7a82b3016c1f341518c32187c3558f8f01c2056403a837d00b61a3c346807f25e209c413a8ef304ee07e40688ec704a23cb414d82a123e602440a8899e9e8f1aac7c28f8f26da3d1c7ae5381a3ee1be435392c38fde16bc38692c30c294dee7c2845301c201d402d87490fbe1b3405d82a7061e3bca9b6c6ab08de3dec1cb80c30192114c070815900ea016c0d293591e160aa405d86c90d961b343f787f10fbe1d8c383874907ce16bc30a861f08f610a4206842b085a09847b68e4924fb09dc93e535980b61a3497882751de607e415693591d8d1c1603586b30fde1c149b5c27b04b91aae35582bd053a033c063851f26d64d4c7a98f570846109c214839126dd4dae35582bb053a033c063851f034e01d402d936b26da4664211842708520e441cf937b0b5e184c30f93811dd63c947bb8f6704a6037c230803926bd4e060d3807500b6038422b937f81761b243f7937d8ec611ea9bdc1a700ea4dec7758f251eee094c06f84610d454dee0d3807500b6038422b936f1dc63c740fa937984a647fa9b6c05b1f063c8477380e108ae07d41298f3d817647fc36485af0fde184c386861f04f60b52355d2bb0d56147c2358f3ca5bb09f496e46ab86a6069c0ac807506fa016c348868f26d60964154936d010246642358423084e034430c861d085200b40108391073e034c30f844f01d602542e285d304524de47bb8ee31d3e3c7422b82530d554de60d3807500b611849b78ec11dd63a8c79282510d554db628f81a700ea016c7c180e108ae02ec36486cd0fde1f7c3b1874926da186430e861f0b5e4de42e18f72a6f3115c070805b08fe14e41f4536d80ea147c7c180e1034e016c22b80bb0d9a1f7c3a486cb0fe21c1c370837d0192030c2378f73265209749b6815b26ef03c400a937587ca4dc62608138a653016c0f7801703ea0f9c9948ee6a6db05c4348868f04ee4db404f80a500a211129b6c6910d1e1a342258e43010a32929b5c51f034e01d49b6937326d64ad29b6cf8308ae4da2961c61f05b1476693f808682b305640ab91d925863d7415e8f47a42e3d1a961c0750d1a0ca4785807f25e20adc9b982751de63e140f781f9055a3b1c12880371f1e016c070845323fe02ec2d786cb0c3a1fc4237869f25863dea8ecd36d26e24d4c15e837d242e147c348868f1e7a02042358423084e03441cf91d9089d4dc628f936d1e7a02042358423084e10a41c89371053a0af49b78f56a6e3147c79e846b25753cf67a982bd242e3cf29b6c51f02ae01d4346832926da4d4403f92f1056e09d40f781f926e24dce346807f056e09d4016846b084d4dc602d8f731f063b9c75e846f01c2115c15682510c3a16bc8ff536d8652055c9b5d36b08c2147c03a837d0d221a3c9b4808108d6108c2138429005a0e441cf844f26da03ac9b780d1056e3c1a9b4c05b0d1a3c147c1807f25e20adc0709368a6d7118428f80750d1a4dac040846b0846109c214802d07224db49b78f07056e09d29b7c07501c2489a9b6c68d053a0a8c13a8efaa6d7016c3468ea11e0a037403f92f1056e4da613a8ee703f20ab49aecebd26b302ec128803726b90df60d6935906f94d9e02d800900d14d86346935b865232fa9abc6d301754d2e19485e5069e0982927d24f26954d4e7a88f5d2332147c7a95351a56a147c785534b9dfe0aac7af532f8852108a990ce9702e6397298ec42908f14b6600f8246a59345cc9648e90a5a7179420c52a98a3e2942927c2a9265d29fe2b1931c8e6723b43b3437d8e660df40dc8f1486fb0df43998a7f24a64c847984f498bca098c1308013069e056a208c2a90652005400b81610822098a53fd1fb06fa4c4c91987331df60aa40ce805b01761b3c3e4873123f61ccc740837d033a033406580c514fe06ec7964a7fa6263bec15483290d1a32fc1b1851f05f23c84213802d04891a8e02d86a28e671ccc1be91e314fe3d241be931323c61ccc8fd868d035a39e474b838d24970ca464d4f4986fa1ccc8f1837b14fd3cd613c8b6294ff06b474e473386fa4c4c06680cb018a1a3c0df92a90c32478c1c6924b25a61ccc1bf82cf1ebe3bfc79a8f49005a07dc21382951ea6) (ReplayFast.packedGroup 6 0xdf402d937b256b11c47c94f3d80b60f9499d8478847b06940a88075047a102c79e927526e64ad48f2845925454ad623184551f2549d620592b508aa3c1a79ec37d08d2156c2608081084e0e7c1c8919906a6016c93a92f126e6479c05d86c90d9a1fbc3ef86b30e923dc49a58f3d1dc54d2e02d83e4a4eb0df423485570aba02042138391084610a420592b526a61d143f7876308f23c1a11ec15106fa0dec93a934b056206940a8807506fa016c05d86c90d9a1fbc3ef87630e9208f49898f0526ba4c4c02d83971e0e3bec310847f26760f929a9c37d00b64dea11ed34b02a24d4c11e8151034a01d49c7939186fa4a14771538f8562016c05d837d250a3cf603f86cd0fbe1bf436487ef0e1a0ac41be805b0d1a3c74129938f04ee09cc01481ef1e794e3e15882d50c423dda9bcc21d068a0b4a11ec2b100ea069402d80bb0d9a1f7c37e874906fa0f849b78ee725363c841298239047a005c17c936d07d54dbe03a805b01761b343ef874906fa0e5c9b78ed326f24e2e067937b8ab613041f2537980fe1b243f786b300b61a3413a81f91d5600dc12a806aa6df0e5c03f805b01761b343ef874906fa1a342da938507d613042ad80cf04ea3c940f79378a6a70ac403a81a500b602ec36687df0e920df47828ecf26a64d769428f02a6a716d49c28f06a69705441bd837d1f124d2c93ad28524e94d2e786807f25e23bdc1a991e7034a01d41be805b01761b2436687ef0fbe1acc3a48f3104a645c4936d2851efd45c61cb807f06fa016c34683e500d6130401980370ab6393476580cf24d90dee0d2807506fa11c42ab855d22e24c4c15d93330c323c0c98c861f06f61d143f7876308fe3c1a8b8c37d24ca45c49429319a5d23dcc2298f76a5d3116c22a8f82a4cb0a8c1568ed2a2e30df423881a500ea016c05d86cd0fbe1d2437e837b250a3c0c35182b7267138b615b85c30c391a8e02d868d1dc63c0c78e807f056e09d412981ef04710dee1be84710ab6130402d92e926d105460a88e2d06f646647bd86a326964d4c7ae9171033e49928b8cf9922e20aac231807500b607d42da931923fd4d4e1948f991e5a3e3c9a8c68f0d1a18849c74ec785f24db2351c1511c5a3e641bd91991ef6118c04080751e164bc477982af0b6a4e0c7638f5d034a02049788ef323323dec98c86a286f738b41bd934b81c23e3a966c5d11dfb16d4663437b82a238b47cc8f8506f63d747638f0b0bca3bf48b8d1e31de53bf67168f2d04a62c6a763c37d00b61a3403f92f1056a08bc779827506ee0dcc13b82af03de07e417c83791d8e094411b86f90fde1c341698f2c86f705447168f9908be01d402d81a5056202ec36587f10dc21c1c1bd93131e161794194934b04c6004c0ad437b9c5a3bcc0a88f9908be01d40d2805b1e5a094c1bd86211f1d0dee15880bb0d921fbc386837b05b138b60a8935d1c5a3bf48b892cd01c24c768f18f56a59b38b40a8935d1dfa45c47af82ab248e069c03a805b01761b2436686d10fde1f7c3cc87630e921f2c8f18f1526a63d5c8ebc6210c1a020402d92cd0c02475a966c08100b64b328ebc47f08f614e421483e5072210928b8c1a700ea0ca48b8868d157a019449e51718552491c02d80bb0d921b3436787ef0fbe1f243b187490e62475c1af931d0d1e1a3431491711e494c763468ccf23320204923805b0d1e18a466886010c423c74966c15907d20e4429c931d0849475e92382a900b602ec36787c90e621a3c3468f310c520d7c8b8ccd1059e2af277ed3831c5a054477e864326ba466432585d1248e069c03a91711ebe1a348eb85b5064a332a8ebcedb101f203c76b51719ea23b8c8eb8f1c9dfb05449ae8e2d034e01d41948efd0d1a333c32191990c961744665860119a21a3c3144efd9dfa03847c94efd9dee0aa432191990c961744923805b01761b3c3e487310d1a332c1b18233157938b61be868d22e238b498991f91dfd38b60a891711ebe491c0d380751dfa38b414e82b526a63b6c78a85b501be094c3514e2d9dfa05448b88f5f26ba4e0c7168e3f854a0abc7694e2d81021a3413a802d084a10a40fc827104ee190c8cc864b0ba2491c0d3807500b602ec36487ef0d7e4e34716843b1c7d3d7e1b88f5e9dfb45c477f8efd02a23c3476782af26a24d7404080cf0846109c214839125993bf690b8efca59b4dbc7835171a2e2033c14e938302a24d7404084270056491c0d3807506fa016c05d86cf0f921cc419186ab06c538fe348868f0d1a113c314809d1c7e05546678ccb0c0233427b8c05b1dee3cc47b88253259945c60a8938322e24c4c7838f0d0d1e1a34191862926f63bea9c1c0df01c23c928b8c15106a6479c321935d2332192c2e88081248e069c03a805b0d1e1a3405d86c90fde1afc8b8938304e209d401681f9084a4e2c0aa8ccf199618049c7c62919a14e36019808aa71710a413b805b01761b243f786bf0c86192c2e8868f011a38b404e86291c7f29b4535860114cd38b67188e3f1c5a4e262da938784a21a8a9c1c1510c864d748cc864b0ba21a349a88ecf0b6a0c8c6655171810201d41be868d1e1a09c413a8277005a07e42128ecb085245c401b808b1c994db6260813ca6bb054428f9247034e01d47c180e126ba4db478293831ea60ae47738f2123af094c8eb53838a3e4e0a9b6cf831f12)))) (q (q (ReplayFast.packedGroup 6 0x3cb47ae825326b23c2c8f4c3291565107623580cf019201d402d868d23d2107413a81f924fa3b6c78a8eb70542094c01b935ea4fb17fc0a8807500b649949b480bb072e1b2c11e8ccd0fe216bc26384c30ea6185420c85870bd61eec3fa85e10fc219f46da51e988d6030c06780c900ea016c99a80bb0d9208f43f785af0ec6185430f847b271e10a476d8f531e2a10b4215825323e638ec93e8f4c883b11ac06180cf02a201d41be805b1df63bfc76782a304a602ec99086c90d9633342d787ef0fe2130430a86b30e1a1b8430f806b05aa1074019803504ee38cc8f48e5ca72f11c47c74f3b88de3cea9cac39725a54e4e3468cbea72306940d38f5ca71f05449b0423d8d9a1f7c3a486cb0fe21b849c28159047a3d4a9c5c5631b4948b691680baa6f70a9c8fb537782ea4aa29b7c05b072200241f9806900d617640318db4a6ab1fc43a9534d8102108a92cc05b24b14d269bb8160a49b115c229924ca643016c05d86c90fde1acc035800723fd4c760a8868d26a94a6e0158138a4b30f841f283e907220e5c9a5929b1f1145b62da8dac999b016c36586cd0fe21f7c3708749047a0f9220ec139034a033c06480750d1a00a407880f504ea05840ae8329264108f60d2815100ea00541cb816106524da20a8d383047a107492c8150847b08f48f1916c847b10740a8837d047a33347af928525d31a3c3148ee31e3a094c3108b1ca59b134c2bd4ccd883a3334966829d0c3a170c9a682a11dc54b36666841d22da49b61be805b0d1a0af41b983770c3218741bc82f90c3e16bc2e1934d1dc6094c9a4516d883a05441be823d250a3d4220ec23d083a4c7420e8ccd047a054403a805b22da3d7c23192e91c7e1d243ef86cd0176055c32183e10c96174477585b524f145b620e8ccd047a4aec15e8f56883b05441be8ccd0aae15742ad84c1047a01d402d8455083a4c4c8b68f5f23c63bfc78a82ab0c4211fc3b587350da602ec0ab9350a2db0aec8b6441d88aa05441be8ccd0aae15742ad84c1047a01d402d935d1ebe38fc936815701764b3420e526d8c860f8432585d124d94d7622a805b22da0a7415e82b71dfe3b6c78a81f504a64d4c1f28391072e4d2c7a953538e8a1d343f787990ec61bfc23f82390c3e16bc309516d88aa186430e861f0b5e45b2974c46307c20df42ad84c100b64ba41c8839726964a6c1f4534b8102109a974c46326a545b61f48f3da2da11fa20ec46307c21b2436687ef0fbe1d8c3a4847907ca0fa42148391083a4a6a666c23d02a21a3c23684711ebe33347a88f3d1e3a18a48f186211dc6094c58e4ccd847a05442388f5f08da192c3218ccd1eae3c948f18eeb0ba216d4951c253162d333611e815108e23d7c234868f0d1a4a8c31492e923c63d4c78a85e50c420c9466652e982a211c43478629047a3d7c95182ab08d211b42288075029e016c32586430d1a174493385e5259a02ec0ab8ccea4cf0df402d8f211dce4a6c1299266a59b1b343ef87490d921fbc3b1805b072e4e141f285b509823b4c2a8862110b54a8e11e92a32626478c77f52a382a211c43478629047a3d7c234846d08a2033c064814f0c96190c34685d11b5609c413b8f6702ae49b693c85b526a23b4a7b3ce3f00ea016c9b78f211dce094c31091f29b57016c0308efb1d9e094c2da8daa9e7b11b47bb423da70608f2130cf831f26179413047058dc21c1c79e426187c2192c321868d259a3baa11ec151047a0aa41948261081611a49368f670e0a4a8c7b1c45908224792382c08102a211a4213839f23323d8c03a8ee31e3a094c0fa803900b61c127b3d26d02a20984234823d08c611547c98411010211a4213839f00560aa41be805b1dd63c947b38253007201ac35987ef0df21aac8fb526d84c202040a88469084e0df42ab842308520e442ad84c1047a0aa403a81a500b602ec36487ef0ec61b343ef87492696157423c92a284c305441be826125d249b49ae533385764cca936c15104c24ba4229925986fa4a147bb4f4986fe3252036c06d08fb49640ea4261847a0aa40d2815100ea0df402d80bb0d961fc4370870704c211f479e935c88fb09840a8837d1e9249b4208847d26bb4a147b9526d86fa49b2948c61f08fd11f60a8837d1e92155c2ae823d055201d40d2805b01761b2c3f887070d921fbc3b183290a6e4e440fa8263081a49b499d86130c3e11f4948533b80b616bc8ff825326994ca62ae84789e9311b42388f7e84c308f41548075034a016c05d86cd0fbe1d2436587f1065205441be82610ab613041f287070dc201d400a801702b60d3c12e4261847a0aa403a81a500b602ec36587f10dc21c1c1308f3d0d9a1f7c3a48329019e4ca412e827b1e413cf619482a9034a01d47a4426182a23cf41308f89250311c4208c2bb2501098611e82a900ea069402d80bb0d9a1f7c3a486cb0fe21c1c370815106fa10449c582609e7b08f4194868d26ba3b9c79082531579216e2ae847e84c308f41548075034a016c05d86cd0fbe1d2436587f10e0e1b8436487ef0ec60ca40a8837d0d1a104499d93851e7a0f942d78429081a10b426092d910b609842ad8277018611c40518e4ca6bb08f41548075034a016c05d86cd0fbe1d2436587f10e0e1b8436487ef0ec60ca40a8841126760df402d8f3d07ca103426082630ab607d42388ef6a677) (q (ReplayFast.packedGroup 6 0x8dc17c934280c701d402d80bb0d961fc438386e10d921fbc359868f002618a40a8814f199a3c34360806285b733347bf423d8d1e004c314806902a23c5478e8f311e22466403f92f11e420b6c20e8f2d047a105a20ec37d24a9105e0d2807500b60ac405d86d10f321f2c36787c90f2a1b2c3f887530d921fbc35981510a9613042a3860f08ea4dbc20942db80fe4bc47698259056206940a8807500b61a3406782751cc207bc12891ff047b36c43008db2802701a41be868d00260af41bb823d08220c1479d423d847a0b6c93692c7054238b477142db86fa1a3415e837705f201d402d847108de3b8c7bd82530542069c95980bb255e3c0a11ecf1d08de38b4999926d083a3bea009c06902a201d402d823d05b64c4c20891eb08e211bc9c88f511e0602ec19486cb0fe21b84383816100264daa16dc069047a0df416d8417034a4e4492a8f50882f01a411e82db02a201d402d86a31ea23b6c8cc8e2d04a60a847a98eff017607d4365933b0fe2187430986e10ea6031c060861f23e609dc13e82791c763adc02780a3013e10a40b8841704b6057a351c1510d1a4d6c35146b78fb21ed2351c07500b601a411e82a301761b343ef86fd05b61adc15b8e2d0c3a16bc35142db82a201d402d868d0192033c238846f27223b8c7a882ad04a602ec36486cd0fde1f7c38686fd05b616bc30a861f23e60b6413b934304e20be48fb8f0285b73b8c02d92630d4508f60a8868d1e3a11bc7168f0880d3054432586430d1e0f840348629047a478c90685d1199a45b4769423d8d1e01a43148151047a4c4c78882db034a225e6668f5e85b701a411e9313249e054434786291e220b6c03a805b01761b2436587ef0fe21d8c3a98cbd1ebe3bfc3109395112e11ec9978f52997b01a411e9313249e01d402d80bb0d961fc438386e10d921fbc35981510d1e18a47888da9065232ea11ec68f00d218a416d815100ea016c8f3823d017606947af8ccd1e2908f68f3868f0c521b2436687ef0fbe1acc3a486fd24b208f466684c106fa016c77b825300d6001c11b837b85f204f211ec3e10c86192c2e88ed322da3cc2034c2db00d20af495d406985b610441be8069034a4e442ad8557098215749ae406980ea0df402d823d266a02ec36486cb0d9a1fbc3f887df0d661b8438387490dfa0dec03183291db6094c8fb806b05f200249b683e480c7054403a805b0d1a058465d800500d601a42f0806319790dee03a805b266a02ec36687df0e921b2c3f886e104b205441be9315269108f61bd823d24ca0a8476d423d86f60b6c03a805b01761adc9b982b7267208f235bc07500b602ec36687df0dfa1b2c3f886e10d921fbc38686b302a23b3c77f8253264201ac2d78005000e184c0b082370c3e0d5416c437b9e2a3bec9b982b706f649f479642db82a21a3c16d93130d6e478c3148f111c7e06949c88f5f1dfe11a43108f5b9ea617946d74e3f82a20b6c98986b723c61a3c3148f11249e01d402d80bb0d921b2c3f787f10d661b843838e3f064a32ee0a8807500b61a340b08cbb000a004c03582cb04b93c463468f09a62a32fa71fc68f0c523bec6d4cf0d199b18846d946b785b6033c1be868d08e21adc8e693908d6f0b6c067837d0d1a4734235847105b6030c06780c902a201d402d86b7266a02ec36486cb047a1fbc3f885af0ec61b8430a92d90c3e11fc23d8429199a3e147ae842d065239240af8171014133362af938f1eb63d4c21584011e991ade235847105b64c4c0a8807500b63bfc7858efb1e0a0a8c1cb80bb0d9633343f884c30ea63c24209842b08023c0216dc3e102a2053c32586430d1e0b6c31485d11b561adc0d281a71ebe36cc3108f151da63cb471f85b508d236a42f292669c7f033c02d8ed31cc2495c2da82510d4d1ade16d8dab019e01d41be805b0d1a02ec35b86cd0fbe1bf471f8377241a0be4958880e9c7f0b6c6d586b704b236ac0a88e3f1e224d8476d4f1180ea016c05d86cb0fe21b8436487ef0d6605440a78253264201ac2da80051ebe1b040b04e3fa6c23c526d5d1e71c7e483235bc68f019e0324346814f05b636ac138827503f20a6c13b802d07c201d402d80bb0d921b343f787df0d661d8c3a486b71e2211cc7b38ef71f12094c8b84f11884a10a421d847b0c423dc26d5c3e10c86192c2e8868f0c5236ac78646b79da639849c48f3085b7033c1be805b0d1a11c416d80b5034e4e447798f2d06e60ddc129837905f210649c08f0a8833033c064868d04ea09c40f7827724750b6e16d825908324b1c20ec2a71da5106616d837d019e1a3420e837705f20dcc1bc846b00ea016c05d86cd0fbe1bf435b84191eda3b9a20cc07500b602ec36687df0e921b2c3f8875302a20e5c9c284190b5e482412d93928d6f033c90b8f1085b71a34067837d083a0dcc1bc846b019201d402d92c304ea09c401481f904ee4d649b482a11dce3aac01b825500d61acc35b87ef0fbe1d14388938505b64b562d792d4a6d3033c1be805b1da63c847308397006e094403586b30fde1d149ba5359819e0324346837d06e60de4961827104ee11ac02d80bb0d9a1f7c3a486fd24ae48248fa85af04a64e14773525786fa033c346837705f203247698e6104a2495a961c05b1df63b3c150825301764c8496186c8883b11c406780c902a201d4346841d1de6) (ReplayFast.packedGroup 6 0x4c002837d0d1a39f474086d91cfe0ad41b9837704ea0de417c802d082e109a36cc0051d0239f412980b323323a242058423016e02ac05a801300b61b641b892950d4e498a36cc423015602d4009837d0d1a0af4235837306ee18641bc82f90c3e08f2059d1fb01651b463e486d88167108c05580b5002600141be805b0d1a39f47408253016601fc11782b504ea09dc1b9837703de48fa059c253000a3a2c21180ab016a004c1be868d0ea639fc15e837306ee0de417c823d0166187c37f86190c2a1e6423785af0e9a3a349c28e888847004c9c1842306fa1a348fc4423a3f6108c8cc8013000a016c32586431cfa3a2474082530542225c1b885d108c616d491088212565108e009837d0d1a47e49c1842323f6001473e82a11d01108e8fd80051d023a2c73e84230d47114c746442384a60014745807900260df402d868d01764acc36687531cfe1f7c15e86fd252e0dda009c00525be00141be805b002602048cc86a32626029c65d86d1015602dc05c84690ab64d2c21184c1072210a48fd8e811d123a441f28e8d0e8a45ac3e546d1a332001436886f88f97188423d46d1800a0df402d91fb1d0248cc74880df08c602ec36486cd0da21fbc3ef87990ec61d243e58da9269600ac1c893749b53001474884631d02037c34784691d1a18a474791d7199932ee23584108d47004c8cc800506fa016c65d80ab016e02e4234855b269613041c8839f23f63a1c7408e891cfa00e412986a300d532ee0099199000a1be400991fb24ca225c205800500b63a447408e7d252a118c06f825326421a9c0078238912f4664002837d00b611ac9b9934b00560e7c8e98e871d023a2473e92330072037c129806b0d661fbc36480bb08aa3a32009c0131976225c00991e723f600141be8e910ea63a047458e891cfa01e422f8da9250a02e26d4c0df00b602ec36486cd0fde1f7c359870d0dfa094c06f807f000a1a346d4802904e609dc16a86211d1936a61be8cbd80b604dc17c932b046d225e009889719774c4c8fd8752839f0dfc0e74b039e423bec2f28f30912f004c8fd83e10c86192c2e880051d2239f42da800525463a02009c0130822225c00991fb24ca00141be8e8b1d1239f492a80051d1238b473f81f500f23a0412980df00b602e474791f126763d1a44bd1fb002600147458411072e116c0028e810546037c73e825325760adc73f81f5112e0df42ab855d0ab61304002805b07ca4d4c7464897800a39f412992bb056e39fc0fa845b00f20a8c06f917300b61a3405c80bb23fe1b242d787ef0c261c343b1861f05aa3a3412d847b081a32fa009d1fb0025203e2e28246814f4cd48f58efa8027001423880b9270611bc22880c3019e03241be805b1d023a2c7468e8f1d120a8c03c80a7002602ec214842b085a16bc3648e871c4e18543f780510146187c3b1827708fe4c94904855d1cf20de40f54753800a4b2237cd1fb1d111a8e1f28151a4521aca05cc1a923f63a3a053c07900b6004c05d85af0d9218543f7861f26f9004e02d8079247a4e12002c151000a25f40328b04800b054400980b9000a0dc48f182db014e4aaa11ec05b232100160028013017208f422880b702a201d43468f2508223bac12991931566096c580423d847a3c9220ec37f191910669a18d0085b7494c798406988a24dcc71693188027054400980b905b6478c0348b04882f016c1298418847b3c1c15a823c85b702e4002837d0d1a0af41bb82db061e3baa16dc01305b60a7c1be80b90d1a0af41bb82f906e60de4002807500b6094c8fb86ff0df21e643f786d10e1a02ec16c81a70c3e4e5c30c42db8026001405c82bd047b0df4346837705f20dcc1bc805b1e0e01fc978822f04ea3bac13b81ef04a60a8491d40b9800a3d5c9c780b926264c7477f40b9800a3bac0098151014f094c582406380fe02ec36487ef0e1a1a3491691ff05f207bc9a1827304ee0b4a009cf25000b0df400284510172115422c8453249a47947b1926d24a24a1422c845508a647940a8868d1dc63d447b9825326e647a493a400582a21a3c0098629000a478c90680630c422c0c034c253101d018e0348013000a478c90692e91b5601d41be805b1da6018c05d81a7250a3cb2031c37d00b61a3436586cd0fe21f7c3a986fd00c63bec03f82b504ea0ddc73081ef05f2094411b4063a3323c840a8807525a60e541fb8f18800b1a3c009862902a208f46668013000a4c4c927807500b60544034868f0c5208f465d81a501761b2c3f887070dc21b243f786b3029e1a8a002c41d047a1a3c009862900d205441be82db000a49549c84005802608f4347862902a2225c009823d0d1e18a40a88ccd00c601fc00991e700ea016c05d86c90fde1acc034823d23ca3bdc129806b00ea016c05d86cb0fe21d4c37081510062002400280070066104c0ae84171c9a10a40b88277014d018e00991e700c608f220ec23d0d1e004c314806902a21074989931d19773d7c7a88eff0c4246647ad46a39e1a1b0465d441d847a1a3c009862900d2054416d846d2722054403480130d1e18a411e82db2332479c06780c900ea016c346841d1ebe3b6c7a9862104a636bc8f985e504ee09c477f441d82a2004c3478629019e0324346806304ea09c40f78277082e333477b441780ea016c05d86cd0fbe1bf40a8825323ea))) (q (ReplayFast.packedGroup 6 0x286e77b8ecb00ba093c8fa41c9871a018c7138a1b1da63a6416d8f2d00ba072264ac68d191a325428f85e51f3109861c6806324ca069403a869104c23b9c7908f891d4201741bf80e31e16103c7c28daf0dfa11447144daf9d421a44721819702ea28a2207cea1034a01d434692470176340464d86c902aa1fbc37581d30ac63e0a130c38d00c6098471b8a1b081e36bc00280131bdd36be932837f1b5e3bdc34786291e223baa6d7c0e306fe069403a86911b5e117c37e8e2980ba01fc34680cf04e209dc145924323ea093c7604daf86fe069403a86910dfa202602e807f0d1a033c95a827104ee0a2c8f6824f1d95103e29b9265034a01d43488197057e033c2ab855b0aba13042078e951d4e4d3c714805d01b202ec36687df250a1d2492f8e9e881f069403a837f01c636bc71881751012103a6d7c1a500ea017420781751c9a117c05d86cd251e1f7c1cb85b50e920faa50dc38d00c6286c00980051bde459c9b24a1b871a1a440cb82bf018236bc1bf886d143536be34881971b5e3a9495492491c9d286e346837f1436117c0e48e4902ea0c8c5014a1b9f32393428f8175143536be0028def1b5e387271bc38d24ca3b4c74c82db1e6201740e48f2d1e1201740d280751c6e035c05d86cd0fbe1d2415f80cf0ab613049429260857f01fc347868d245e09c20e4d265034a01d428f8d0112fa07340e4854701764bbc3ca4261871a018c93281a500ea1a3c15f86831c4e2c0c730807b01d20344236862924d23d1c19482611dc61b2c3f887071eb607d43828ef69eb703a4022807b0d221a3c12e82770ea6028a7a3cf0d1d2e3c1c1bf8f118c42348a730c063071a1a0c348868f0d1a0a5c0cb8f471e22018c1c686830d22065c7a38e270dfa07d402e832924ca069403a846d1e921fc43658e6104c309847bb4f49865201d4383870504ba09f47264f478d1e0a5c3468e971c660dfc0ba89bb0682280a581c0050d1a38846fd8def0bca0ca47a446838d1a2c0c98a8cce80c7018c34182b71eb5018e347868300fe0adc346827104ea07e414d8f4701d6007c93281a500ea01a4068847108de49a47b192150d1a0adc03f827503f209c413b80051bee459c91591e100c64b548f94f63800a48546ff4f478d061a3415b807f04ea07e4138827724ca069403a8f471dce3c8475e8ea100ba093c1bf80e300d247d27a3c683056e3d1c7adc0cd25753d1e347807f056e1a34138827503f20a6c00f827724ca069403a800500d23d1c23880d101d23d6c6ff4f47a4ca069403a8f47242a3d6e0028df71bde4a848f0805d06fe47d27a3c6911d323cb428f857727163c92341c683019a3cee06592ba9e233a5496e8e308d0700143418e111e0a0ca47858e871e0a3c84347868d052e390c13e8b629e173c141948f21071a3a841bf868d19353c2600280131bfd3c0e14a80a2881f074c5118a1b0de2103c9804ea38d9e02ea713c38d083a004c65cc6910d1e1a3414b819719720ca47138ea30a3e3a9496e8e489d471a346468b5506fe09f47144e278d1a3a6471b8f2d02ea147c5054cb99df638cc74b8f0b02ea0dfc28f8a1a883b00143468dfb1bfe37bc8b3832908391a0e65c86831d9e0ca47138e871da63b3c77586910d1e1a3414b844b1c6210b413e8b529c4f1a0c76783291da61a44346838d1d2a0dfc646851f1c4e3bca341ccb90d062ddc7438ea29dc7114c9534ea388e2156c26085570aba14dc02e92650d221a3c346829708963a8c1948ee31e4a391c13e8b5d16aa3bf62068b529dc701740d2807508a63b8c71b80e701761b343ef92eb251d3b8e229805d034a01d406d842d26353a8e238855b098249940d280751df638cc78380d908a602ec94286cd1e061f7c9754b7796ee3a1e0229178993f03cc0ad4b778d221a3c346829708962ddc1948e87193e3c947c7827d0a3e2d52743c68f052e1a3471b8e490a3e3a1c5aa4c9f8d1a10b45a98c9f04fa147c7964b778d1e0a5c77d8e331e163c1c28f842d16ee3a1e34e8da9809245e2341ccb924ca1a441c68da91c4e1a0a71fc50f0af51a0e02e81a500ea38b419481f50d061b2c3f8870704ba09dc71f46839cc23c947518f8f01c61a0a730c4530176039c0728e989c7f0114074807b0d22190c347864d24f6028c0ca844501ea100c1fc920e9c5b1a442bb8efb1d2e3c2c783837f0a3e158c67b4da9871a1a44347844b032e389c34782970d221a342bb8e2d065236a428f8a0b193e32dc6468b55010a071c7144e2d8d2215dc77d8e331d2e3c2c783842d06fe158c66a4cb9a4ca069403a80051bee38546fd8dff00ba039c229832903ea02ec36587f10dc21c1c12e827704fa09e46f18df300f6013c65c92cb01d6379c04f80f302e2056a65cc3290d2232e4713c4710df928be7ab8f530d221a3c71d844b032e10b40ba8a2e9b5f4ddc6f14da98d1a39247528f8f02ea10b45024cb98d2215dc002868d22ce387470a8def0ac632da44bc01f00dd208693f808a8e8b1d140f24753880a1112213c42723091d1693b806e8dfb155c37cd2cd0ab51b66002864b0c861a346fb8e071c22388419485e51972459c94285d11dfa383220bc417026d109e93b9178884704e420bc01d22f10df6194868d0a3e32fa059c0051bde039470a4013808a4852002c68d06fa004c8fc91fb0166020421180ab016a) (q (ReplayFast.packedGroup 6 0x4da191c27100c6055c139c0ed00de007c139427184c20ca40ab806326260014347868d1bfe0c8c1388361156632341648b55052a0df60fb827286c30014940916684e3018c139801f04e10c8e0028dff1c221a3c710862906c109c6989827101d601ec0028dff0d1e1a3415d827303ee37cc14a8279013e2d540eb918322cd09ce15d880e84e300146ff8e110d221a3c34682971bc609f45ae8b5508963bf2130c15700c64c4c0028dfb01da3c1477d86910d1e36a40378295008e011493b804b1cba38cc34e8f0104bb11340bb842f1379096e0d680d082af055c7a9806326263bfc12d8f5f0bca3a740028e07002628ba12dce9d26263bfc348868d1eae104423885771eba147c2b18325196d055e1c6806326261a340ab8f211d423c141bf924a839307dc115415780c60e340ab931303920984194825b04ba01bc34880bf01861bf2130c68f0c521a3477d8f0d1d2e3c1c1bf86210646325a12ece2d06fa0ca47968ea506fe325212dc6910d1e1a34023804524ee012c727844d1416283c2068a048393018c15d838d02ae4c4c348868f082203240618471197201142e28247080a07dc2228f0282af4c4c0028dff083a4a0458140bb88de4cca031c0bb00c639f474080051bd61a3c6d485451cf639fc14a824f04f22a1205dc0631d163a149328e81071a39e41bf815701763a44740868f0c523c4474640bb9d0a39f435180e30342017403c80bb0d9a1f7c3a481c901c6068402e80bb0d9e1f2439886c90fde1c341bf868d265a490413b825b1cfe01fc8af425ba2e61a3412d835b192e08cc2eb8c92839311c430f86190c26032c2d785c30ab60974744415780c63a141c68e811cf20dfc7478e79000a37ac74591730d221a3c74685770ac633dc206875319a9018e347807500c63d4c76d8f15039209c47af92d104c206c47ab862901ce18841398f5f1db6192c32192850ba23d4466685b502ae49e2139c0051c0e36a475b824f054201748f982790a8a3bfa138cedb1e2a0014703826103623d5c1388da91d6d09c6238855b0982155c2ae80e708a60a8402e81f1049e4a147a8839726a60f92130cedb1eba147c78a80051c0e36a475b824f0a8a3c5475b868f1dfe0a5413c8a7a8393018c7a980751d3a067c0e492d104e63c5474e80e31db601741508f5f071a1a3c34686291eae18841c0807f04c209c413a827703f24b9c8f942618196033c130438181c6017415080bb0d961fc43838eff03ea179412f8d1b163109ce7a98f5d0a3e3d747af8e9d1e2a1a4434786291eae15dc2b186211b45072613981c8857f0adc30e427388e23cec130c6910df90976260925c83933a7478a8f5d0a3e0e343488f570aee158c1c08cf680c701d400281a524ca018c0e48261036209747088ee71e423e247c1805d08b2039c31080bb0d921fbc386876304e603b442d81ea84e73c840028e1106f20b646d4824f1d79097603181c904c206c4139825d081e1b6422f868f0c5249940d28075000a0afc6fb92931dd603b431081eb0aba11fc3b587350da622ec77142bf80ea069493280630392098413981b104ba103c36c82bf00ba117c91580bb0d9a1f7c3a4800500ba117c0d892851c1a0e5c92d440f80c6072413082730d061a3c31481b104ba0d8415fc0ed0e89097693281a500ea3cc477b8f9300ba114c07380bb0d961fc4370870704ba00142a28e2084bb001471080ed034a01d478686c103ea097413b827d1c9a49ec9658171193e39da139d265034a01d41bc82bf08be103c36c854500fe00143468df72456385402e80bb0c42491436482770fde09cc38681f923c20b62207c075034a499415f868f0c521a3434183611b520a542078ecf1d563bac19482790c422d7a207c3611b52117c1bc81a500ea004c02e869d2486391c760824f1c510d86002868d1bf6385419485e525b50afe1bc81b1000a38847988ef71f2603b46d4845301ce3b2c6d78a1b1c9a09dc13c927b1e1a0784404855684c3072400282611c2215140028e111b52389a130c3610392018c002841904c2103c15f8e1d0a8b03b403f868d1b522ddc03742bf88be49940d2851f035a109c03a8005057e03ac0f281eb02e206342ae8de70a8e03cc3cd815d0e6a1ba215fc899057e480c06080bb03d61b3c2ae87c90f2a151a130c6d904c1106693281a500ea00147108f311dee3e64076805d248e147c20c8da905f23b2c0d6918503e2093c0f58171046e157437f87990dce1e5c0ae854501e24dc21b0c1c900c649940d28075000a0de41b08e111dce3c847c28da900ba491c75e824f1c52004c7214e279d7a3c84347868d1e0a0a541948f3486c30de40e48063000a103c7138e311bee3bcc28f889900260d82718ce270db20de402e83611d0e00148b38b05264647821b0c45f0db201fc93281a500ea1a3c34682bf0182032c1b08da90536225c1394e29850a03648fa4361800a459c70e920301761b3c3e487310f2a0d84763854a9c4f1b641bc9265034a01d40028e211f3236a49238daf002639326d7cecb01b20a1450d46d980fe00143468dff01da36a436c8b77803e011497e82728db300140378dfe881f103c0d681c8881f0724031840f16ee1b62207c00516ee37ea130c00516ee37fa0e4c06324ca0e3413081c91dce3c84750805d06fe038c20781bb1f09072613081bb0391) (ReplayFast.packedGroup 6 0x195a7adc5fb012a0a5a7abc29f03e609e412f4f53836603f409f4f5186ca0b9c1994f4d97aa0d2c5b14e9586a63a527a4c57f0b413d1e24184eb094d3cee39887a69e6b15fc9464f31869a2832796c52b096d04b607b8166824f04b400e81269e430f2c25f4f11856a0dd2786c59f1e171e143df4f098ede1ea42cf863109493c1e32d86989e0b0f44781c49309753c061e884be9dff1dc42524efd892612e277dc3d70b593bde27485729de71e7c2b34eeb80ea01e47428485237e1e32773c2b506e53b8e37e87649db71f8c3404ecf8b2a164c0174ecb89ee12941d8844e9d8f077c0ec80d09d8314542b94ebd856e3ade0fc826e9d5701e40398e9e9d4f01e403b8e8c9d4b19f4750c7e50f7d3a7e23a84349d3b06fc1c64e979d1e1e3274ac1bf07153a3e3f286809d1b16042f74e85890a14a2741c05d0e9a49bc9029273001e08e273dc07908be1dd273cc07b01d6034235bc6b70b7139de02880a09cdb4d349a5839f03d939a6029822a9cc34a643a34e5d81c2035406f90429c9f0f9c726c15100d50d6e151837f06b5392632d822a9c8f14bc0cd4e4380720f9c0a893369c7714b40b4801d014138de02280a09c6703f42084e31836605aa716c5fb0899186606180c10c3138a60d981369c4f03dc0d5818302cd388606d803f0862022a70ec6b300d538662b886989c2b00dc0354e118b36195a706c5311c0f197434c4e038a661a626ffc01303250e9e1d483a70cad37ee3a783e49bef01dc15492229be71e443c685229bdf11b41f94deb88ae1dd26f3c1b901a1378e0198431266e36be98680889b471af4386847e9a37014c8cb4cf7837604da66ad201197300740374cb78be61a6264fc37306ea32561738338960706f45814c8d8a16124c3944b778aca11e25aac39307c92c6607a813e937311c44dc4b03857a460a559c5a70cad29ee2188088945f14c425c4a1b8aca0742507c5c307e5282e3ba93570d661d3c035800907c9281632c8698937b1dd490f49b9857a186a45dc4a3023922661ce83f290b70a4434c48218642056a404c5310d3108b68c4822c8feb23b403547f3809201ba3f8c39307cd1d7e3af86368fdf063c34c43a387460e8432b47e7809e0a4422180a28fbf069c3ba47dd82521f6e29981968e1f036401e82850e1d1f5e3e681388fab1a642d48291044d1f3633b83128f9749ac1f347c980ea489a036c05b00d91c3e039870e8f8b01cc41047c180ba47fa3ddc05d24591ee607387ca847b0a8411e46a780be1a9a3dbc07726151ece07084788f5b115c99247ab85464cb23d2c07925a51e8e039930e8f3714d48ce479980a646520acc45502b11e5e039938c80d7016c035406780b6019a0adc07502b508de02e8236811701cc045425f80ee097a0aec07502b9058603a816087cf017c1f3408780e6021a20ac07908290f9602f83e487d7017c1f543e980be0fa20afc07502bd08ee02e823a847f017411f423980ba08e2209c079082502260398088811b01cc046479588ea10ca131c07704c51e463f387da8f0f1f9c3db477d8fce1df23c2c7e70f551d6e3f9875a8d431f7c350477f8fbe1e1236bc7df0dad1dd63f793468d371fbc34d47518fde1f1239cc7ef0ea11cde39c87368e431ce439047038e721c0a36fc7390dbd1dae3d287a28ec31e943c8475f8f4a1dfa3abc7a50ee91d4e3d287608e931f543e047458faa1ee23a1c7d50ebd1cf63ea87ac8d531fd435447358fea1eea398c7f50f651cae39a87cc8e1b1cd43b547078e6a1d0a1a8c79906a11bde3cc86f68e0b1f243ca46ff8f921e1a378c7c90de11a7e3f8869e8dfb1fc439e46f58fe21bd231bc7dd0c6d1aa63eb863686a31cac1a840198d520062352c6a500311a8635080188d3f1a7c00c469b8d360062374c05d26f5105e0cf84168dc319bc8e546d980fe469a369c0532335028e03d80a28843020421044258102109213ac07f04e909b603f826c84df01fc13743358d1a0cd225cc65d0971028603d80a0813f01ec04f40a580f602922d6c65b0b5912fe32e84be8977197425d44b78cba12da25ec65d09791a2e32c868a86771a3419d43378d1a0cda199c68d0665041603e810482d301f40b4416780fa059a0b6c07d02d902e60d280b8800b001494e46cf800a3882366c0051c391b2e0028e188d93001470a46c1800a37fa351c0051bf51a760028df68d0700146f94547800a37ba2a2c0051bcd15060028de2889700146f54427800a381a20ec14703a110660d69210882f01d4079817302b501b62b2806c882306b409b440f8bf60a521c0c2a301c60dfc1694363835a105a191c5fb088909c62a0921b06c509860d8856f03cd097639a875682af00147014063a3f6018a05dc21722b9018e031931302ae4b2405d8e83000a37ac076806f003a0e0205dd3131d0a39e40d08e7f05523a04071837f057600146f592bd1d0202ec744805f05764c4c73f92331cf609e42e2920882af098403181571e2a001470380ed26263bfc7a986910d1e36a40378eb7052a011c0229277009609e47348e3b04ba3d32130c15704e2109c0ab827101da098419480632626029c0d2868f0d1a0de41c48da900de0a5400f8047008a49dc191840f05f24cfc39787f108223c847368e430d3a05dc4dc44118e0a3cc476581f31e91103e18d85d904910e060d683618612))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc1c6481d80f2223c8a78892901b211c40688b690230d3440846afa41a1abc8aa4813906217e4452480d903601e4039834b069a0d1441b85f910561f0c3a98eab086e207440683b910261a5c4328ec110c120761a58345106e17e441587c30ec201d403c8537103a149c431482b9d4e22aa40ec81b06960d3441b85f900f201cc3df87c30f0a1d4c755881d086d204e40988a2903b204c44f858126fa2072409c6971056204c1dc81e1111614542bd48678fca19fa406c80d10ce227c9c4c1e124e920ae41b85f91155206e40d85f90bee20aa40dc81b10ee17ec1a5882ea7070d2c419482b869620aa40dc34b270617ec43d8ea70b021efc3c2937d10354e0e4188ea70b021efc3c2937d10294e061738312a41b0454906537d842e16829bdd26708313a5e74b914ea6ef142c25b53758c5617ba9b8c029003a08aa9b7c10123590c061808248a6d707dc12450438c4e410c342536981be1a9a7c9c3851f251a9e72786a6a6cf11c40de8556847f07d411f516d867e0cf448650af877245b2817c34d069e2ce280fd01f205e42ba9b2c52b09714d8633386631bb14d767a485a10b0235129a3c033268d473e26d91cea6b7159423f4e3781d238da8bbc04722ed4d660fc8228a6a7195c1d1934f8b3200ba9a4c3950856104a36cc1ff0db14d1e06a8f7700cd4d0e2348556938703f490049a993524d0c4da821713854d0e109821513bd26a64cd89a90432267299fc18702d14bc629792f08c2b00841cf92b48c27184c06786149dc710c401f80db08aa0e4c7718b550e8e49bc37e8767077a13e423c4ee3886200fc06d84ef09e60ef477184789ad313bc27984f51ad148f603a805f0986069c91e8b54a67749bc1f252858cc215fc942867ea05340a433f52bb8b6a4aea99cc53503354cd629884bca667061405052c983e24b22997c6fb046d4cb611285aca37f4c0c38591bea03f05ec0b9901ea65710e434c532586920b4a98ec17b01ae022265bc52d196d4c6e32884bca63314c424984bca62b0a14045530f8fd21a12985c1f1046d4c063318680a4334864031528783ea1f02860d0c102ea40f2153c2a7250d4bc62fa8698a593093c9644ff19fe210bc7d450ab8cfa40a635487e0a03340648558177205140660bd817320314bbe2fd809d089d4bae7b693369c9f005c0038e4ea5d315fc2cf52e78d6648a41f252df9cc20222721c3931c854b7635c86ff0a053f8612782511fc14b6e37e83bca5b3177c11552d3a5a646a296ac25304a243ca3cdc79b071d4b4e3bc879c901317cc40451b189064b448d891a8a5a304547a352cd8d721d2c9b383e486b706841ad52c985421f02353c6a704714b1e13a82e706694b0e0d984d702714af60f892bb855e08e23aac0d508ba147c1ca842f08261d5412e88ed0e7e1b1c03583bf042a022a95ac12902464ace29984b68feb11e43fa8766a563114c2158413077a1cfc3aa52af819a030c0f552ab8186030430e52a988764a9e1cf8420a5474724122529d8a3e058294bc499075a195a94ac01f024508fe153823e825b06240965293868a2f42947c65708d60eb42104bff8e921e3a51bcbff251e235408a8a36a51f043c08b896497ff24644ef811117fd4a36123802501a14a163f187a90b3d4a063468698a4fb198433e527b892619dc32b52798a321ca2319c63305ed49de2c0859ea4eb14bc2bb51c5a4ea1cf42d0862b0c6619fc8e282f6a4eb1c743f482f70c5e19fa936c371057a1852935c21705ee1c7438f873d0eae168431884a6a4cf19dc2734f0d8b023c342f452658c02161c2f452638bf6027414b5261878a0f54017525fa20a44442f29118a4bb1e143e8525b820e0bda92cc1112419495e10a85a4a4ab041c25352538a2647a2928c2a70ee93bfe1d88efea49f14448f4524d8eae1292925c07b0046006c03e81290331491e3ab8636a48b10348a75053a0c2414c0ba9000a48701ec00d807f004a08ac14c523f80f601fc14b82930bf247da91dc515096d48ce39e871ca3ff01ec03f91fea45f1a5c14b522180f601f4910522d8a56142477e5227a0ba05d47fc52238b021682910c52f03c2065a90fc40d0bd1486e2068522a42b13e48dc520f8cd60bf2906c48309de129a904c40d0bdd1f7603d8023003601f43ee8192a4071a5c0cb45bb8b76195a8ffc5f5052d47e639e859ea3ef006c012822a8d63199417e86810d621fb28f8c033266e4c343cb51ed80f601f434b8197083206628f5c023018a04da8f4c66f0d1540760bd8173203940be0bb902ea3cf48f41f251e5856607fc12351d780a2028a8e9c205040e195a8e6c657040e0ce28e5d14f09e214e43c5879f0ad146fe03b829f25c10e861d084930baa0f7a2acc56f0ab1469e02e81f10d3546762da83e8a33701e422e8774a32b0ab40d49272843b09440f8821c8a93157c2a45193836a0cbc0b35191835e03428c2c1f904d9460e2c0915ca2e712142925171a2b619fa8b6c5810b4545ae216842b20093e4e7c9831ca2cf3a842f5515f8c4a410e35687e89f2719bc0d78f9303d53e663378f938a223e3e18b868a9f1303ac8054e4d88aa39341f44f8580663e0e21680889eff147c2094f7b80a604a27bbd30d010d22ee02088ba9ee701fc15a80d09ee3040c8e84f6d8d3e1ad27b3c0570b5608aa7b1c057005d3d7e2cb8f5d8cea) (ReplayFast.packedGroup 6 0x46563f193ed0f7a46529fbc259081630d460c93f70ec230229fbc5ef0b0230aa3b0c485013a14d420587bf0f861dc43b08e85029e066408384a90762206a9fac3b124ed4fce235934b073e206a9f8c02b004204a29f7c6810fc61dbc3c584a71d0a041c0a78198a7db14d43f1876f1d954fae29a93e98d1a3c1a9f3c81b080215ca02cc05927cb4f9419f834d14294f964f493d986862f52814c5870cc240a29e7c66f09cd4f2625493a98eae1eba528c275005a4d2a02cc40b2752016452893c9277630229e4c65b0d1a4f5c9ec93cf278245641a693c91d4a4f8e2ea8a669d4b19847529264a79f1a3432d93d9186a456460c89e9184613dc9e7926527c3175461753d9a7b230ea9ebd3d718714f7e2ea8a64a79313dc9e453dd890a13dc25387570fd61a129edc1b327a703f40b453d18c6a129a9e7c4850f7e1f0c3b8876127a1294602c840b14a14e0e1a68345144d3bde4f3834917d12896512938294a309649e793d327824eec1a68ef714a2121453085810bde1efc3b893b9094d3bde2968ef6a7b30d3453753d5869a28f29e9d3cf186a30244f48c3b0a5a30ac77b93d2a79f4f549e093bb27920d3453784f7279e29829ebc34d14d94f5661a8c09184630ec27b8c2b13d24f4e2c085ef0f7e1f0c3f287710ec219f460c862d27a33a140bc84a6a79f16042f787bf0fca1a129e6c7e30d094b6694b934a80b34e7c96c841b01864ea42ef8058a7970d3453353c9869a296a6ebc7bd0f9e188a3cdc34d14a1016634686590d3210f420580590f3617646eb53c7869a29829dfc58126f94dbe10b8f489baf0d345308a6d14ce160493287bf0f0a4df44d9479b8bb230e46158c2f24ca1efc3c28f4904160a6a02cc5d9186a1a3432c8699087210f4134919923ca4dbc093805900921024344879a80b3016420391c31bad4dbe040802f0456049c17786590d1a4dbc3388dd794d635f458d8dd7277e321408b823320d54bce337851309cd4b6632c868d0d3210f496c529da53a4bca512c34d068a28929e2c22b05350e2e0d6838aa78730d49e0c34d14d54efe58d82171b994ef60378408a5b30a6c9a5802104d24b629ddc34d14814ee608b811511bd4ede01782ef276b126c32b53b383ca15da9d8c4851d0a46dc25253af9e121f8a9d6c117022a232a9d5c05704554ea62e9939fa73e4dca9d3c34d143d27b61a689eca74b039c9bf53a38b0202ea3cec7890f394e86010822aa73f0d349cec3451451174e133939b269600ac010939d273e0a6c13485d304554e7e9cd868d0102025421e80d10d320d9c3208334a73b0cbc0b481ab07194e6e2358628a733085c8e25397819607aa9cac33d17a94e3e3008d76a71b19f43318c12979f4ac45e7538b8a3615ca9c1c9e506922f9a9b9c9e906922faa9a8c3db2693088c2d6486790ce1efa99fd33f069a0d1450e533f93ba0d245ef531d869a28ea98bcf0b0b41465631885ee9407280c8ca5315838a25124efcbe10692277a50bd315069a0d1450b531593ae0d245ec52f393c60d245f252ef839a2312966c1ff056609d2961cbd1068627922e9c629056e174c30e495f89e2257a958c34d25e5280e1a2834d067e280a94ec345069a288a93dc665177948f60f3838ca32b465491dc349067a27428cec3191e812f3e5e7834313c546564e98343177d1fd607087f48eab00dc3aa4df7834a37da036c0e100d94556070935aa25711ac9a5512988c248f2893c0e1259943c61ca92b0a09b01748ca441d81ba10722a4c4570a9139360708e4ca0830aa498b503f88b21ee211ec0df04793f7632983349d2306ac99f4e8b807a4c52744c1a7253939fe32e927a843b00dc10e4e7d88c6467253dc0db14f515660d885589c7714bc71d4de381b6378a3dbc2a90f6d1eb607287ac9c5317fc9a847ab81c61eaa3d2c45f0f49227e01987a2912b14ac91d430184020c02431c453269120ce0db9342905f06dc0b4482d80764c7240dc53525dd20560d68138901b03f4961479781fa38a238bc0d50f2d05b603a80791d16466474480771cfe4c4c73e93731d22192c321883281631a340b6802b02d603349a581b500c502be2fa85f3015e030c41740af8be64d32054c80d108e01e4039882d10c6225444f904d102a4e0c039807700f240fc40d80a9000602c405782770bf20a34453903520823a9c10b82d50f861c4438b875311da1c3421a806b08fe3e9c2af84072095205644a889f00e601e42fa85f1108e20541139034902b17c42fa8814913f211c406889f1fba4e0a818c39f09793f762f88847101a227c44a881b085201cc03b8fdd269a033c137802d08493f761138815206122f62da86a6912b211c406882d112a218c45e834b106d22f640d86970d261a3c0548003016202bc03c807300ee09dc2fc85f510b60a3c453912b21e2449c75382170f860b543a987110e2e10d4476870d00d611fc7ee855f080e44a244ac847101a206c214889501864d3244ac81b0852227c417c8950145205640a8217042620ba44fc5f51179218e1a58862912b0084212488f8d2e3b02416c80d108e14dc416486588e2207e15b80d0902b207c10c8814906716d42e888b0905b0d2c431807500f2219441985f1105e3a9c3e187610a4e20b2432c07500f217e42fa88a71d4e1f0c3b085271129218e45985f51061218623a85669057)) (q (ReplayFast.packedGroup 6 0x4dcc29993f717d630646118921039a472c9d9c50b18251b6636c8332a49b0ce419a82b504dd197e02c924d0cbd40c6295938920614936a008425005a4d34067846b280a09bc7a8924d280a50cc2c0834b280a4ff29cec34b069a2732996c52b0aee4ecc25e81830d3217d413794588cbf512421283ad0756016432e932d0b020d14346939d0cbe199432b82e7189d4e7605d8ad0a65b5124212834d00b219749ce8533068a4cb4a31c5f52501512e88982531fc94cb69968b6ca8930164a00c5f3280150d61738e7ea767033429593b2a05f40bc4f349cb869a272aa18c215153950468ad867ca7fb2d3c33280bb15094fce3398656a767030c9d9532d8be24cb2926c5f1289501669fe943100b249322e9c0d104de0d9c19940598ba60164a1245d38be64fcc2e99410a7e717cc9f9543180b24d34604846b280a5092a15c219289150961a58b82a80b17d431453fd80b233a41a2924ca7df085c7595171a2e249da74bc4f11d2d493602c8c08966b50d459a4d85a49a1eba4ddc4831b090a2614489ba96eb086410b8a7493775094a184289868a0d344dd40af87724ec202cc059015e17d41448b74938f0d2c1a689c696eb2dd41a6940496eb509c9fe428980b217d42f98697015e17c42b984e908160a241a58345069a2dd49c489cc85132fdc6158b3b18320ee414440af8bc201642fa946b00b217d405785f10be61a5c205946d269a033c212802d04de50aca2d8f5128124e0ca33946309ee0d2c5a7866527dd51b661d8bf71856308c59d8c19077213dc144c485094a0a243b98e8d0e7a09fc857542b869a50aa02cc5e100b1513608a84a6a7fb278c59a938928690166a26805927fa501661a8a6b271250129fec05927fa51ae61a941386962e929fec0592896504c6d88ddd090a4ff2a2ad40518694f9e346916080b3178402c944d27ce51aca2a4b73868a2dcaa35d46324ea0784a2b546386962732a2ad3e700b251344f4938928a94f9e02c944b0a5a4f9ca0940598bba016231ec34519b50166a2680590c7a518a855c2df215551a61dc8f088fcb08548ae463d8c7a50243f2946786962ea23f2c4850816519c3f2938386962e523f2c4f70696273429a92810c824e0c3c687e524fa175c5d0538389ee3a140a79429066a2d3c1a99382a8cf50cc1a58b9516f613dca32543386962e7aa04c34b172118f64f48c2b183230ec611848509ee51945fb863d0a6a4a0432094090f1a1f9493e85d7185d502627b8c192332102c742914f029e304c0498339066a096436c83671ee63a3423587bf28121f94a195465877250bea1787730949518e02c945a96e70d2c5b95461868a0d2c5b4545f868e2ce2a2ecbdd068e2cb2a2dd45528af0d14a2b5459993e46baa2bc34b16e9515659d834717d501669cd934d282601649315453868a342aa26c34d2899027e075809ea8a30444490544f8a5a15caa26c1712896504ca15544ba7364d32a24c21315d5511e594834f13ad511612c8e8ca84350843d7544385ce3d441b28671062a1b641895441842e2a12144c3b9051150fe1a789cea87b1cc43f0543b8afe19848ae543985be19a43545437842a2a325d1cba3069630ca5b6c34b16d950d61a38be4a86749f461749bb869626eaa18c9b5068e274aa17c73d24ed50b62ff862893970d2c4e5532d805a0084996542b869e2ceaa12c349284926fe1a589be8f870d141a58b6485131efc3e187850ea642bc1448436a8530b9c1b28334a84f0d3c59a4b6f86962dbaa12c34f16494cb61d6839f2659508e02780a0a8431d5c255531da63a300aa0fcc01283b0d3451c541b869a28aaa0cc2171341505e1dc91a0a82b06ac0d78336a8270164a08c68d052a0a5c9cd843d10b64d2c320802b06720ccc0da816890874f04421540f8baa22c2a06c1c7038625faa04c6730ba1500629893ff8cba4a029fbc08122a612dc25c839f023e00ba9c1c2df0d613bde9c18ef6a2cb24848b28bbca0630204017812320614c5698a8a1ea36b46d429453ed80564d2a3b0c0f70245016602c8535013a1d8452893eb23a24fb40cc4c97867e325a9f6cf7b05354fae014802b04ea033c9a54a51819603345284ef38f163bca647c33f191d326619f8c9899370cfc64d53dd867e32fa8cacf7b23a206623b0c05927ee4ffc3b094030ec24fb49fb825927d65002765c345129d1d86a0493ed27ee096420587611d9636049ee87bf0fca19fc3309194a7bb49948cac5d51aed3b2e12c8d710b023a343df878526fa2bca3b0d38908163b2c8ca876127ba49942f7862b281a13dc2ea8dc0a81b027429a93eea7bb371c9ee8115132d465604e840b1b4a13dc8ca86849d97102c76587611d1a17bc31591c713193b2e04e85351b4e36942c084f70bde1efc3f287710cfa18b47655409a8121a3429a8a051b05500620594011a01502e1a28d14a8134fb4346853504b22814a048db50ec2102c6ef92650baa3762a04c68d0a6a281420594090ec217bc2c08dd2a8131a3429a8a051b69501e16f82f6a7f70f3440d53eda7ee4feca028d7d013a36c4a03848527d9501e9c48dc4a80b0d1468f53ef890a4fba8e3c115238d500e1a28ce8a8031d841a285ef0b023452680c3451a014ffe9f98058a7fb02746e293ed89ee4fb434253fb8a6a1a345028ddca7e74fcc31453f9863e3aca9fbd3eb27ed) (q (ReplayFast.packedGroup 6 0x24c1a585d2a9ab024ca6a84fd1241535661a94d51675535e25c8183239953562c08093153a08541414c17842a530a3f2c5810fc90a0e14185a0971f305c5c754d38a163bf22e9c5d322b553465c88485167642ac5a754cf953a0d2c54254cd86963022049c0931752024c1a58c3aa99717cc2274ce7868e339aa64d2f508f11e562068794982f0d2c60b54c78762111a619cb73182d278e4f18c32a61f1ce435f42838e7a4c3a13fc2830f9e1ea43de922304fe52ca8add15b0d0953160fa91bf853e46fa855c6652155530e33e915ba2b6488aa5fc4fb09da25c2a5dc5f327cd527e3bc87e0a79f19ac9e746378cd60b7c31b53cfa79e149236cc2e70db24e02049c093172b2e541a58c22a8e700a4a395459a8b22f7a752c08101a1371e7528dc6a88717842fe54418432174aa18c2df0cd61e4212bc14f0329024e2f88b8d0be2516c049946b0b02510c32c825706962d3c48382df286217841a5946b0b0217f494094410a6604545c15431869614d4a189441869647b454282f724664df2a18c107022a2e0c381c50d1df9095ea359443177a095c2f094ba84af2cec8f68a9d0596488c3d8870304ae08cc2ec8c2e812717c40498b8d973e0d2c6154093a8b6510ca5f8093171946a67a9813b00520bbc9264b8da8d61604a61943106962e345a7890709160b7c335875f235150c66098bf7091610348a7949e8127516c32c93e72886024a8f6c5d3069650c22e9d4411675024e7a9813b027a47b4049802905de032c06685d2a98714e4a3f834b171953062759416a97f2e44a5ec34b183152ee61c834b174d52e6299945ea62f0b3c31242838b02189413d8283262e52caa3ec34528f952b6a568be6a96f3454a5ac345185552ce2c085eaa963180461751cd8d1a473492654af842a238aa56c34b16e152ae2c386690c02518611985b8a79f4f3c265455388d2154a5ffcbff0bd11276016849ca88b12a49d492768867103421951bba3762db65b68be0965b0d1c1a28b2c97cb278c5f253b1881a0ee498293b10ee6053c3a4944506715176a30945c966b278c59a51bb868e46eaa54c31724a51df6245877c96d32da410a8ac4a94f1a3492683390052529a3bec5390efa4c22a53c02d093a474aa52d3a90b49528e0ca819729430134094549f982624845de947f235110d62b1843490cf19844339264a93b0b3c82152d3a5a6159a8a7d3cf229d526e234934ca933126432b54678daa1d1aa19c01f005204a2a13c48b0a7246a2a12d3091a66524c6ac5375860a0cca90ac40d24c93c4619c8f11066917c62ef85f09d4b18046e046a588d210822f8c6a518321a9461d94270d4a308c61a85f109ee17745fb840d18723a949f04e8f829e50ca2f8c5f118112dee08a92148d4b519c35294088e1307cc350870926051a96a138171284a1a949c148358d361cec1df46a5869613dc242832128ae2deca4b9413081a20d45a782df0cca3a3c34087e30ede1f6425284a70b1a163c41b878d0776043435293750a461b9429d815aa6eb0d2c242915717492dee1a584f7090a50a47a8814f04b22e945bd840d22ae1e343c78e8f0e924dd2a12c5f12849525e1a58b7aa92b06540cc80eb0145524e24291569ebb196c2c88f5ca2cf459c33f516596e64592a45cb73180d1f0e3e1948a87b7466427340998a6a17dc04c83db089d52466b584fd12d9523e1768332a91b0b7c33282faa9172ca41a38bd8a35f03148d7548980fa2e2aa43d3e9066509ae104826b01a1521603e80252499520e3328661190517c61e885f0a9030d1c590479d8b0e18042f545278ace1e7429345f18bbe17c2a3fcc190a72304a2f8c53328de17c29c6c47517ed17c62f894271876302c9c6547b95120d1c5384c0ba8f6245c27a8c0aa71b30ec611938d0fc61e2c61a8c1917ee49169228c12a8fb2cdc1a38be6a8f713f42788912a8f349340ca8199003e07740514b8b866a0cdc03f93e8920b24142798b8aa8ef01f403f8336a8eb02f406281eb0fb951ce0b2924ca8e3030c2a953e985da0bbc0175377832a066407581ea875f0ebc0174ef3892614cc9bb45f1a7060f449f49473281214cc2f884e9096e124c1a58b8d09e6241a2f8c5330be20d2c5d28ba9174e2deca2f8475081a3bcc5c645f18a661a342f89470a8e74fa4299868d0bee51c61a58a0517514fa61e894130a6651c49f4942706962e9c5c88b7b08ea1034779946f17193bce29c8ef3229d51c629984e909e213f425b849312f551be2499376a8db053c8ab545f8926143425b53e98a6617c49f451af819606f48d7545986960d145b55449829e14a2a1ac2e7066a058c0b28138a86706fc0ca54278cb61a342fb91608efb1e343be91a8a7ef0e7c21251cb8926472a9e7c77d0f192dbe0a7942880b32dbc02c8c3496df51245b7934d08d650125b7c0592825278e1a28b6e938f271ca1389e2a7671a34a1a5373869a297202cc5e100b1472e28693ce80b3016461d9449269a11aca02805928cd4596a2f8be8a06319d42cc86568cbf086410b8a8280b3512421283ab004200ac016934d08d6033c32f80590816472ca02903104de3d449b9853327ee306461191650fc61e2c8a793b2a6e74d342359405265b2cec1a789e8a3975124212839f075600b49a680cd019e016432e868d01024cb432f9449084a008401680590816) (ReplayFast.packedGroup 6 0xf92a63c56103461072417c0fd105d52f61c994ad89460ef28d3c0df00d538761288e1c846b08d42dc4e1d806e469c70e54a7880212f27b6cf6d00d55266a59820b2917096414a531b8bf24c6c2d6512788aa449a820c1a5208138b604e8e2ca6a317ec9a84efb8bee3bea91dc34524753a2e06c8e8aa42703d440a46158d1a484a224c3ab0c29111e2248697088d1f2e2da87cb257552263d485a4989714542ba45118a22312aa42c0910535113603d808108994b6692a92d8993f01f403f80c5018e327ca445481a46a1ad2723c1e11c8d51f624284a8a8f348c4031539781824e5aa39c1ab23a151ae0cd819701ee3deaa29d34d00c54d8601781651715354633b94989a4f4d846a84b9389fa349a482c33d164515064828b92845f1b041178540a8871a345965437867e3292a09c07d00fe0ce29f5c08128254ade1a29480a32b06cc09c422f845e4adc13e86a294f700fc53d4a5194a24fac8ca5435836a4742a18c36506354afe0cb819b00fa484c07b92bf00aa018ca09c39f005d4ff62128593073e16b25abc34b16ad4a7e1a0929ea7eb50a418d53b5856a09d2909c02d0052474490980cd27634d2c0315395875610829c5c313037204e264dcc9b068a4e5231ec63d17ed4e0e7f3913104a644529a7c0bf27f9357615c824693770af430e497392e626ec6ae52d58cea495432b4fcb806a4cda55ecaa9157a0d545684eff9dfe3f2c96a90ec99172f6419f8c8aa68f040432b4373818202fc1b952d98cee4ed292ac2e924a94606181865696af0cfc5ab4effa3023bfa92ac2eb005d473615d8246a367514c61151af8c5a1292647cc8f17bd46a669f840d1b49460612a824f1fad3f7e2999153005e047c25c4f99867e2af27c7c34517ed3a967528caa9e43253c08a8ce89e2325f429c897a9dff441c96a8fde9d9701540944c9999320d1419e8bd2993332645f44ea5867e302264dcc9b17d539b607c80fb0cad38b629a8e2c9b130c7c1894d7b8d1244e26a8c6611b292eae1198baa99cf077c6914bb99d962482596c52f0d3125be59684ed09f625ba59ac0930a5e058c27491b328b52cb64b084f51aa1106e8c08e6d0836461a0ecc4fb120d058e049816303b21454049888f8a5e46ca0ecc16303b2024c29786551af612e417384190af517f667b84e683b335ec0b1865d01261a3429786990bfa2cb45dc8ce703b2223c2ad846d0d0a1f8c3d48b35180612fa596cd7b02c6024c2978b2d23512ee632e80930a5e48b4249867717712cd69fa8b34965b48b4596857a9af7058c28a809298cf09646334bb9977247322fed1650bc217f2697c285268d339e0498ba38a5e15ea2fec5fd22c92cb60ec81831e2117f659685fd0c920b9c7c745fd812614bc5968163174615ec049852f0d1a28142fe8d2f286a0db4338865d19ce535a697c0930a5e1a349a78a0499cf0f2c9c584bf239e300e97b84089747024c0b1852f0d1a281459685fd18062e8c2bd4c67881617ba619c0c1017e0dd2601c0931e2246bc0ec92749773060c2bd4ba383063c825c7c5810bd12da62358ea4965b024c0b1851722c9058ea35945b0b02058c58c8b2d29a22c645968093297a2da45c0c34b17792da61a581e10a5e38fc9c48c130a6e4952596c581299a4e0a58cc09313c707844a0c365071914461a28bb884d751f4a5641df868a30e20b1c16303be024c2978eff04d645921b3cc0319c50c160f0830483bf024c297944303bd0c16297941283bf024c17386490a363e3a0b1c1df1b122e8c0ef8d8902c62e3c9d88b7906962fd20b1c16303be36240498b810a5e339c135c1e11c7d077e0b181df22ca024c103c1e10a5e38fa0efc0930a5e14448d987c306ce2cd4049924f044e19bc2888659012614bc346857b0ae6077c0ec854d25b2081c0c18185088e0ec493b87af0eae4c145968b6917ba250408a907a840f521419a924d06720c14103826a86cf3e64049416382c636241b38ddd1b6a4ec46a7436782c636244f18d571af634bc2c08367029e35744b9840d22ae1e343c787491d1a09647a88c672862301a1b3c0930a5e0cd4a3c942906ce2c624f1d48b186650dc9d889e2a86f2de41a38cd8965350dc5944d899b12024a0b1c1631dfd517629781e1279f10042bd4effa2ca024c0f0852f1b3a360c6da8483271214dc4cc9255191250a461d814f1dfe483292ac4830cd64f3c265814f0ef606543b7925498070d1460151b7a6aa1d920b1c0930a5e510c0b18b349dff46dc2924163812651743e181630ce21214297938b282614dc0d88f110ab6053c0c284690a4a111c77f878c82c7024ca2e87c3090a1964a5381630a5e4e2ca09855b030a11a4a63942ea8bb024c297945d28870784a09c51b0af54ff6061855a9b1314bc3469443140925ce242848b1aad09fe300827e8fcb14cc25c45f192fe13d46c445d389e2174a049c0930be22e322e9c4fd12e5024e0499413186a024e2e982e701261f941a5858127f91f9604985d305ce2cec5de86650fca2a729c1d4d117054d3e64685fc920319cc32b85978b2e4d3a2e9c9010ba64e0a9a9c4f5131124062e98c2291f30f1c25e45d38126174c27b84fd09d253541a588fb28e6521434688f90cba14cc2498efd096e04841d89285120219cc9a948fb89fa13c447d45d38ba6504ca6a4a75868a0d2c53a45d3a9aa)))) (q (q (ReplayFast.packedGroup 6 0x11549ad555d831a5562aadc05707bd47c606a91f0aab3013409554db80a2196c32e94daaaaf10ac8ce85e52a7b1d949aa8414a9b70e7ca9e53f98cb24fe28cec42b29b536e654a833f156d308632c919c9617196418f8e62947f038423f8733266d275e19b86590cba28fc4eb84eb09e2301a4ebca3f0cb230844eb4a3f8cb6196451f89d709da36e410b8b0a947f196c32c865d09d613c451f4c2189da3082aaad2f508f5554e32c831f1c01553619c81b50665514646b8a39022a27829dcd3b928a227a2474c8e92a9a07340e289a0aa9b2b1c0e189a691d323a447281c71181551e5448b75159110e621c94e8aa6f015407a8128a857124c9f952438bea490aa08c4750ad5489e24184ed094d416e2fb9226a03f407c82d47db80f601f43ed52278a620f5c2264f0187a251ba5ffc52b0a2a3c02291c40d17fe148a8b0c6552825428e2fd9160a0af489c8275021a042428c0bb905ca033406482b4c9580fe01f464a53ef82ea07429e9c74f20c94d264e9937d13413c86a089276905720ac14b4f078bf23c1a74dc5f907ba4d226f6c65b1adf17e49404d639e2e0fdc78d4b29877249da574c17125bd29de07080df1e4508ee0f88251047528fe6b7821715e12766530821713651cb61a489d886bb1cb432d865d06ba29da396c65b0cba50aa1aec21716f90cde32c8f2102860cdc74d831f06360c1c1c643379e420cdc27d84fd028a050c083865b0cba1a4c1ae80131b521cb44eb8a3f146e0a6c32d865d1352043c5944a3f802619640f0954d063e38e41ff8f3f1dc63ce24ebc65b0cba3584574821717f91cb607695550e590d762748f21066e13ec27e81450286041c32c865d1c020c7c1ae89d72aa6354c204865d17fa196c6b08ae9042e0fc4a1d8d6293af3c840a28e01066e13ec4eb435d8cb23c840a28e01063e0cdc27d84fd0286041c1ae89d7835a196418f865d147e275c5fd93d327ea37a40aa8bc2947f19740d68659063e043c9e9833f27ea281a1aec65b0cba554c6b08ae917fa085c6f64337828a050c083865b0cb2197451f93ef2a6e2bc46038d6f042e044caa3835d03ba0cdc3968e091bdb37c41138057045600b40fc926307bd1cb60378da900963ae21aec6951bda066a19bc3790cba1964603865b1ade2bc410b95551c0237c418d838505f238141ae8185264637a419b8df886bb37f4151865b0cba19646038d6f15e2085c6f8822704ee05c46f080d9010e0cfc35f872d06b955560098da91c560ffc75f8ee31d75551e32c831f1d3653dc70053ef820e196c32c865d2aa6553418f84a31d3638045788c071ade36a49f74a3faa8e28faaa6c6592aa60c7caa6555383c2391c6f6c0131bd9553679b84051c013c86aa689210cba25b427b8989022e237c274865d2aa607841a28f20aaa71a542bd55518d2a15caaa7c1512999553632c8998aa970bd4a1d554983c215d2903d2070b3d551e32c84fb022a04444f35545855e0a84797554383e255061508238aa7f025414d473ba4521cea8b7c45522de5332a9ec43b07bd4b7e06d94cd085a4b7aa9dc3f71e6d54e60709330aa6f196427c8115184154d66b184fd12cd28fe32c865d180e25ac0878a3eaa6713dc27d8980aa6328fc08a89e6aa5f13dc27d8984849b04dc014824ca97b0104a5e4f119e222622a30c66928c1459e2c3860122cd380e32e8e0287570eac9a5514d8cba0c4c0dc93471cfe04e26bdcd7b22993c267848edaaa5b09a419c552b830e2502a94c0ed03cd549e29883d7096d4b6696c802eaa4b196c3f784430bf2475aa91c56303a5548602d80df053e3a8a387c37f05461c3a951c4d12545547e3318539234552662999498aa3b01548cb551ba45a14ac284951980aa12da854c48b2435429e332867ea02b42a48539014a6f31bec95686f50e224de2a8bc533097942a60bd9014917b118c45e506981aa01aa832c1a101ca4d5a654c2b704e90cde12c814f06520cdc65450638a6212fa80bd01702ee05cc8135017a02e05ec8545057a0ae401a82dd00d20b605d48345055a0aa05d48315057a0ca05d482b5051a0a205d482f47cba00a3fec803846303e20e4c3e55015a04a05cc80a50a782ee429a54dcb11153608645415515842608546144bb5aa2a2ed41098b48aa2b085c10a8b20aa2700dc99b551183a61c4e3788712aa1f00a4091550da31239a2703c52b1c0d542e8e9826caa1307fc407533da67a0b4aa83c2a31ddd54162df8656aa0702c422555018de20752a7fc39708b60f9aa7ec033266d53ee0dd813ca9f301dc14f827923e91c1e38386c6a9ef03b40d681ea9437039450d54f583fe0acc12254f3a902092c08080cb026d53c612594ef819604f29bbd377035a06528cac0fd232953b60239196a9d7011c0944e8388ce0e941f947c19d060f9c00880170f8128a6a758d0b129e071451454eba9d6296c0e18988a9d707340e388dea9d30e7c352456788ca11642b3461188ca1842a73c05d05fd53962fa8294a9c703d409d54e18576092aa6fc1b9027953763b7920ca9b7114c23d4ec18a563b0292ec62324ba167aa4cd153096d1d262c0873d0e9252642d04dd79bae17a21edd18707b54fae02b93eaa6d30a849b454d98f521dbc2d294d785ea12a2a6ac18902d14d7e02d935ea9034724124415d82ba520499b54d188c22d52a66c45b072e) (q (ReplayFast.packedGroup 6 0xfdc8068f9b200a45ac2af839500721ecc3fa876504a24d547fc841503f217947fe558988b2402aac3c33323a1561623185b507cd55ae12991a6a66320bc23c51dd825e402484f845308f13ab606e8897828e4cda033d00b00ce115cac24067a3ba402c09793311f36225c0d68ff72ad6401c0338ffb00ba06741568ea30de206ec80785632b0e07541fe8eacab0f0dfc7ff4ead83763ab48075331912e019c7fd95872ad6401c1fb9005201604bc0338ffb00ba067493988ed26620fecac4412f81c203940975587855a4772abcc3f7200955ae80580671ff601740ce80cd019611540dc81b3037606b48018ff5201e3fdc156807501ca49cc9378a7f0c3e55e4261900d2b0e4044ab585af0c35561e80595911f36019c7fd805d035a3fdc072845503663fd403a819d0372400c156927311da49bcac385b5266e00241f3557980ce3fec0dc9003055a06740d98ff500ea402c0d68ff701ca06ec807805d14fe187c22a927324de03340659578ab23402c22a81b31fea01d40ce80671ff601740d68ff701ca06e480182ad24e649bc0dd900f019a032c53f861f080e4034261957987d239f42d7861b20214a8e2038f9aa3bb06e4801489780ea06cc7fa45cd81c6037c097cff704e63e6a033c0671f36183444b40678196389471180672b0e562480890010612092cabc85cd2545019e09781ad1fee037402d81bb201e06e480191dd033a019c476860d29ea3ff4aaf830d88ae402a097c0cb018a3894711803700723fe480281f7048e091433a830d025e3d8aac7c5cb048d563622b935eab173ff47fc8fff052609e453948978196091405f8896a3bb02fc06591dd1f3601bc00f860d0489477606590012b160c248ee558b9ff244a612a8ffe9d5b02fc06595891f3601bc00f900122523ab47fd5129a01a56247cd82731fee06cc7fa82ad028e3e6c202900507fe401c80580e52251561eac39589a01a051cac45587ab0e56260d68ff6ab0f032c7128e232002561c7fd8309049655e412285c909a24722ac3d58707f6401c06e819d00b606e480182b103663fd403a927324de5624ab5c4012ad60f9aac4c5b507f6401aac3c4652b0b06ec807558381c24d7aac0c06f1f3555fe23783f2aaf30914014813aa6b7114c1ca84148f9709cc7fb80e507c2101c202900d200a1f2cabc935b0c423ffaabcc0430726039422a805f0ece1c349378b5507ce130426185af201e47940dd8ffd00ee07cc15586a126ae03c4abc813eaafb0e5c1f3427387fe401c7ff82732acf11548054273880a40141398ffb2a12559c5aa874d240a0d8c17c957d03e208dc1278ffeaafb36a47fc557b8ab6403a9d2c621274955e60d0830f861e400aabbc0ff268d482e905806aaaeb130409f4e33834e068c7fa8e331fed55ce271900e94ff115c53f5571a3a609d2ab7c1a105461dd20b3cff50642059aaafc077055249ca7b1c3a31ec501f6072805f08a601e47ff95092abe1d9c93981a10346067c801900f1fea03f403e935b0c76403203ec07d0c3e18848088619160555a60dd8138aabf49bca6684c12abe067c8ca8ff4aabf542402f807908a603943ba8763080e0394229900d2abe2ddaa84c29d053e0a841528ffd1ff654248085343849e07c4150845500be039c238846b201e402403c93431fee068c2b187750ec6115423c955f880a45aa9a1c07908aa017cab4874d24de48149398237034e0be47198ff4849b017c7ff80e704aa00dc03586b3245248e41268ffb054207c4157823720220be4238846b201e40248cd94cd034e13047a98ff4849b3ffc0738255006e01ac35e870d0d761c54359922908a24d0c2d7956d202211ac8048079299a13041269195061e3fd480181a52abd55b67ff825501ce0a9431091e505aa09e47fe534388a2039c9c2900908d64044310827b84f611fa3dcc0370f8d09ce3dc827320211ee62ff900b1ffe40442319567080a40141c983e524de1d9c0d684070c42039c3dc900d08fe427c2ae855f2686403aab5c393200955a6a669567898206b421147c781c201aa3a8cf931ff607dc07387510ec61f1c937846308fe09ec2d782490c1b0c24800427b88c605649c283e904f6402429f860d201d0eae23483aaaa230e5c1ca900707f24012943c077250d4dfe12793399ff2402c7c9c5b508c6039c31082af1f36101c6d4900d1fee4d6c3b3926f07ce0fa41c8839704f6130c804900f08d21d642104c338b6a118c93792ad07ce005c95d42af81ce0abc12988bc9067270c800482f8852107a3acc1bf033e3fd499c882e8c1b067431080e708aa18341f3926f0ece1ee423f84290aba1a94419802b1fea0694801830f026d18361c89186886f1704800427b80220a9431080e708aa017c9ab937f0e5618341cb83930736005c00880e708aa017c21b87590e6a17bc13d9241067a46fa2e0c19d0b823fdc20880fd027a3fd40d29003070a30cc7c945c1833e1e5c7fa438187020dfc0d095108b7717042dd5565919a234c27b88dca0a72d441a08347177d405680a905289ab31fc68a83551989133e26a84cf0cad558e26d84e12391173e2e794e0aac333a468584f71a4945b69dc896c96a30d141a5833f16a124d68b68935068a242a84ed16b2139427eab0909f085e402aab0c43108564022aafc2a326bd383e70494db1c1d072632d81c8a6b7) (ReplayFast.packedGroup 6 0x47948e68ffd20221884aab45c9806e034c894806a8b83008c90090008a930a84011806711da4ab4355816088bf1af4741882f2ae51056184936a87d704e409b84d109b246021bbc2f908210cee260832580461052131c1a32335097637788ed1d59001e00392a2848b11a48bf4007800e01aa0b0c2532ad6001e00382368047203c078802b01fa3fd403a82450046097480882bd056e0aec7ff90031ffa3fec2e6832900ba0c940b090071cfa403c89590091d1211749124161848a097480882bb1ff60ddc15b8ffd003a03047ff83eb0dd20be4033813d048a097480882bb1ff60adc7fe81f5101e00740608fff07d6017407e8ff5057a400c19485cd01fe0cec0118075020203c40148e251c46562c13181610dce1b943858ea30f6e118413b900f045213945594263848a097480882bb1ff63ffc407805d0b9a008c07e8ff500ea098cab3931e84c7091412e9011057a03fc07e82b706763fd48018ffd065200740608fff05763fec1f5958b03ea203c0378f9b019e00ac014928b0dfa1edc131827704524d2c2ce85ab201240141cb840d00720efa1f5c2532b010dde122825d20220aec7fd805d01fa3fd47ff85cd0046033c03a880f00564ab4a9e9272864b0974808810101fe389471185ba84bb3ffc12e8ffb005203fc0808e251c46400418482490b92541212ec25d04a64dfc1bd8f9a84bb173401180fd1fea01d412e900f08ca0c947cd837706f70ffc80343778b9a16d49649338864b008c02e80fd1fea01d4407927324de4b849028067064a401c2da92bb0f76005c17c936d07d50c9601180fd1fea01d4407935f007255e212ed58900ba1734011824501fa3fd403a810101fe203c01592e10e2a481412e9003064a3e6c1398ff70f56188480543258046017407e8ff500ea203c9398245019e00ac1928c33200d0c9627183f30b5e4c8212ec0cf056a3ff40fa92bb04ba401a011c245019e030407e8ff5020203fc407802b004602ac0d3819f034a403c7fb9003160609cc15c90111f363ffc7fd825304ba22f4803425d9c4a388c271918b07e50916122900904ba4fb2122c3252022117c011806704ba0344069837b200609147fd805d01fa3fd403a880f01e21a9c80385490266138c1bb900f0642069c9128e888a931a9c80383252022117c2a4802300ce097406880d306f6400c1228ffb01fa3fd440780f100560fcc2d785c12af51a9e1929011048a3fec2da85490046019c12e80d101a609147fd80fd1fea203c22d87c1033e3fdc13986a71f35170602e8075034e1eec75182f90dca20ca2a4c2451ff6152480383ff23b915261228ffb064a1e94808432584ba040407f8e251c4616ec30e425d848a3fec02e80fd1fea01d440780f108a215242e08ffd1602097480383250f4b4dfc7ff425d960209147fd85490b823ff4228805d01fa3fd403a880f08da119c237900f201240440d3851f26ae09743d2951123bb3e6c1298ffe960315242e08ffd01fa3fd48ee900708da119c237900f2012404428f85e5160147761228ffb0a9217047fe845100ba03f47fa8075101e03c48ee8325a02211c4235900f2012069c75186e5064a3a228eec1f508a203f47fa880f257616d438092870e9e069cab1900f072e11a480445c186f6400c8ee9001060e17028eec451048a3fec02e80fd1fea01d44078e251c463a8c93986e524de477480892c708ce401c2da956307264014015802904de10942fd932aaac711441f352c781fa3fd403a880f08a209147fd805d1d461b948ee901124e649bc0788029201209d41908e89201e11b480385b52af94776078802908e211ac80791dd20110dee1bd810101fe389471185bb258d54f622d934b20114b1e015837b0a9203f47fa8075101e06941228ffb00ba03fc96392e10e160d4c078802926623ff40fa8df7069e1eda963d2c7201e11748959008a58f39f4ab390069cfb138cabf437b86f61526097900a86f7404407e8ff5034a09147fd805d00ea203ca9e95631d4649cc382926f06f613042a48e7d200d152626080fd1fea069427184d7201e40342a4900a86f703f47fa8075101e06941228ffb00ba558c9ab825d25c24814963900f06f616d48038e8320120fdc805851f10c640121bdc353048a3fec07f80fd0052019c9988ffd06f608fa963d563005637bc80394fb048a3fec2da805d01fa3fd403a880f034a4b84902835300520be411f92c71ff9558e232846308be403c803900909c63a0aa9ec0672a7a19cc33a813caa7b16bc80880fd1fea06941a982451ff6017408080ff101e00740148e251c46195c2c893311ffa0cec0fa83292a7a1edc13b9589250e08a47fc8215198954f603a880f2516562498f5331866a09d2122c60d04894776744832104e909160148244901f477414e8029048a4774407901105620c3a407d1dd053a00a440751dd9ff60a847ff48339d120c841bb482f8abe115c097870d2661133e0d381a91fea20cc801441580ce04e2101c05b0abe115c09787750ec61ecc41791dc840310547128e232ac6403c1008203099e40342af901103fe3ff41fb900523321164804909f23ba17941ca953c882b00b41f98e832afe114423690092022403c20a8ffb03fe3ff42f283fb07fe0fdc8068f9b200a45ac2af83952a7a1eca20ac46d201e114420a4a7f834629fa20ac3fb07fe))) (q (ReplayFast.packedGroup 6 0x115423d47bb807e0ef438380888f5713c4a6147a589e24c023acc227045617d49934751867e2aea1d7c12109660eba385c47113751be60de870b26ce11c437c470b8a5e4d9a37bc14311751bb61ab859b23564a52374c34f06922daa372cfef085a3fb235bc033007a00fc7e640b7a8a202dc0888117123502de4b3810f1801029607580a4815b14043c0877f24521bbc1f280b7015a074212ec25d298d1aae0a18a1b0dda22ea353c45d1efd18ce3e3845525cd183e029804f033118361dc94448bcf0afc4dd83328b9b03dc0b445c981ee17060d581688b7f03ac2a9c04d0141152631c864322e9133e26785491f820944868454984aa093c7df44cfa18e3ef412990c4898f11d431143ad875a1092262c7a90e3618cc2d0445f81fa50a221bc3b90b3d0f661ec9334882b085c58243779b4a30643308dad0cca31bc3318d87160a105421b8d5f245a041c1bb93991b4d0dde2c88376886f13ec4be4415960a19846d6866518de198c6c3862b0d0a1f8c3d4876f26fa369c2c883771abe0fac08a897c87d718b42534377a7664f721b0c5fb05350d5e015802102450c961928111022a2792192ca3d021e3012186c30d1466043c5fd430d822204544ed42bb9ad20aec27d84fd1aa50b56a999534857735a46c68d6909f2355a159c1ab2a5109ee13d898712d613ac4bc42af836e154a13dc27b297e258a13dc4f712bd09e64a8895509ee256a122c57f24b9090e2fc85ac84530d1c5c2420389da505a100cb4706962eca0ffc3411791059e3468e02827f194c3228312825f3eec85f8251216903be22b81a90ee9031e15e919080fb03dca6a406781c6059a011c0e51bd5005e8cc8446801f15bc1224007864a003c80384e3201e135c806807d1f363ffc0638ffb04a6001c06985490ece402c22b855f08f211fc1fb916b0c424014804901103a6170c22f400f864a130400786b324523ffc0638ffb054201f47cd800704a648e4011900b01de11541f2801706ee08da007c02300ce04dc03e8f9b1ffe031c7fd8253064a130400380d3017a008c7128e2305f219dc007900f09ba17240358ff9007204fc8c48f632009003e150807d1f36094c0038461001e068c7fb8f890f8e05840048dfb0e01003e00380d300fa3e6c02d800f2015031e011806706c1003e50580030f8d001e19280070b82400a003c00f000e401c0d49572801f402c0978fff018e3fec150807d1f36094c2e6802300ce07fc802803903a64d7c359800f24721aac11b41ff800e0fdc80341d380721f1a09fc02300ce04dc1819000825f001c803802300ce04e4271830d201d001e80583e11ffe031c7fd807d1f36094c03382af000e40440978ffd00fe207a097c0c71ff607d403b845500fa3e6c7ff82a104a6173402d802300ce04bc9398a0b255a13041bd8236825f115403e8f9b1ffe031c7fd82a104a6008c0338437046e1c0491c86b32ad6002409c84c11bf5031e0ff82bb20223ffc805862108b20acc7fe80770572400c14e80c70b9a01f47cd802300ce074c7fc81f70402080c803812f201e1a9c1f88243027d04be03e8f9b00b6008c0d4958d0eea00c43b1812e8407080c2d7860d26d5080e310827b045108067ff81ff053a0acc7fe900b00ee080c803820104f1080e2e582030d4e403a13cc07d1f363ffc80085cd03fe0a7415d901105663ff415c900303a63fe41f08409082a008c0338e251c4616fc1f541d380ee016c01b825504f207cc03586b30d764ae438a8f572606074c16983570c061dd2100c07d1f3609547fc81f71ecd07fe8058fff00fa3e6c100900708aa07fc2d785c520220a94310827b045209547fc87510c1d08a62e6807d1f361f1c0188009007200dc0ac90051ff21d342d581f70e2a08a413b82d484f7188422a807d1f36173435986bd24521c3413d41ff8402401c7ff807d1f36019c3e98ff9006e09543e386bb0e2a55b412381ff2519074e14f81d28403172c10085cb00ce11bc946443785f210da1bdc2f9027d0d861b0900086b7157c6d187c684070fdc80283fb201a01f47cd84cf0405087e12881f1006e1f1c10f86f70d7508ee11d833b806e482a193c24d00721d3c35e87c6861f47241234273809601ba097c02f073a0e94097900483a709e416a4167854a49ca097d19d201101f6805832504e63fdc01180671c4a388c09781a30342067c80790031fea138c272900700fa40242348759084247441969296825f3ffc1bd812f080a4012097c4552a1209cc7fb812f00460e4c0e9863b201e158c0b341d3872609cc7fb84552a1204bc806856502cf400402f82731fee008c0338139026e480426082f920060f941bf874b24de1bc4794927303a60d6c03a817102cd093622a87f0800f401c7fd80071ff2093480882af0f963e6a003c2a100be04bc228802300ce3e4c808846b08e240248078079072e0c3c970877524e64814359926f07ca55d426182f9000e4032187c02300ce068c7fb827306763e6ca66874d0e9e481435e8cbc849b033c0339343049a3e6a0ffd01108d64024238900f072e01e40f7805f025e11440118067046207dc0ff8ff91ffa0a7c13c86e525c249cc8df870b24de3d5c1f283e70bce55d426384c50d6e0c9c18746e59c6606a418742018402563a353c46d1ffe1a9c27183f28d4f04bc0168391073a0e94802900908a6) (q (ReplayFast.packedGroup 6 0xd2c19f89c901262d7aa0bc6810fc61dbc38d93d1a7a20bda557c33f155d4fce07d8ecaa7df0d9418f4ee79dce0a523a8c75115314fb61998a72a7cf0d344d7422f845e018a9e6c11f2a2d4ee6563834515212e865d0834b185d2f165ed833d178935666b584f11ab14ebe1a689aaa757508c14b53a98cee124c99c53a587ba3b3a9cccfe7212a0504873537f867a0d145e553798a16439a9bbc3c31fbd4db65d08341199529ce9b6833f069629ca9b6ca87068229c29b3c33f15394d6e19f8c2aa6af02fc0618556a6a702fca385347a4de557a9a2c34f14e54d0e1a68a9ca673197432b869109710db61b5836d01a14cd654e9333868a2b426b4c5330ca235a425c532b852a42fc14b5321868a2a72981c13302454c06a8c84b8917b22f497ac4ed09ea25b24bdd2f51b1e13f44bd52f589e24d4a976c3c3005d4bae4d7834315754b9e9ed9428a5c330ac96cc33f19894b2617392c7a32a0cd2744ce8927154b0e1a68c34a52b041ca8b51418762301e2848c06a273027429a8196a26f14d494a4df3891637ca823ca3301251e8627887a0a08b1e9c39a94b29203124c4804ff1835a04f2362c6c51f4f3e9c216842b20893e9e89b8431208d1b963728ff1085610c47d346c5a0924504217913883331b140cc52bfa3124eaa95dc79726ed1ed63de87b48f4314e43d04b3592be2cd2951c30729bd4a5e3188436940b17ec50242f18fc60bc43ec4d85877232f4315862d1b0a167a76dd4691db54a2e27d928aa52b0274716819908165122946c5fb013a0a62786c40d1e194a2ea3493cc8f6f00e406e92ea8d8b51cc0cd4281878e20ca0f9c5bf031a048c09380fb0e5105ae197816a807b00f414081f3010e1b143db528781ea04e27d2d57702711b963728fa4a4fb0e4c1de527189e2547a92ec24f1be91ac60d486b0a46f13ec088900ca0ff45c461a4fafa0fe3ebc128906ca46348e4359956aa44b11541f2520b8bf2380a8fcc4010b59472633091c8a3bb180461a51c98c0225e21b0c09d06c147063b9857f23f146f60d181d0a33712cc76551918cda1a2a8c5c66512f1460629585728b17180431145898b12162a7ecc2551fb127264e4834d166d3fe632b83312a152a9e3308665154d0ad615a8ff8897f14cc25f45e98c0217a4311516d8222489a82bc42d0e2d404e8099056a0cf45b40bb817520cd45b60038173205944b671b92c10a5a0c8a810c5e52259404e810817b02e6404a80dd47f1845118e03980792035098e2b1826287d3118c1f4516b881a02ba8b3c453085a11e497a808aa2bf145429584bea0830e4c82042bb9aa24b6213dc2bb04f5410602f846324e1057e0d2904106521cbc91a815e8f57198c3d54ab3956643723e9c04900de030491b87d2a2630aecab2512b99ca0d146024f83807605dc7c1455b88e2156a894c4590c4211fa868c0f525da04e2863c57b036215ca291c5870c02148a601cc030af50fae3b783eaa18b19848b350bf809e08aa4f3c343067e279a85ac06b1ec600d40034dc39b8e370a834c46b084139867cd8e611c41219603f88648fbf01d43ef426388a6039413193448bd310ac2f44ea1a4fa3a843ce4e51869a0d2c7285053842a085c59d48db864a236c08b891ca06311649d250119b0613e46e4500f80ee0a7c939500d8772508421b500b88d64a9a804d5270ca23bea803c4750c4d401627b91b8a00743ec898824f222940062c394609fff041c9164ffd80f60a4a4b0d3b922da29040878c08922b00ac010812a8e27038c169871303a90c361868961022e2452485cfff1ffa242a7ffc10f02222f0a603c4931e5925ae07581e4923f247ca988111021e301a48fc96b11ba045c48f4b9389f62e4a7fecffd140e04544644ffd822e043c49b42a9855a0aa48824ffba1be43847e190c921ca0e4c0218632984f34441a28c269ff31924320864f0caa55c2508d2c3067e0d3450844c98cc6122c29c867d293e1322404c65d10113fde3358c889feb0d1461a4fef8cc6361a6f5c19f1bd5097601c825c9fdb1974a154fcd80ee54827e0c68d257d2cd62ce8b3482c716740b14fbb88564d6a28bc52b0a2d152629685489f3711545aa4f93851646f27c4c27720a523e629888f8845f48c41174f7f81aa53f27b1c03320d13d5e26194d09e0b142c7824c9f804e327a693c67b1a4d3ca62fa829a8b7f06342df45c983061722784c4932a3505be0d9816e9d130bac9a3406d828e01b264fc01b193d39f617490309cd317cc9cd4e33844e08ac0fc922e9c4b03ac73b4e2381d64cca6fdc053238137ae06b93ee9b471174215856310c646dc3d94d8d8a5a15ea6b4c121023e165a6abc4051035354e15c824a997b0ee427b8f0898674ebc3424bfb8afe53049d48436946717d4701435586aa28ca5b0c093106b17ec9f3458b8afe162c41a4b478b3a178a3d0c7a126012c060fc8ca8956718848754a3d84820822519c2e3241d145e28b84b893b74f6c19a4979a2be19fa12bc48523721494083825692cf0fc4339849309cd258e297954892bf17ec940495b8772505c9d4859e83fb07f42d38e6892ab37646ef86011bb9254612781f1050a036401e9378917b356427d897a906714c425b482f8b224fca40fc0f50bf9203e12582b906651fc61a288f28fa30cfc5b047878fa21e1ca3047cb8f4e1f1e39182fe8f83) (ReplayFast.packedGroup 6 0x19f43f187a90f7a3c8493b87eb0ed60734971856b0a6e286250ecbc31db62f0250cc05917ee0ec42158fa71d1a438c0488259282a07aa40bc20f0cca19f43f187a924ee0ec4779420f8cca19f43f187a9244607041078817069226a240bc6650cfa1f8c3d492230416205a2c6c67b063a07a419e858c92d30d24462458d93ba1cb41aac13b1ea6537ca7d80ff066a43a45e385391791083e0e086650cfa1f8439187e3041e0d142c6896902c60d524b4c67d0fd2250e2fa8839a85a1d2240bc5f5262a0a5211ac6650cfa1f8c3de867b0a3a08d44888edb18ce3c84487458d94422fe211ac67b063a28647a994e329ee37fa107c6650cfa1f8c3d492770762083c11a8c6686ab0d545918c17150d08d62fa8234841f14cc71641c18cca19f43f187bd0ede1ea433d831d03824e9c753922324ee163402184c11286049c40b8a8913a6243441c8bd9041e04441db84a7212a12241fd869f212642443a392249287199433e87e30f52080c9d392230bea25a40f4881713a624345ef81c526f11636332867d0fc60704304876f0f52488c4a1858d13a624348b68bd89287199433e87e30f5249dc1d882030bea08d433281c10c1219f43f187a92446205c50e8bdf0f422f7240bc34d28310706332867d0fc61ea410181c10cf60c7468a86650cfa1f8c3d482030f7a1604911927704160ec452986af0d63143c6108f4325e11abe93b83b10b02199477984d501762f7c5eb8cbd17b113565608edb157d080e5b6922316ea551c10a8b24838317d4332867d0fc21c8c0e0820317c2251424782df02ce135417e42038bea19f43f187bd0ede1ea491192771e420ec411a858d17b62f5c1018bd88b1b085c17a8ac1244e2b0a11ace070c9a22520e0c1c1127e24344a28943046a2392247c6af19d907062eb81c0891b199433e87e10fc61ef43d48ea7244649dc0218beb07c71604391866505be42ac05d94e70b1a2b0a0e0c1c1159633bc6868be31a0a08d610b87aa8383199433e87eb0ed6161c5f582df07c60704971856b0d623454332867d0fd61b7411a954b01c205321f1cac70176340a0e0c6650396070468a82358fc61ea4911927700861ef475387e90e8a08d42c387e1042e50e410888171586123c24683e31d6131266248c4d29163a828a4c349068a273a4b4ce070a123d0a46dc34914c50c9646d832512d133f63099148977f252c8e38cfc85c70b8c5df4cf98cca19f43f1876f128a2f8408a91b919f1542e30084c6a987199433e87e30f5214cca37940d87620d1493b8c2aa74f4e9c5f053f3839647d298ac13b027a3d4ca6f80ff0052032c9984f21a98616047908bc584160ec45294a218f7a530c2c08f2128d2082c1d88bed14a6058c5e246af99be1abc5f04a19827a538c0d693988c172f8c1a68a208c132f6c1a68a1887c7161c30483e30b6d08d62c3860b0469287e50f940d262a340a946c5331bd932be65782889b0b13dc6c24b358a6a2cd27c1c0db1f0544a607391289fef198c7fb44c989e213225bbc0e516ed3f06072928c836b12bc9f9416b836a05aa740c6911f81118e03a8462856b0cac15a48f9892a23e2256c19f23f63a021d7c4ad075d282e02f8a0a92a30a844a84315862a0e22a43c4532aad4ede34693b69edb016c7b64449805611221adc0e106b540c6152903082c30a840b052ef81c655ba011c1a3004508ee128823a8703038c1c052bb81d654925bbc45516ed4a360d19522a30751dca434e2da9c64aea653cc6723752cfe1a58b3e98cf058c4824a53a51a319c7164a1f943e23540e68a52943b27744e9890d038a2f7a4eec34925de2772504d18318691ba63748a1c926f24dc27684fb127124de49b84f5194d232646484f5141154262fa8e06aa0b026c02a844ea9fb01541ef547b8ce60fc4249850b0bf91636247858ca8a313a42bd827aa68b51449a2899e94eb29d4a3d537f92960d1448e52938a2a223a89bc51529a92d7e0498b5e97a30ec489b4b5f96be2f4264bc093166132466488c9717cd324619e92928df725141a289188d53340c1a28c1a8be34dfc648833f17c1174e2e985f08b1b1c8c90782ff03e20ab411c86fb0d3e163424686a8914f22cc75388a6a9ab04eca71849726c90e2e09e94df0715259e2858966a9a3366c2458db2a93f09a410449b5a93e26d41a089d0a98f0d344d149bf869a26faa39d0a9183126de1a69473136d27fe1a689fea9830d244fc4b598a562d62a5fc15129fd411e3469046a967142c78153cd867e0d146494d599ab213dca5f529f822a24ca90dc651279a3b3a7c4c485243533866bb84fb132529c667084fb128d266e538899b06962672538c34d069e29c27a6c53316b132be049890497974a7c7a64b598ce60fc42858493103e534a24cc02b093217f25a8cc7b09ee31a2598cb5917960d04598490596a23e244828b24927732bc27a893aa93f0d3c1a18b22a8ff0ee466d5473869650fa9d5d3ab052951c6a109422a88703ac14b4e0d8bf638325e8cb3706822f42480c65d120127264e49443069e27924d0ca89069a2682a28c3430682266a5acc33f06962d62a24c0f52ad139b68f28294824b39b40925445809e014c0cd4d51805e3b3c6a8544386962722a15c5f92885508e5998341069e2f3404989e0a8430d2c19f834d16b6024c4e24d67aa5e359c27e896896bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270210dc2e300ca13f427a81c106aa14ac780821a86ab17a429986e885c71994171867f0fc61ea41aa851100ca13a4a6a8355838232ba171c06509fa13d40e094590cca19fc3f187a90436301c1d892772375086e5ed834b16cd083e46684ed119d077e46984f1119d070610781df0381083e0ef806509f6285c171806509ea077c332852b043619fc3f48745041e3c042ea85dd068a2a3c60794ab1821083e332867f0fc61ea41aa8c07076249dc1074355868a1cb210dc2e300ca13d40ef821b0a563c04304421b85c6019427a81df0cca182410d93a685c7019427e933f03bf0b8c490834503bd0b8e03281df05c613ec1a28c0885c7019427a81df09d214cc1aa82e30a663c042c68345107916361e88bff112a048432894990442090a171cf0105c50d5629980650cca077c33f87e30f5213a41aa94d50a235034603435589fa199433f87e30f5213a41718493096e0ec41a2927718350b8e1a28c0a83bf253c03284fb0a22322c03284fd09ea14cc1aa851105c619940ef858c85c70b7c171458d8a22019427e8c8e8a23019427e84fb0cca1a342c6851117b2337433f87e90e8a4e8c66f865b0baa4bc453894ab19c914462c6806509fa13d4299851106ab0d542f4cf0119d5144633285110cca2f7c9d18d028b1b019427d8ac100ca13f427a86650a662b1c5448ac305be3c040ef451183be0b7c5f08bdb043745048b841df9a2a19fc3f1858122e21f641d8821a80cb0194288806503be132e7fa894883bf132c0ef80652586288a265c0651fe9077e0328c35068a01940ef8be486bf0d2c61a41df80ca077c6878c350cca4bec9058ce3238e33ea0efc065186a01944358869159a199433e87e10ef21c8c3f1876f0e361ea416f937d042e0cfca4486310b061614a0383b1289a041c089810919c61a7ca8b872f092633c417f82fd09960ab40d4835e80cb01940ef848d92460d1448441df83be019495b8b3f1759077e24681df00ca4522246c1df00ca27b45d641df80ca077c192c3451779077e0328bad064a077c62385f90d0a1f8c2468c41022a0faca0b820b0baa3122246cbad067e4a3461e432580ca077c2ee8c4683bf2a7c5d68581042e0a0a0e0c32511950196032848d038101960e081df00ca199433e87e90e8a2684a5585d50c1513562c88fec86ab14ac1aa41c18382077c512448f868e1fc2101c8f7069624320efc20303be123603286650cfa1fa43a2932129560d149f0435985922e220efc1df04072fac0e080650406199433e87e90e8a0d6456894ab0baa34621f1c65b28550e0e1658b6686b319945df8ce48407199433e806504060d641c183450fd21d14a5593e08707080c0efc1c103bd0d66990820380ca14cc10183559e0244da101c20300ca199433e87e90e8a0d54a5583590baa2f8a1acccaf0cca19f43f4874506aa52ac94685d527990d565448caf067e4a34555420383822f9c648806503820d2c9468b7080cb4e7c10194b50cca19f43f182030f7a0d140328c671e4219946048edb17ed0196332867d00ca1f8c3d49277064f0ec46039136840701940e086650cfa1fa43a282031a222b24a558d0d091e2d6489b420380ca199433e87e30f5249dc1d892230416160429787bd0406294c193821717ae51a45ec946f226d0c9e332867d0fc61ea493b83b10b022a2426a90ab0437120444a40658cf60c740e0821b064e199433e87e30f5201942468325868a25a2032c67b063a070410d832703d2199433e87e30f520d5409383e300ca287c51b906080cb049c332867d0fda1cdc3f486ad0fc61ef43d4867b24ee3a9c1a289dd21ce41842f1840707f60c942d78fc321c20b3c0328625070618141ac904087c7049c0f493a707c616049a493bf038a2f64088906086ab086c1aa867b063a07a41a289dd26f21632193c1e911d2439c2f1840708020fec2d78fc321ca437c19390e086ab07a433d86650cfa1f8c3d4831d274e26842c09349277e0f8c0e2834321ce142c1aa8608846b34a423a8d608437070410d82350cca19f43f187bd0bd20d14657937f0df6245c790949d08ea243a2f4c34511c508d611a821b038219941a28caf0bd21abca4e8c2b0cfa1f8c3de8f21271a2882357c6650cfa1f8c3de912b184e3b6c7908bf28bd314cca618e2c846b086c0e086650cfa1fac3b587e30f7a0d1465793b915322a4c0e68f2128222a2a10dc1c10cca19f43f187a9043608d4246c945277e243211ac1c1091a199433e87e30f52080c3de8235091e3c84357448f99f2337a11ac1c10436199433e87e30f52123c9df8234891b19ec2f185af1e9a123468a43e39a064efc5ef421b8cca19f43f187a904061fa435687bd0fc22b3c40c8ac91512160491192771e42086c3578abf0bd20f8a02cd18700b123061a688c092234eb450b48cb91960d344864817a9c218a2358c121023e3b3a0e0c5dd0381083e1a289de8383083c61583450381083e0e0867b063a083c35888170cf6199433e87e30f52488c93b83b109820d1448883492476285c3468edb13aa143c6108cb69223082c18e81e913ba439c20383fb1f863fec12a90dc902f199433e87e30f5249dc1d88c07068a07a44ee93788d63329c0e08817068a083c33d831d0d62199433e87e30f7a3c84488833d143a2864510491192223b6c4874a2197fa3b6c5f74a198cca) (ReplayFast.packedGroup 6 0x23060498bca90cf2c9c1a08bc083ff07fc59740478bba219c460804710ce23649ea8c0491b3219c61c8867069a29a44f282df149e121481493de90cf236448d834d175e30d41a68bb1081a17544338bb6923727f44f789f5081a175443389fa91b3246c1a6804711b2199448e48d992360d344d9891b0cca0d344938a4d238e2362493c91b0cca19fc1a687e90e8a52ac9f1491d8cfe1fa43a28a3b0baa27c248dcc35153a232650b93e0918327fc5dd44bb869a0cfc4f5404787a217542ee8047119212ec460896d09fa246c121857d124e24b44988925127624ba48dc8c9008e177425d85d5118225b427e88c291832ecc5dd8baf176e30d450e8bb0897723041e888c909d247542ea85dd008e196c33d891b123a090c32886450976520418d834d03be207c1ff8efe923b271c4e48a172841246e2ea85dd186a27dc27e891b142e2472460c8c90baa17740238aa70cfe1fa44d386ad09fa23044db48c987a2175432d867b1192090c328864b0c8a520454189ec93ef307c50b8c1c93db17742ea80470d0a269c3f486ad136e23242fc829504b24f9c4f690c5275d27b61a689ac936f2a2c54c8c352a162a52464c04707a217744db899b150e1a5c2ea80650cf627dc46484b7090242aca108587138d23264f688c8936f26dca1f8b20950f175432d83d10b5a19443258645290219ec4cd8a8391920c6c80148c9880e23224fbcc351392285ca1149a784de2a424b6c34d13ed232618d8efe84df0d344d340478a56011c1e88bff1e0222543288655092e090c091801f12da26d41a6833f1191011e33d831b07a22ffc28a88950ca2195424b85d50486048c00f804704de09249c1934483c717e432d92811c4a076c0f18385048638ec7ee4a71986a431405b8c0123723052506c33f069a4ac48628a0c937f230c27d88c5937e511a461c8c5069a0d2c46148c591e60d3c462471385460dfc389490f89ee243a52fc6770cae0c1c0314a59852a154c06082748bd7261c2f58c631ae651845774a579b8e3682521ca5709f6290a52bcce1132a43144cb4a4399c235f48628d80946f285c5a74a27a3ca4dd24d8d23709f618ac76d4985948213ec46f48fb8026111a013c07f1ff9009601280270b35150647d85409307004c14b408593622b840428a829303260c4c08985142e24a2512d045244509be926826f0209288e8c48e109443183ca4a475f8cd61d7a50fcd6508ea34b250cc601143128762c3893a943310346eb49f1934628e4a5589f09277180420684751bad1ed620687b4927324e449d47b5a4ca1ed4a554a17a14e50f4a5549f395762ad455c8ab72a162ab247ec48309d651920efc1df09fa23f23afc75f284d24e627e84f1127123f627a8a4291f723ec47e84f5170927b612582b913b9277e165897893bb1e1c1c649c19b1613d44c14989a02e4154003494d8afe16e20e1c1c3129a073452c496da49a09bc2e6494d929a070c513426f819609bcaa648dd87724f2421b45b792ba25b46c2898886eb0cccaa68374838f071c46e45a18afe16dc79d85a093430304061861a930f36049c78d7c91d323a46e0496b9b8e37120e1c1c5038634220e3c987038e25324b4c79726220cd24a4c955229525169838da692472554936490f89f62622486c6011b952426808899891d336b429c8d9491c737246da85391b39236ea41867e85db0bb492f4737837a1cdc2ab48d388e603422cbc6730b2e1742467c19f23f6112a465d1990bfa00ac1ed486b8466235a434d09f213a426a41ecfab049e3eb240cd1e10d39082610488650ba11fc6ac1935f01aa41223f6c7ed1fc23f5412990f48fdb44247ec90ee81af035c77742ed8fda094c17647eda24a408489947878182032c0f34779806a00cc0034737819e4a92397c95519f91cb63c384c68e1314ac28d849329a619bca2f83f7103d1bee2bf900c8dd33b3c92a8e7e8d5f416c1eb921a8c1314b46c68609218e25aa313cf2d1d82300c86391ce8c17364427a898c8c13106ca2745e99ebe165c96a45e58cc20b522c6cd6927651446215843120950d6e22b835a899718c4254448f89ee15aa246d29729b111de23a84c7282221843138567054a068c90e4367a3724c140838bd086ab01fc03d8298869316048b88bc524450aae7538b8f1d1a0aac38442ed9fc63fac2f28fda85c71a84033422988ee4c7a0e0c2ed04d20ce4aa685cc80cb070426581c100ca13ec1aa822919c60d2451d422986aa08a403284fd03820b8c1b38c07076214ac5ac8f0111b64a141a48a5e86cf4b0c52b42e38382341c5ac852b180e345c78083b105c50d560e0806509f60d9c114806509fa070461a834500ca13a42998493096e0ec40e08d0716b23c0468b82e3a50a343a114c06509ea0704101cff519e1070610181c10919080e0e0806509f6080c1148c41069227c2114c20300ca13f427a81c106aa1444114848f05c514466218c45091f14ac78043558406019427e81c1189e08a41718c0707622d64a41917129810b8e1a489f6845313d41a489f2840701940e084f509f60c94101421b8762041c25f4203988631047a68ef329060ec41e89171188d0706101806509f6086c0e087c28437086c101c1c1091e080a10dc1c100ca13d427e82e3043608a42958f0100ca070427a821b068a0d1c595422984520f447798349068e)) (q (ReplayFast.packedGroup 6 0x3c1c2fc865b227643ec8a19115072a07c403c805d0536025c3f7819100263b3c87393991fce03c43db43e3890e0dae132808f195d099609f852f04ca14545ff8f01023e484cab4857484cb04fc297808f008e19ec132836b24960f8c45e85f9016e0f141ea925508bf19dc2fc8e6d063e0c4c0dc8ee687c704fc1f1836b811e241413284e9027e023c023867b193e22f433b852f063e1b641b5857b0ae615347634265811e011c33d845f04ca17e42b380b78486165418f80b68acf0994243c08f0cf617e413b859d0802101418f90fb1fce451c10f8e6d22290996132845f827e14bc047865b1ade516a16ac5f905ce0f549308ecf1cda527a15dc0db22cd09960478904827f023c9cf40b79cda04fc9da8294811f175404780b707a209942fc83550775099605b808f2526230212bc6510d62545a05bc08f05aa011c05b85dd06ca17e414d829508be004c12c91e50802223c52186850fda1fa43568486816f023c16a85f9052a48fc14d809704ae19ec96b85dd23ca096400980470c260994693851d04f619f43f680b684cb17e4a42865b0cee159c12183c527ee0fdc92a813500c60aec32b826509ba234a2b3c133124d095e134936104ae164c12142d585aa011c1b28bca85ab023c96b88c0816f1f8c54b87bd1b721e743a8408f8baa02dc1e88047011e0d9422f8488816f0b5405b445f8bf217ac14a40b7808e023c2ee83650d0a1f8c3de84890bf20a6c14a8e3704b24ed496685950ace1fb45088bcf0f3a36e2047c04725ce023c1e880b70cb612242fc829504861944325864513ba55c2047c5d5011e0b562ee80b7137e179433f87e30f7a17e46b382d5052a09643ce93c2811f175404743698cee4b1a047c389008e02dc2ee845f0bf248fc14d867b06d214742b38133026a3b3c047923c88bf1a143f187bd09123d444e489c704b21e74a384369816e177434287e90d5a1f8c3de83690bf20a6c14a8e3704b247943f689a7136e0d344d789ad0f3a26aa1b4c0b7008e12241739429144e266c3f682b3071902de02380b709d2117c1b485ed07a214ac5ff91d5112a175432386510caa125c091801f048e15ec1c2914c88bf117c2f6c5d50bd91ba617389da8bdb02dc2ee85ed0bf20a5436ec259148517b64df80b7808e196c05b83d10a5614547808bff23aa22542ea86470ca2195424b85ed0246007c6ae857b070a3a222f6c0b708bf0f4444a86510486117c02345678802090a0f1d3cb185d05365338343199502de023865b016e05342fc81e3052a4ff42b393b50b2a47e22b3c38d00c638620a6c567008d02de2ee8047016e17e40f182950536175412c92cd1c6e1fb40a645eb848616549da414d8d0a1f8c3b792eb141a29c205bc0470bd617742ea804705f212241c4838d0d0a0b9c7a88a27037e02943f582590dba049c4e489c71186431405b8007211a41ec844814d01b208ea2f5c3650911117e244942908be0e340ed816887930f741e486e8820b14ac1b29429071a076c082936526021d820f1c5f905360d941c481e307191646299801d024206622bed2ff1869159e97384899ca226d2171c2e9147908369fe806283ff1fa4356809303fe2d7a023c047041a0b8c244928d177a0cfc61f42e3841a0b8c5a8820d05c617740238065190e0de40b886850fc61fa43f5876f0d5a1dac63d8c69177a3174427884d18de2dec23b42e3808e019432d852f091217e41714489841a2e045a7425787aa0f149b0420d8912083412b85f90baa0a5412c8b1b218a2c5a255cb0908ea2b7a244c20d0bba2c72243d36713e507fe0ff833f06962d5ca108b5d2a162d4a0ffcc3503fe219ca85942285c71a64325945d0485095ea67820d8cca011c46c820d04ae0b8c24485f927fa19fc3f08723090d122629980931e020cfc49c42e384ae011c10688d90cca19f43f0872305c617e49fe848793ca482a1ddc53304861ac498d42e38696024c19f8b6284af011c0329293041b08342ee804704ae17e432d88d927fa1994171867f0fc21c8c4f28b2d0baa199433f87e90d5a1f8c3de89870c46287c14a8a1704b234ac2f68d5a841b175402382570bf2196c46c93fd0cca19fc3f0872313ca2cb410684f709f617744c042e38bba0834274804700ca223c6b3420d84ae27b412185910afa199433e87e90e8a1f8c3de85f90bba0834a4585ea841b199433e87e311b20b7c12b89ed048615f43ec85910cb617e49fe80470fc21c8c4f2893b165a12144f8820d1a6e285c69a420d8912121c33282df0cfa1f8439194e70fd61dac3f486ad0fc61dbc3ad871b0cf612ac1dd84a105ee0834a089007098e218475581a30ace0b8a4f8cda1142e367a255c4ab05ea0c6c87b49ed9276011c12b85f90cb623649fe86650cfa1f8439189e5165a177420289ed0baa184c4c3840112f23fcc12a910293db0ec433e87e30ede4c1469d83b10cfa1f8c3b7930509560bd42ea86130802440c880847514ad24ee12b88d90bba199433e87e305be24ec1d882430afa1f646d984851b0124ee332867d0fc61dbc49d49e58c96018c1218353080a52348f086c0927736cc9828d80924f17e448ececf012e0a6a12bcbcb008e024c0328257123713a44474257808e024c46c86650cfa0d2c3f1876f0f162e445c1804700ca078429782570a6e49d246cc5dd186a175461c8a17185d) (q (ReplayFast.packedGroup 6 0xa5a2c8c0970b2108f66f28e57047a396a2f2c0cb019a18722b3c3652701123e9bb9498879f00640324279921e5242085c3fb0ba1006600c83cf0796042c00c881b04f10f3e085801904f214d4925859d24c60d849b886b103f200bc1e7881a88371ac46fd4279891e2304085421b813a17ec20d9388803302ec105810b003213a42f28279111e159c315867f0fc6131410d94888acf4574332862d18f509e600c848f04f202ec10586110b02159a2f2c5ed017500662ce80bb041608a424786850fc61ea491185e50bd6352c13b801902151ac601693a08bd702ec105848f0d0a1f8c2f284c50f52488c2f582830b4a160c2c289590082042408a887310e246922f5c0bb04161a143f187a92446159a2f2c0bb041617aa247c67b02160c6c94442798cf62e4c13c44478fd61dac3f486ad0fc61d6c7558476876f216ca3542e5a3fa270c0ca4229844e02ea0bec4f718e905e629683cb1d82145444a915f0af60eac96584468217179408585310cba16344af93e482174f0c39585e527861b642c685fb0b02308c60489e924f62ef4422884722ba19fc8b880430fc61fa43f583b70ede1e2c358876b18721d2430186051832121480287d902f2042c0be82e522e61a7c247853b04511cae1a68a010b0219942ce89d922b91b662f293e50a5a1a3433d858d0bf61a6409389610db11c8e1a68a008dbb14c42fd93fe8db30c6c73146b18bf620e2322c5d7071e1e1c8c6861d280918b68ae82830cca13f44994611a2ba0a0c3328b508bcb17941a685930bdb082c93d8a088bd7456c61a45e58b26082c500866522ba160453545b794b20a6a2c9c0bb273d12a61dc84a88b1b4e74996457d9c6e39dc20444958a2a14ac1c2857a87ab094c1ea42e38b320b8a140c49505010ebe08f83ae8aeb4b3c7fc44f181ca29fa246c395290d121e5af89c883e701340f943d588aa4da21e2c17112150c360b8830c85a303948204299832e066c07b943483b30d0c4e74105869a0cfc4cf40bb820a076413b8047078a0f5414c82d100322b8c43f8d3f1a96085c2c087ab287602ec14184871a66351c33284e90b1a317200cc0191f32121e10b833f0afa33042c0828309fa24f200cc17106f2411c00c882510462c3458d8b1d090e13f4478448788ea1a1482187e90fd61ab43b58477098e2184a0886050c06068c9f94019a08e14cc10b80190b02488c141915d0f5e1ec4274862f0cc61d4c39082f7020e12fc77e83b11fde366c3ca8d8e8033411c10b943b1b8a376c45c88b5116e11d48e2848d132a1a1414190430212044c3f4862b0b06161416286ad23460064263872b0c210b4658992d91a8636ec6e688ab115205c413b90471ba211d44c684fd0d0a410c3f187e90fd60b14168875b0d5a1dac26388610c06369c20684331d3e50440d1803f23b10a661e28105090e13c414c82170aea34fc6988d4b09ee456a2bac2170ace1604911828322ba1e9c332873516a23d4412c85ef0b6e13f48d445679b8a36146be4487878a04140238dbb1ae213dc34287e30ede011c4c68b7b1b4d0f561e281050a9a011c9e38217069a296c5358581050613f446f43c587aa4a4c1ea84870ace2b8c5798b1b16521ebc3ab891b0789159e1ea8487020a085c2b38d31238a04544ae456783c214bc2b38d7d0b02488c8e2915d0f4e041c3168789032a51b46af45678772246c61943d5890e04141ea854d042e0d345358581238a45740838663245a29221eac48707aa04122a6c34d13650f561ea834d14824a2c46f4487820a011c96c81050a9a19ec243454d808e4f1a278d437067e33046c28caa891b13a422f84fd131e16347a64487a5ae50c494442658f520992193c01d02d104160ec804718562a745fb8105090e308c6c28c09124213f434287e30fd61ea43b583271872218461a927707623bcc80d4327a9ca3ca45199047259a004c1934487820a011c6158bf70a5e078461a8921251630242438663182614244474487a2e219fc1d887e3180e1e2c6098c4b0a6e51ca082c04718562fdc0ec89e9020a308c49084fd038a1a143f487eb0ed6504461c8943186904165fb89e9008e30d408293d8864f20643604105985627a449089b118120c9c28a8104864f49ec193917088bf270427884fd12ed090e18d838e83b3117c0ec834b17960d3404989cc83b3090c0ec9293273a117e59d845f17960d3c04989e888bf090c0ec929326590f8e54e90530777488c61a41d98776525c1dd944106962e0c1dc85a50f5e1d5c0ec83c487ab0d3451843bb953a302459d8bf70772495c3d7875707760f161dc91af1db50eee27d892086d74a045ea42d5842e2cda14ccaf3161a3614571426587721232121c047171906461dc85a4827f4f4c1f240b794c20d34615408f84960ae41c440478baa04fc047826506d6011c1e894750775011e09f836b0bf2099404780470cf602dc0c882d50486009c73686530c8a165413d831f062604cc9da8ecf012e0a6216ac36b011e011c1ea83c50322009c92a80b704ca19ec22f8d58832302dc2ee813f06d617e413280470cf632540c8824304f604cc76780970dba0a620c8c36b008e325405b826505aa04cc6ac40b783220dac2fc808f008e19ec1f180b683230dac0238c95027e19ec04782650bf24ff41f182431cda0c7c0c8851d026624720c8c2430d1a) (ReplayFast.packedGroup 6 0x115c1fa903b01d203ac88385cd1fae016c869911308ae034c3b185d10fbe051c85e880d2229174602d87670ec623b40118003266d173688980d308fe44a430f91190b8626821fac0732226445c22b80d307ea434c0768fd700b600cc2269111074a17443ef80ef217a442c36685cd0fe91b3607e8fd70066441c88980d3017a3bfc3668f7f0d6a4a642e682da8d9b03f476a8ed70f2e465433b84d709be44546fd86a3828a42022e8d11301a61d8c23c85cd886216b61fb910c889b3f5c019805b220e01cc889845701a6030421682bb08f21fd413b827d0ec63bfc88287df01de461485e832f22150fd60399113222e115c1fa844d004512b613b828504fa43b475b910487eb444c06986b30ec611e4218910d07ea44541fc8fd70066225a226c05b07fe3f5a1d5c40f21010ad615a83ab0b764aaa222d3592209103e0b881750b9a42f21e6d1f11d1609dc13e90ed076f3af488243718282134ca24908085b7022c044827d02e2464c88242d1a1a63f5c0a0921121010af63b186eb01be15940ea82cf22a907d632c8b60835f0d845809262818f268c546810f11cd02ce92a87cc8163230c053c6910bf2029c05885ab0516113a058c64f0c96190c32683cd076d029e20786910bf216ac22780a7012a4fec2fc86910b561134325935104ee111405882d100de4664934840b2a061a8c36086c9000a48ac34e86cf08aa07d423580c7084e0ca40d291be816317e49fd85ff0c5202c48f187d32a061a8c16d86c081631a442d585f9088a4664205809527f6192c9a8842900de17fc321864b0ba249a4058816d0d1a540c36086c9000a1a742d68621199a16d494140a7812a192c9a880a700de1f22053d3fb0bf2192c9a881af012a09dc15e86910b5611148cc840b014e0b44934806f0d82540c35184270d9202cc002869d06521154a6242d199761f4c36740a7814e1a442d58445233202c40b682d10d9a1f4ca8186a305b7109c36483291c510b462ff86c11e3a3c9474c8f1905b63c543e9805f07264194769874f2b090af634885ab088a4664058816d057a0dc48f18dab0fa23c747928e99095a3c6476985b505a11f461b8868d0d9a1f2466a838f14051f264678546857b0af45b446cd8d2216ac222919924d202c40b6842900de16b681886c8835f17e434885ab089a032c05f80cd035e00ac6f393b0835f032c2fc86910b561134325935127f625140d785ad071e485c1c645ad8d1a280a0d7c391085206c40d780630816029c8bc80052a061a8c36084270d9a1b2491583290f924e4a2d1d4530d31099e13382968997168c3ab84ca8afb061ca31449ba9364e221dbc65b0b5a1a3c32b42d5a6e251141db82d504550ede1db822684b7139c24d8410810b15e4a2791810ae614bc4ac895d0afa1a5c042835505361f4407582b704b502162b9944f0af24604297895912ba25dc20f80a50bba049c2c9855d0bc20ffc48f8567000e21a4837906d20f241f47d5907720e601cc042887d16f20c7c1c280df11c60b0483880ef0ec525de2be85dd024e164c34b85e10812247c0768e3700de0074010829b1d2210842b3904f10d241f44bb90768afb177409385930bfe030c237846b0bc215f4794891f10d2001c2b38d4116f23524836827d144925de28f8d3892bb513c2b9900b0af214bc7129181024e25642c986970c3e15742ee829b0bc210141fb891f0ace41d4836907920f641f47d5907708c2037c2618f3d299925662b9852f0d2e4604a2785790bba1ac411385d72ab61f440fc822b0092102423782be922f24a44928475126113be1ca842f0d4e4c3c04444eb89de13ac48b465f803e543a0eec38d03ba03422b3c65f15350da61b282e706d2159a32fc9592a2a197c59c4959962254545ce4951939640ba4a5c65b1aa125267cf8fa3049e3e824a2c223044200ba3bcc779266d242613c89088207195c8c4810327d5250e150824f261524ee21889269267169c9b849278d8e1c34361873f24de0e4c12687c1077e16bc30f8b46846f07c41278951054208da48ec0f5074637ea48dc19b032e03dca75490f89ae04ea485c05700a20a6a47cc345042e2b3247bc1b9250d17b63468c950bd923ce4a28d909187196c46148ef87e219cc40f48e591c646dc43148e388a610ac3d9432d865a3dc2470c07724a1236601c93372a72037486c438390b62882164c38311ee0b3c164890291a7234c16782cb16c9234e5bf82c919c90e0e16582c912950d661ac838319e521ae43588c6852753d414948c38bee45621acc2cf06b12306338868a91730bac8d647538c8e1d4a43fc6130aa2238c4a44873a94e12e2438d10f08c2445a433c06f0fa6476c189484d91de238416688e4908b1f8432888949073419c8569067203a416240cc5f923ca091c06093aa8fc317e42ca82210b5919463288e9b22a51f46a2193aa8ceb024c2c64611a74a095a16ac6152945086633a8610842b085416a8a80842b085410c8a988f6f195417482eb260212e424781228c3b1874470821711e51eae7d291ab02710c561b283148f2b0d5c47c47898a16123c3b0c12107a6545a3a9c6510caa3a223a8c9e717a60d3450947498e922ce41a08bd28e930d2c3e8472b9a420d1461b46d99a9e0ee46c1462da3a60a5230ec219295d184607a938a8bdb0b9c2f445eb8e7649f203fc07f00f6)))) (q (q (ReplayFast.packedGroup 6 0xa8c0d08003207601cc2608009222602fc05e856500ce050c84084e32422443c92a805f072204fa033c0730ff6035a008c1a1000640ec03980092226034c02d803309a644542b281471d5a1acc35c87750de20aa46f5841d217a05c41988e308007444c06980e901d63f5c88390d306fe0684269911500da004400182bc802315940a3847d1d59002688980d3002205fc88a80091fae0ad481d80eb220e434c2b2814700ce443416d84ad08260e84756910b0d720dfc0d09500895b3b5476b845908aa114c88c910f2222136c270843b251d0e8616d82b52076019c886805102fe44540048fd701d6434c0a391130aca441c00880d31daa3b5c2098ead147e1af430f86210e1a446423c89b908520e842dd441385b6019c88680091fae004405e8ed51dae00d401b908121da139426e891c857b051c02d81a125de0af216dd34f0021019e0bf911500123f5c15a903b01d6434c0a391130aca441c008806711b21af4386912911c6446488883a509c6170c6f742b580123f5c0bf91150022444c05f82db221a0ad40a28ee32102443c2719286856b0ad406091070012104c7eb42db856a030488380091fae0b6c209c4ad23e10dc6229911085b70ad405e801100123f5c0bf9115222602fc76a8ed7028a420494380f509ca13741d18dfb08990ad6008911308520b6a143ced51dae1a62004c00907fe443a004c0e9207605fc88a801122260a1c88684132226115407690d301d240ec0bf9115017e2ddc3b3876524de4a644169081055e00241f284c1250d0abe074903b01da0ad4869428781da434c074903b2226034c218803f16ee1d9c3b2873f253249f4a5e8089093e42040b8917682ff101c157903b22260fec88780111fae05fc1b8844d0576082c8699107222600cc1c982871ec6156436186c724de1cfc3868f9b049a0efc81f8667129a3cec7a445598186441c88980d30e2e0b2c3e0876724de156423dc4c11f350a1e35a9299050e1c5a226d10721da179c9868e8a86e310a400882af2076444c16dc42d222210c4a74910c82ff40ec7eb911308aa034c0df82db09a60cbc3b3817f221a0dc423c8413885210b41d5d4e922210dc62ae9352856b034c05f882d075602220bfc17f1bc50abe00883fb01d203ac19782bb00cf441c0748fd72226443c22a80d30186030401c8e43266e16bc35986bd11da1c34033861f0c42185c88c4067a22648a47cd84c101d6434c883845500be034c76a8ed7233a11fc888855d055e42f403a819f25de019c807910b22320ad4882432fa1a60dc47eb4011a226445c008855f222a05ac160c3fb221d05ae05f80c10186444c88b856321a639e481d816b2222174405f80c10186444c2b190d31cf240ec88384ad017e030406191130ac6434c73c903b01da3f5c019805b220e157c88a845701a61c5c36186c724de23b43868f6308f60b143e2853f1f360aee200910c82d7444c2b190d3220e02fc06080c31cf240ec0768fd708ae0e5c216816b20ae1b0c35f926f0e72533429c841282d703042564011a226445c22b816b221e004481d832f21a603b47eb910700660254888842d089a0aec16087f4812b03b47eb8033220e0254889845701a61a9c23c87f50eca3bfc94c871704ee09f41db46a7a226030c2e8c42908624a9c886432f80e6017c889845701a6068c197802324e61d8c16d84791fae10c42e6c40522190cbe04a911308ae441c151829f221644142e8876526aa4a642e69111072e10b435390bd065e05ba2e6d11301a603041888e8b21da07e475b8ca904ee0cbc2e6808c862310a421883108ba3444c06980c308f210a4216934d22210c46805910c85b700cc88980bf24de23b47bf8ead0282445484080f5250e13047cd8263a336443204ad119012a441a09bc47901df10a4953409580e6017c889845701a6030c05f8ed51dae0a94310912909e21d9c3b2876321a623b494c80ef0fbe03b42f3910b217a3f5c2268033222203f416d8429086204dc8868311272a46249f5401182d6443c02f9117222603ac88390d30022444403c809522320a9431084f0812b44441cb80eb21a6441c0748fd700be444c88b85ff04c60254886426388ae00e4471842b0fea1d9c3b2826304aa1cfc9aa829f077e28947dd4095a2220e5c07590d30346441c02f911308ae034c04a9105201e49bc1f284c30ba1025688880e91fae444c06080950bce0a2c75b45e79fae3bfc3dc90ec812b444c22b80d30186030435986bd24521c349c2847f0b5e187c30b4011a20e444c22b80d300221acc35e92290e1a025423c9129072210a483491188023444c22b80d30186004423c8429269917462009114812b444c88391292232115c069847f0c3e03a47eb81590b5e2682008c0eb21a6017c889845701a61d9c3b1926f012a008c3ef8011217a0f941fac4c12329025688380e91fae444c06182a5053e44648828095084200b41c88ca902b216bc2f34095a20e0a7c88282a5223203a47eb9113012a10ec75e910d1dfe074a0b5d11707ea05ac8cc91108b9b05d485e416ba226115c2e687670eca23b439f93552532441c88982a3054a0a7c88591050ba240ec0b585ac8d9b0fe47eb416b90c629ec28f817102d642f22e8c0e91fae444c1fb910d007210ac0e983951f760efc12a8a248b9b444c0698479085616b21fad113222e) (q (ReplayFast.packedGroup 6 0x5040a39081222a03d419791170006004426b890f0272465410c80cd217a2264741910d2222147c6d191128023000c03081bf028e44541978141210203d406e910f00fa42f401e8011024e127c259910d0726048c026903b02ea1eec016c431222500460dc833502e2033406590bd222e068c07a80dd037e466c8868039010e04ec17c83130ce200449f894a10a3a40ec90181ed09de10848884011a17a21c488b81bf0962065c24f81710372442c065910f0346037402d8061011a022c00880390372033406e806103f200b435a8eff00d500b6016910b037e1bf493e842908424444883838726c5023624f910f072600e488581a301ba016c0308b55012214543a3874f0022406c37e86bd03f20f04035821721d9021e88590bd10e2016c76a8ed70982134426c809123a64cc201ec07d00c206fc0a39115065e050484080f5027200f481d850b294100f685e8871221e05d407a8139098200f203ec061037e051c88a832f10e2050484081b300fa40ec043817127b5021e8879195098203d401ed19b221a2d543a3929914f6444a001c061037e051c88a832f222e068c0a0908101ea037402d8ed51dae19543248653000640ec0398033012a0be418582e705d2442c8cd910d007a443c438808d010e05bc85e4087a22e068c06e8175010d0236065829d1f4a49cc260926f16a9021e8858033222e016c046808701174414154808a810f01cc1368ca904ee446404382b124fd00f607a8ed51dae135c09c9195018a42f40ba84ef22220e947418dfb021643b4654803d22090256001903b00c206fc0a39115065e445c0d18141210203d406e931129c6243c260910f10e20236131910b00e6016c04a8b548007194c3248061037e051c88a832f222e068c0a0908101ea037402d8ed51dae013400181b9036642f404694e3121e02cc2858124816721c488784c100ea442c026807b02e20244102802f07220f9404ad26f24e60a8c8834091a21e44146fb955f002a4cea046c1b3217a01d40dc910b0196013403d9117034603d417c82e705d2495409a8123072205c4008910505520ca40458cad0a3e44441d2910f10e2479a045c32900ea09c40af4011a21606fc13682770516441c1c38eff06fe0e0456285391585000e026807b0ca619241978ed51dae0b447d2830b05ce0ba405984c109ae442c0968391221e21c485e807507ca49bcaaf9273220a0ac46549118800300448698001207603a47eb808b02e2000c0a09081001301348cb4003800240ec0748fd700b6441c00191170022434c0d191130ac6115c00480d3017e0244882808d04ee0a2c77f93410e261acc35c86bd22161bc4386832d03aa1eb485e82c70fbd024602d81a30ac6115c03b829f1f9a403c27886f111da07541679340811b000481d80e91fae016c8838003222e004486981a32226158c22b80090ca6192432a80d301823b54102826d0aea0cac85e910b00ea0dfca83408b800240ec88380e91fae000c88b801121a6068c889845701a6022c37786f111da3f34882808d11b2544c99b910d21da00c42d5828b26b102360048001207603a47eb91072226000c88b84570022434c0d1808b0de23f34882820501fe02fc060814105a24204173804d04da0244091408b800240ec88380e90006445c00890d30346444c2b1800901a602fc7e081d106fe442c18582d08003000c88b801121a6444c2b1845701a601cc04584790eca1d8c3b492990de202547e080890002008c88382c30119025604a90810022434c05f840e8117444c218808b221902568898003222e0044869856308ae034c01d817b01ae443404594c90111022e88980c3085210b495391108023000c88b8009018602fc0608e792076441c05e9081012a1b8c045827704fa004488290bd034e0814136817701e62082045c0950d8602fc06080c31cf240ec0768fd70066444c0698e2120ae022c88680ef2221025605e9081017e03040618e79207603b47eb8003222e002493788ed1efe051488a80ff102a03ac260910f02d6533404a40bd817e03040618e79207603b47eb80330006445c00486490caa444c05e8ed51dae03e42e490bd034e04fc0bf81fb1bf60e4411582250b3a16ac13b910d0862388438383be82ff02fc06080c31cf240ec03980ed1fae00cc88391130006445c22b80d31dfe43b47b187f1050a1ad415292992232415c0458311222104fe88380bf0182030c73c903b01da3f5c889805300aa3bfc876910d1ec60a14081d30d1c4103ae07f84d71029025604a911081af10c4a648a7a80db017c887400380064d3a025c3fd221d004600486530c9219540608ed504ee09f40254003a2261304008910d000601b47eb95390d6648a47cd80d680db01b406bc4e3221d01b6008910d01d240ec01f9113086213047cd874725320aba001c011221a002488984e3221e115407f84d319ee44541858ee32216000c81d4011a226004422a806787ee443a025c575220900460088009061603fc67b40118982002432986490caa444c76a8ed72216000c81d801121a603b47eb91070546134c88a804b034a42f4271910f00ce3dfc3599229244a53341c891110d4a040c214844c80cf05143cb908105ce389a025cfd7006601cc00480d326be3bfc0fd8f668023442c0df80111fae012c1c3806708064452033d10706fe) (ReplayFast.packedGroup 6 0x4d0423f82c5220d0246366802d207606348698189217a067c037855d000605c488980e503a21bbc47680011daa3b5ca8990ed0fce2cb2044c42908760dc423c402d80de05c42ae802d221a03a47eb809121a6444c06a80031efe022435c91170de246f2048c0e91fae00cc016910d02e2000c90991130122030c214842d024900b60b8802d007e000c00080ff01873dfc06a8dae816b130405a4095853a0342037c06f012a54dc88640a5885a40ea044c0e5000600cc7bf86b5253202247c284290755025604a91152226000c00080c3222e157c22b80a521a649247eb953904ba1af40b8870d02761eca052c0a52225030e1d88095000206ec924840908da463a04ad1130002025407f812d018504ee00084290862154c81d412d8006100488695390d721bc486980e502e2378c81d8189217a067c0e885631cb2445a04ad113014a025488640a5814a4bdc7eb40a580de049c0018171031a0292061c06f024d02966f1903a80df01bc88a9113093e0294096910d027e443c05a80c3027640ea09fc00307fe3f5ca9c86bd0e1a04fc47191111d06107c2e18429223211643d9413b80de04b488680a5222a444c24f80030276443c1ff8fd72a721ae437f8501027f15942af90d3222e11b48bf413b825a443403791152226127c00183e11f3610243a586ff0a0215942af90d3222e06c40c69528825b029403791152226127c00183cb078610141fb8fd7221e027c81d85bf21a6159405a8970813f000c7bf86bd0e1a027c26191172426434c5bb842d0d4a444204fc0031efe1ae437f809f0a0244442af810b8d4a445a052c06f222a444c24f800309823234052910f02163bcc20283c31fae449c37f85010aca434c2df903b013e04962129110821701bc052910f191a130488a9113093e000c00085532076030c88684051fae449c37f85010aca157c86991170362079a061cf9b007e10c42f540a5991a444c24f800300020ffc1fb8fd7221a3bcc01c9539083e154c35a91110d8a1bf405240b58986030a037d113093e0004259910d00de10a405a80ffa4923f5a05ac003007254e435a86fd24fa0b02037c06f0966443488980030a16254c218903b0b7e0e3c49f8345122501be259910d2226127c00183fb221e0e4c03780e91fae00e405a953881d30004924406f896644340008431207616fc026855321a605c40c490bd01d201bc7eb40e9833e039426080032a721ae437881d10ac6030ea249116818354e42158395016b4b6c35a40ab800615447889116814b0e541de409faa9e3dfa043c127024603ec25b4003a226021c00180131fad000e04f80c3010e000c869800101fe079c2b8852d222a154c351409f818603048878455010e000c869800101d2157407f81e5014a02ac04f80010186000c86980ff03ca029405580b506f23b5c76a808701de09dc42d91071dfe4cf42f340ff800606b486940eb8a2a049a052c0e90aba030c060910f08aa021c00190d31daa3b5c0ed80ef1fae0384075809f814a027c214801d00a211e48868767072604e493784c107c903ae76b8ed5010e030c0778fd701c20de4060910f08aa017c42d869901d643b2077ce3722ea4b02074c00321a600048bd80c38182443c22a805f010e000c86980011daa3b5c0c68185031e420485e80c31fae051488a81ad01d207ac07f80ef221a0e4c07c9117031e06b401a818d0d32042c26084d909a218cc77f804f0b52216c116410b827a1d4c80d84bd022a1f5477f8af281ff069c88b80f989a61542077c3791fae038476a8ed70d3200043f3844321da475c075c28f220e3bfca7c910481d3021c00190d3031a42040618fd7028a44540708185217a063c060910f08aa017c0008ed51dae15bc88b8699034e03a488680510fce110c05185e7220e0a3c476900f220903a6043800321a6061485e818d2102030c7eb8145222a15bc88b81a70aba06b401a80c101e601d488780e901d6444428f88e481d73b5c00190d3010e063c76a8699018606340c2843f07063bfa074c39301c21154035935f0fea3db435e829d0856393c3868e79222211fc23586072231030e00980868183021c00980870006434c0609081009a3b7a060cfd7028a0fec88a40b3a1a606b409c801d00f902467eb803300aa13041cf839d2222443c5749196810f021c886903b0006434c00082731fae00cc0488171016644540a29081242603042608449073a444496f910e8183000c86980910002021c88682731fae02cc88a81452102484c20c8677098203d40b8903b00660fdc88792df222206d40408ed51dae139c6fd844d085253a205ed1f7083502ce04382ba812b03d48cd40918002021c88682731fae100488a81452a3a4202046c0db2aaa0222045d3db2179021e0438fd72076441c046873f010e3f5c883903b0116023621886c30ece1c5c745903f04ee09f487683b72231022e7eb8431007e0ec400190d324de23b47b18eff01164204029808d0122443c90984df09ae4ad2048d0810006434c7cd84c12425023607a90808117000c8698145222a0b041c98f9b077e13042ce93711029021e81d840707fe4454771910e80fb0004037406188621eea001c0031fae0004203911502864924840403d800232e4201910d217a42040b9863b222e0ff4889887101ca158c06b8011802640ea001c1bf00c2))) (q (ReplayFast.packedGroup 6 0x444c0d0800d222201e4001800101ca159483289bd0e1a01b60b880891ced01160079115001a444401690810946011400580610856444a030c00d22220e5401690810082000c1de87410da204740b881730115011600791150046442c022804b81ca444a022c00d222201e40d082b1008a3f5c1ca802d2102128c020800324e639ec39f86eb077a10a4217903b1c6e05c405a9106808b016c06e91ef013d008e0079115222e00b484080030002444c0088565207601ec581911900463f5c01a8a3f0c42441a011c0112076003c88a911301ca445c0069111005a4204022910f080a44342158023085652f2022c00100f62c0c88c81bd001a44442368f73220a441c310848d0089003e88b80f9080244340069111000615748898091080e3f5a006c00d2076003c8698011805a03ac840400d80da003c869802d2102000c000911301ca4d340668469222e00340d1856303a205c40b980a1064e42f2006c061221a003400186ef11da54e47eb804b0006018488686ef11da54e47eb926f001e434c006802d1f360fd401e400f801a444c160800300c244340088fd72a7223b4070805b0106003403e81ad217a01d404081a7001e445a040c45501020004939829d01a211ac88c82a5220d0256078881481070184886800301061acca9c80111fad020e2608061221a00349148f9b09ae443a008c01100c244340169081012a130404180a5221e444c00a80db08623e6c22a817102ee49bc85e876726520aca052c08307fa0032041c095010600347eb80d509ae3f5c2608061221a00340168003221e1de4359922916aa134c4384095805a420403e90bd02ee005203ec0fd10290186200800d80c20294006804587f24432006c04502e2018400690bd012a445c0d3802d210203cc061903b222a444c35580ac808b0294061903b00c2011404a9117001a42f488a802d2102000c00080a10876418c889910d0abe128c07485010a0e130433d807d226245f40b990d281d300b484080f300061e0c36a88bb02e602b2052c0c3207601840228095222e445401690810002443c26180a5014210a421d9113221a3e6c39d94bc814b025488b9115221e01840169081001a42f4079800302e202942e64061812a445c2058061222502b674390d2812b526c061903b00db10fc21e8286801b003488b81b708d2020400080fd02de33dc173836d0fad008e39f876716ed003688980c32076445420580030abe03fc085818521a6068c05680e503a21bbc37586f30efe1c340d9800d221a10ec3d6842108ce01b4074400d81ca157c00181a303a21bcc38686ef0efe1b5c3758081081600b484080010dee1eb4005800d01d20254011410b81fe030c81d840b2226018488a855f0a6e00b48408e37087610f48869063094615cc51a40ffa226030c81d81710816018471b843d258217ec14340619fae038403040ad8ac200b4840800307220e7c1d2910d221e128c26180ac81d705ec00a40c3805a42040c0801480c34454888802d21023f5c01a805b0006444c2af8457266e28fc35986b90d7a48a437f870d08f210a407480c300c103a63c9922908ae157c888800308ce11ac887911909860fa42d992250a0a181c33f854307321f7c8da40c3a22a444c2af8fd708ae000c0169081006a4cdc35e870d026d01868868f57083e443a01dd54f266d0056883803b1fae00540308057000616ac44f827704fa1112030c0c30077101400ad113221a29ec36186d724de000c6f18fd7005a420401d80e9222a005425080610236012c53d86c30e7e49bc35f843100e6017c1c98f9b049a0efc34d866704220b8479a4061805a420407990bd101a465423d910e802b29ec36186d701b600ec0308015023903a653d86c30dae036c25188bb002a0182046c45508620232061cfd721da000c8838eff1a5d02d607181ce814b3d5ca3388ba80fb0fdc1fd807c812354e439988e280fb01f40d68423035a4434889855d00063b5476b8fd72a721af438688e322223a0c2e385bd1f4901f65d190d3221a44540169081094600b48408003232a23340b990bc805b01bc016807d0122443407a9113027602d48bb8fd70186029205ac52b0c4d0296aac903a813f00e47564091a2260fdc887802d00060004048876711da02d4888809f20763dfc07f409f8876154a048c3f7221e027c075807d222a115402a802d00de157400180e91fae038404880a508f240ec88884291efe0f7c35c86ff0b56164c28284c3021503ae0168914814b01bc2ae80e10122029423c40b580fa445493780b52999027e03e802d0002027c1cf8281222239dc81d842d018610147eb409f893e443c0168003000203ac2028fd7013e1d9c4768f7f20760f2c2a9409f81c201f488a845500de15740488479207610a404f40eb895e127c887807d222a1154037855d0006130428087810efe48a43b394cd222203ac9bd857881d711a435292a9085240ec06d84788187000c7bf86bd0e1a1ad494c80d500de157423c845922320f348834091805a444c000855300de1574070808880fb01bc075802d80de15740018171005a40ec026818d0312434c85e819f0122443488980e503a21bbc476953900fa3f5a048c02d207606348698189217a067c03a817100de1574001911301ca074437786f311da1c34048910f00be11544de80e91fae) (q (ReplayFast.packedGroup 6 0x470ca6a418f87725294254415fa32230ba09fd191031e30bc09f818f2322264c08a8d76827f17840c79191185e041c3458647031e464428b91e911d228bc3f28197027e057c087899282bf29545168a4b14ca235c23a848b02bd065e0c7868b020e191c8c891e9181e065c6aa87e5069a29120cbd1e92322063c607811512e9063e09f91c32322023c00082332686063c09f868b020e191c0d087e5032e2bca0d0c13f2322470c06189b2831f063c09f819f953a065e11980b5a322470c05a418f827e46448e18115018623c209fd1c3177a1c8c345810723862ef432387e5253e31a2043c8bd031e021c2e98c0b09d204fc1e8867b06960d3419f854103be24e411082230a66123c8b084b6810f22f40cb808709d214ac8ea8f06810f13a409f8087033e13d4609834b068a223c5b3419f92420d2c48341978c16063e0c7845f032e13d44ca4197840630d41e7834d067e291c4f18cb2831f25ec2c083cf032e304c1a6833f068a292465a89e3031d065e27a8663124225f433f915d09160bc20c7c94f09ea33d20c6c77d013e14843af41899f5e20f412a825320d500360068fb9049e3eda0c2c493103d06068678fbd028a41720bfd027205a10ac81540f981ee03e46b5817f0bb231ca0bfcc55077216943d887210afe05ec08a892882f70bdc31a88dc81ef19645b080f681f303e41008c23003231e455285d9042e31cc4b6865d18ea488c3d38735067e3304823883518ee315430080ef18d905ae93c89d482bf13cc969415d9cba039c06c8fa8827f402402340c7818e044408a899c8277017447041378cc63a5a096d36b052504961e88844823b101447d411b8b320822089c5f30c11023601f808c82171214923947c821300dc918894281ff4dc40b440fd81ee308a07cc345188903de19f8cc081df161c90f40eb8b0213ac4ad402d8ede1e2c01640e989261e22072c87f1e0a0da44b440db8592213206ac2170b4a48cc17b40d1a1261a2485040c3846602d60478000816752c431240ad81aa3ddc85a40ab9222274a052d1dd186d02864a880930e91027e8a7942681233bec023408b8686237a044c52d12bd021e1e8852b17fe1454029808681073fc4a6f838c810319dc6c4407d8cb620ba036d1ed16262e7c1098c2a801f1874007406787ee11ca030c20b1449012e2998f00808b317423a8c86807b013407b8189024500ee1198000805b12141b3402b9256043c08a89f9097e317a011c3a709cd00566438c830c023212008c22704d6004400a834b00460c7c8794023859a0b2c5444015802a459413591bb002229d4113831f21e60b3c1648827164a2dac41484fd238a04543428283022604243f185850b06522487c8475234900568b2801114ea089c00a8023063e43cc87d88d309f60b22011c015044e459413591bb002229d418f90f321f60b3c1648b2509ea47147ff8358802b00441359165044e145427486850fc629d43e1850f063e43cc1678359059253745924011a3da46ea007c8ff1232084c475400d9f6a42c412990b28017198433f81ff0911000e6d48242800300042d6800f222a00b4840800b1fae00d400691110006128c0609112801f0fec000400b87fe0006007800b21a605c400a903b222600040708010800300348888001221e53343a786bd001e002c8698171002a40ec016908100063f2c008ce871fad003e000910f0016434c0069111005a42040019113001e45f47eb803501c200ea007d1130002443c00691111daa3b5c2ae800f002240ec06d842d22dd004671b80ef088244b2007d113001a4444887845b00563f5a000c00b21a606b4000800f03ce004400784c10016434c0d68ed51dae04f43a980228057002c869800d222200b48408003006a03840489337221a1af43868479085210b4712903a804700b49b291150016434c0d69081000600040f2813d232a50a48e190bd123e083c4b78155126d004600784c10016434c0d6800d222200b48408003000201f413081e7217a445c28f88d10a2a0c32007c4c10016434c0069111005a42040018171001e3f5c01a8011012a01f485e80ab0ade445c88981a70a3e03840ae40118982443c88a84c3222e004400e95688023003c26080ab02e2002c86981ad005a3b5476b852f027a04e400a84090ea600ac81d887325761fbc22183de801f1304059800b8016444c2b180e5001a444422e802d2102000c007910f0022443402083950856024423c8fd70ece0ff439f94ad22290046033800f802240ec00591130ac603940d1800d2222000c0008397001e44342009115098648943a5926f0de21d9c0368a1a801f003488883970016444c2b180e508ba000c215809108f23f5c3b3800f24de4892007c00b005a130c1fa803d2229002e00691110016114c889400b808a4464011910b0342003c88a9117001a444403c802d210200040058fd7006a037403080808017445c02291190002008c885804b0016020c030c2a903762192005c00f222a0034888802d2102002c02f910f22260fe488684a308560182041c023221606840079115001a444403c80030eea1bac883837f03aa15948894045808a004481d408180b60202022c02322160ac40d0800f222a00348888079005a42040228fd700b600d406e8081a3de3ab2022c045221a008c88582b1001e44541fc910f00be) (ReplayFast.packedGroup 6 0x127c2498c8d0e06472c34b869108721e5ca4080d30fda00340a282f5124100360b98e25001a0a6c4a48177135105ce267800d028605cc490821711a9034e00a87ed020e196433d80d31f9e3f4c7e88fb5299a1d1c3a592990dfe3e0c2818f9f028638940c040d3828a00d428186ff0d723f2c75680d301c21554866417b820e4dc44b0849303623c0a08ec92101f30cfc49e406f869a21aa015c21707720bdc38e871f0e7a132a00ac5e10bb2005401585df00de03e46e591c30342085c08e892d18c2316408a83b901ab063c31a80d4823b470c0d08d77023a04544c9411d85be085c06a940707721c7439e935c81f301bc33791c3034203e407dc53500260ffc08e891b0932461c12d40f98cde470c32c85df060a03e45b0833f198503e610b94712146193434188cb044e0274117406f8cde470c32c85d90bbe30940378b35179a0d0459990a322c6355c0f2406f8bb2470c0d08c010bbe3094616892117e201bc27c8c2301a3258c0ca854f242101be1dc85df0bb201bca34879f01a206f407c888f184503e623a8e9d0ad50346202888f1af611d4611402b802a17646ca40158bc206348e180150bbe00ac0d0834b01a22d345bf8b9b120608cc08a8215280e03ec38c40d1831a177c00a91c3005606841a5865901a203e45a4817b0e3a1d14a558b9882f7470c0d085df06962df408a8b4900da501a07dc2df0cd21f1a07cc57f042e4df40e887b116861c8408a833f02f62cf459a8b4081a323d40e888fe80570d2c5a281d1170d00560ea85af23860054009812d04ee17840c6866f0bbe068420283ff1aae223c0ef80fb005615fc10b937d03a21ebc3d480f90eae1f3c0f584c718a224945bd8c5280571014009802b18be259411a8233210e44840a1836321b100ae0fa82331256315c638802b09f211d406841f583da04544ab897f08ea446c251912083db421c00390851cc2420a07dd4eb01f6207a0efc27703be35b44c58c7d1b6e08cc27c911d224240f4730911e802b17840c680672386196434385df03aa068400a8dd103be428c8b181e5813a232c11741df83ca085c632866905be08cc0ef41e5842e15fc0f2893118b604547a4923302f507964cb823305be19a410b8115098a1c9417f4015a386019c0ea81a10bbe1a1c2f0818d002a07440fa81e503d907d611982df0cd20d4c17d81f50e4d07b66a18da7131a35c40f6853712c636ec5bd877303eb1d14a558dcc83db12142918dcc83cb470c32c90a322c6232c0314015a38631fc2d791c30afe4df43d3873503ca086c6428c6f18ba005407741e5842e15fc9be87b10e420cfc3d487cf0f4e1cc48e180f903d6131c0f2862f05ee31a408a893d03ea24920f5c57f26fa1ebc3ab8601125e31a408a84f9094e18d493541e58afe470c32c85a10b72131c31183e10462126420481e503d6428c41a81af0d9d07ae62884f9122d079636587ed2146556a0eac5df03a9077e3e58f4883ab470c635818d1b22074611982df0cd215fc3e5937c839f004c3f9829a803b00a400e91ab276d06362f0818c837b019c3f681b5a6e248020c6c18d1825068633781a0831b063461a41b38536012471941b187ee17f20cad1c30a5e07843cb8194831b057c2d7861300de470c0c681a5224506368e1888f031906961198bbc831b248461184f903190686a5c84930fca067e1fb8184831b057c2c38c39177a30243968c8d17ed057e3008c3880df470c1248d53005210441c6406780de019c8e18bbc80cf019c037819e816b177c615406f8bc201bc03391c3163a02d41198c86827f4dc47bd40c3869a2692037c0670bbe470c8c8806f01862c4c2bf91e915fa0b7c478854d111e2c340c68b0480df177c8e18c7f00ce15fc03783b10b3e47a48e18c6b027e46442028aa9011e06840af8c7a83431ea43e787af0eae187c7a38c6907963174022944b200d01be033813f0d16191c8f491c300de31ac2ef8c7f0afe2aa49be87af0eae057c63d8f4718d212dc299872282bf223c391406f80ce46448e180c30a9a470c8c8868b00ce177c061864700de190c8f492b3162619640af8b35032f428c539415f95fa2b8c5fd8af280df019c8c891c301862c34447854c80cf177c0339191162d019e8c891c31906065c0af813f232201bc10b94070e3a1cf49118dbd02be01bc10b813f280e1c7439e92232322019c0d084f3132506868c891e91b25019e87d9371027e425402980670d16191c95a406fa322372a033c06702be04fc8c891c30bbe0ec41a58b97169629f416f80d480cf1a2c321865900ce177c03793f129fa428c093406f832e04fc8c891e90349019e8c88197027e1a2c32191e900ce06c478340678bc2464458b919107a6184c033868b0c86383495384052386023c0cb815f027e191c8f481b109721544474806f067e0682037c06f21fa09447f441a1a386464404781a1045506c625a81a58aa223a484b41a183f21a2c323919109720e3c17685c9233e331a033c68b0c8638348c8819723d206842a893f700cd06863458643146646341c740678c26019a0cbc1970bbe223c0af813f0d1646448f481a50f5e1d5c0d881a1069a0d2c52289c5090615242548a2c8363223c0af919128390696447815f23225074447815f0d1646440d0888f069a0d2c4e28549145a2ca453141a182be46449b94197a3d2))))) (q (q (q (ReplayFast.packedGroup 6 0xf6ca3c40f7892619749fb8a5e81a70144249865d0cee01fc28680bd26021c0c98183a30dc2001ca8680271fbe474c8fe8333193502f603f80510cee124c32e86970d2239fc1d185d90137166c511862c80ff1434028849328be52e44198f030d2e1a443708e7f0cbe07f42db91fd0dd1014603f805105d60ba4173850b29663bcc05e812280ff014403f82eb01364c6409180fb2271014602882e905d64bb41e882e905d6014403f87dd024604b4a69405180fe0ba4173809b00aa015c028890b017a1a5c286819b01ed01fe17382e900fe026c28580bc8137124c2fd809b07b2014c14d40bd89264c0434b853312163c0c36985b680ff01fc05e85090a561eda05ec2e900fe034c07481e880ff02f42fc807e817b02f4174811b025b1a5c11583548237142c06480c5092651bc2ab810b87ee499a05ec64f245a14ac78382eb0c9e19dc249865d017a009a07dc2eb05ce04d48e840f78b261d42069c30b06060e22068c3c32965030e2c981e9063e030c00090df21923f0c871902504a210bc57040c38386071a060c67307e2007c08d85970bae1862041c1d7071900fe7318e650d3100ae7fb8d9c803b24ec710401583ee42fa004c12700264bdc48d4007800e13040044007800e00340158007001a007400a8a8f0cb22cd401f40678f0e092a00ec007001a0074015c5df15ed0076006800715aa2a3c478801d15ca470c5518afb00560b7c1dc81150b0219a40858af48057176457c401d800e003454791c315460b7c00a85e1163a17642ef8af915ee19a400e8ad515f615fc300802b25660ec47868af4807f0cfc558402b89021e4457a87bf01dd0076003800d002a2a3c3949163069629e200ac007001a030c547400d800e0054006854c802f10dc31884a8801b0054003800d002e470c06888f1003a2b64584811515fe121430685df160d00768e181a115e5005e0068015060a03da006c0150cde001c47891c30cb215740d0801716c203ec55784f90019005e2f08b1d238606842ef85d911e2007427c8aed15d62b4c2bf8475002d00762f085df163a470c0d085d911e2007423a8ad315422b6c01f8adc803b177c2ec88f1003a04540158b0f15ba40342c08b14805723c48e1802b15422b6c01fc57f15ae2dec24294390ed900ae08a86fb162500762f085df238606842ec8aeb15da15fc58e8ad3002f2bbc50c8ae6802b001c54e400d8d96065a003c5d9000e00268e18082800f00540068007002e00248e18007001a005c3cb8419000e323433791c3002a003400b818507ee0d5c1f784210cbe09241ff85df0f321c2424f801d00ce1b94060802b219a432c218817e805700ac0a3803f1242235c46381d111a90306880851121fd019e00a85df000e470c3848c8d0cde003400b818507fe0fdc32f824906ae0fbc210801d0f32124c24f84cf005600fc0b589ef14560744516402ba0663e7c81c9035206e00e4015403f8d6e05d47da90b9217604bc85b802b828e030200ec493093e19ec0158067025a00740e280d3007d04b661182171a7900fe2318fc51f7e3ecc7e48f9d1f8e00fc02e81f121e20e540a991a481a7094406990d52046429486b875509c6436a069c1472181019e490821712ad00ae3728251006e00ac033814725ba3ab2033d0d5204610bc86b402ba23a1444890401d82d6085c51540178926177c33791c31e060fdc202801d0bf9001e00685df0cde00548e18659024e019c3cb80d3002610141ff8007002e089c096815f1caa53ca00bc0d307fe101400991c30f2e019c00b8015024e00342ef802b0c9a45a41c6873725e5057e003818f02e605ea096c1731351034e006801500ce005c8e181270cb219bc2a294f3025a24f4069815f1e6208cc25d415f97562f32096d1c3024e1964337854529e60cfc49080d3185e08cc0ec40d39f5a42240a3905e8057001c13b812d03da0604015823313d60cfc4e74067802a049c00685df238610441b1801d80524dc41248188802f019c00a800d0bbe19bc8e18659002e057c0c683ed01a60e14a3b801d0821034e0af818d07fe177c1c691c300ce034c09381b5031106368e180670bbe19bc32c8499031a48fc0ca418d8cde470c32c9477034900ae51c8a5d13f6278416f802b145a17ec0d98a04830340644c48e611071057e8e1806701a6049c2ef822702be0e140c48013080a0ffc003817b0f2e05ca0bdc2271352235c83d907520e63b8c83c4173844e4064809901f131220e4771800e82bf470c0c080670bbe089c09391c301a619bc0bd4017a386019c0698015024e00342ef85e10cde19640af818d28ee005c0b981a5893200740d240178bbe19bc8e19371002e06960d285fc802f1a342ef866f0cb20fdc00b81a58caa276a00bc6b104164624511822b05ba013c17b80170e3a107c39e88691e92506a0c6c0150bbe00340338127031a470c069866f0cb248fc0da818907fe12640cac01d240106368e1806701a6177c113818d070a0624009840507fe1e5c0c7c007044e063c835907b20f2404c83990751dc621aa0c7c9a9176a08cc828418d80ce177c11391c301a619bc0bd81818f2e0cd20bdc65505de17f40b9c3ff0311057e03381272386034c61a861302be069484540d3a2a20c04407400d802a041c0068f0312c1003600a8961238619bc1fb8405002a177c0bd81070cb2) (ReplayFast.packedGroup 6 0x26c6d380990f364f7404d8da7013e34ec6af85f90cb61a346d88b2d1b4a13dc34287e90d5a17746d984750b1617546d6409f8136369c44e85d5024a00846d68da51b0e1e943f486ad013234ec2ee8db32a1636c204dc4151a02006404d87e30d0a19fc1bb8fef09ee006c6af409b8f52488c6d84099a7f61e6a048c0071a0101fe19f8cbf062a340203dc04701321abc0484079866e398a03bc3090b9d01d604e8e4680e352ec0d7940480b3027c03d80590cfe211c03d8665109e0cfc03d866111620164342807510be1a341738071100e22ac27d84d5111501d6043807a80e7021c3424071904a22dc10b80a480b321bc3f187bd00e2032445387e30f1601ec03a807900fe01dc04d8059003202a4448405980f201cc7a8942906ca3e4c11393710d620e3402c81ab1c8215f40b440778fc61e2c3de807b00ee02f400c407780ea01dc44880af114a500443b91570c62482205ec07f04161ef43d48ea7077602f41a5868d285220c49b889411466170203fc7bd0f1601fc06180ae81371e2c03a80790136034419f80c081a31e2c428833f013501fe03d807500f21a3403f8ea7112602ec7428809110d01fe346807b00ea01e44488e85110a202403f859281931f8c3de85dd00f201dc45985ef0b0e503a060ce8510a5026e03a8079018101c643780710fc6034403d8019114a01ec00c80c904ee1f8c0688813186a196c04d80d3165a2042069c7e30eb601e403988a11d3e20449fd887a81a31ef403c80770bde18c43c5807500f214a444d40c9906e0d2c42340c190763a1441f40718fc61ef443780711d4e0d7c3f187bd10de01c4753878b00ea01e441880c10192224c742888713c6008440e88a081931f8c03887bd01873a9c05e40c190de1f8c03887bd1d4e210a038c7e3115622dc3c5807b00e201d403c8077218a22c4423833f0696217c41b868d05ce3d441348f5d0ca2222c742889a814b488c7858ea680f701ec05240bf822a35aa05ed2e510b102be42a833f108102a67428884814b21bc04fc345108d026e8fd816c810716fc2bd407b80f622fc03ec51b000d01ee45188bf00f602a403e808301361ffc19f87f902ce0d343fb409b80fa020c19f800700f21464289885111020c5404f88488107001c28c883a80fb211c03c80751d0a1e3c3a1878d0ee2001c2748eeb0cb201cc5bd8117067e1fe43fb8b610ffa02bc74f88030bba201203dc00700f6144c446407b907e01ec41f880100fa220c346834d101601fe0548e0280fb001c274865900f201cc08a920d067e1dcc3bb88530e861b7c18a834d1096202c8d88b61029210d443a407b867e214a028c0c711e100be1a7802f069627a2017c277012609dc5e540259cde397c3108e748047020c0ee4021804a323400d80211e9a259c5ac850b092623bc9ab8e7728f604c42ab918d0bb21e5c1e893710b260c6c80a8a6e8043008c0178021003601442fa95091c060c6c3224051805e00941e885e2807b4c9c14d40238042008ca84802f00360c74012850b191a127c2ae84c100ca1cbc4aa861309fe1e0491493f7228a53341fb913e804700941e88051248617d4017801b07a60f0c285849300f601f43f280e9023e32649f4826900460dd401e826680fb00bc77b807b80360192028c02f004a0f441d88c8d003601441a28c2300f60194614407b987201946ec8bf508ea02941224051803600941e8802f076232340328d1d1bb21cac66c8d1319fe1804786402f8a16006c00394a8804b52cc285802500a6124c07a92b4804b51bc34b8ef3191a52cc00d829b0aa602fc9084023805e4fa4a9640218a16006c348946f0c86124c327864b033e4ce200dc49300a2006c646850b00420f0c011842500c6015c33b813301860c1c43340238036197402680210cee124c95f4021a9663bcc029930280370134028867709261974011801b00f6009497e86568037124c0108ef30a16042c64680211de653a42498761078601f408f802f0046006c285804d00fe19dc32e809b23a653942f1409b8d1a030c03183732491008e0108ef30786124c3b0807d023e01444b38135004e00bc12080c0804301f4285849300424c04981402180fa142c646804d00a219dc249865d0d2e1a4429584b51cfe02f40e0809b0b3600841d4802326ae4ef204dc50b07e253b4204407d8a160134028867709261974a6980d129664ea434b869107a604cc1aa89010135006e02680510cee124c32e801b00fa39fc06494d301a21a5c04d40c98cba01f433b80510926006c0268e7f004a1bb407491d329ca01fc2f1407d8a16014433b84930d1e192c3489339096e4c04981811f290a4924061401b8a1632340288677092619744b381330036192c99c949b14be018c03e91db2491006e28584930266323402886770cba3d7c73e80d3003603a42f493db260250a434b80bc803704d409989670036032409182070aad034ea6994b30d2e0f4c1aa802e818701f41cf83da817b18b42db407d82ae4804031404d9e0a0f447798d1b07a23bcc7828c8d009a014405e8e7f0b2a17e403f85b727de1ba2026c051017a39fc2ca849300fa17e403f8c8d1e0a0f4444a8ef3075a04cca7681230b4e20642ee804d008e16dc07280c2817b1a44780407f80fe0f4405e87030a1a124c980807f00a219dc98180d30c961b8407b83c7013a)) (q (ReplayFast.packedGroup 6 0x4d1a056c29f04ee16bc32d86590cba02b476e95390d661af495c92290e1a097c1268ee10b860fc41fd8ef51dda188481f9129010e35fc6e788fd1b3102b632d865d07ee536caad8ee11dca02749c2812b0e9e036472b406d802a1a4c32d8011003a089c995801f052e1ac49b881730b5e19747918dfd1df23b447878a77015a3c5c6b1840129b6556c7938f1f013a01b49c2812b0e9e397c06cc6bd1f9502b62d78659007202b478d824d0e9a481418d82f9047d02b632d93710b5e170c1f883fb1e5e3c9c22c806d266e1acc91c813b047e06741bd406d8cb619740a2813f1cbd005632d8659002a089c0fc932304ee3924018805700a601b47918dfd1c6a3c5c72f8a771c4210c449391f11e3605141fd8f2680db01b400a81f91c92014c02b80310cb6089c13b932302e6004432c815d015a094c7748e2f1dba395c71084310d8e249c8f8870d1dc2051481f85c307f63e5a056c015264605740fc8e4900ae00c432d822704ee05cc32c8e131bc2382471084310d8e249c3868e0b207e170c70f406d802a4c8c0fc8e4900ae014c018865b044e09dc0b980110cb22c74036815d015a384c6f08e090c4238842188e1f124e170c70540ad81b23ba472282a100d602b435d8715264903662d7862101b23b747b783d50b863d8206cc5af03a61acc35a9229253209347108e4b0b8638f2036cf231bfa38d478b810303a5005601f8eaf00223b440f88dfd006e29dc7918659003a2c740b985af0cba005413b8e150476087c35986b5245248e437a8239257a0874aa2918b05be170c5788f1b1c9a09340ac866b09060e6c903403f8022007458e81730b5e1a4c01f806d1c2637d431095431c3e1c0400a85c30e9e0a6c046ce0b29fe0934707406d82e6004400e8b1d007e16bc3498a7700da3ba43108ef5002a170c14d8ee11c2a1acc9149385049a3b94a6d8edc80db05cc008801d163a00fc01b85af2462550a01fc5af002237c47548ebf07aa188475d85c31d91007600e803f1be2094c754403f84aa497200ecdfd1d5e0944768401582e616bc32d8659002a004458e801d1bfa3abc7688a77047638542b386650d6625e491c92bc803b16bc310806d1be23aa476483d50b863aea00ac0111c263ba47918ebf14ee094c19d95428023196c32c85e3003a196c2e58015044e00447098df10b8a387c3108c39163a08541098b9a8023172c00a801d007e171432c865b00220de411385af0802023406c86211d923e5c12a80370ace03847be84ed1c99038632e835d1519036632c8b1d04aa05ea046cf911eea3afc1528255006e05fc35986bb24521c54a7f80d91f02536c722403f8cb2196c2e5801500220de4113801d0b8a04c40b78a770b5e00fc7be8f6f1d9209340a8817e807f0a943108c39163a095475d8eb9049a1d3438a834b05ad005613b801d0b5e1a4c00a8e130b8a387c3108c391c0200fc0c08295061253d201fce130c420a9470580e71c1209343a68715068a0b5a00ac01d002a3dd42e28f7d0c422c7412a8f3902da3aea00ac5c504ee00742d7865b01c204c401f8f6f007209343a3874f25321af4710817f1c960054764403f88aa29dc00e85af0d2a196c349862118722c7412a810f1d663cdc00a80e51c8638e4046803e821f19640aa408d821e0232098c65902aa3cfa070c69303020a6c14a94db01c23afc7c08037297e05fa070c0e11d923e1c01b817f02a24e12070d4f50c422c7412a8130803b1a4c7918dfd0b96038478d801d030a0a54a7a83091e1d06166fe85cb1e363c8c070801d00da3aba00ec65b0cb206040e48015044e3c5c0188e3504ee00720c0c057039105fe12a91a682f705547594175866e397a0b9c65b0cb2178a0b7c1691c12010c6f8416d8cb61a4c0fb830929ea4cac113416b8cb6197409f4169807200dc75c40e580a6072204ac3fb08023ce479f8f3701c20e4c04a80e482bf004c48d415586120c6a0a9d24900f1052e2b38e5280db196c03641358cb60c240368eb282630c2475940d981b20a14169412f8a5e492a096d1c1234103be03f8dc51b8203bc69f412380e6236a08dc7231779045e32a82dd24b612f2085c6751795022e1678bea80e701cc33f86610116006c5d0808b02163c2400d8493026619742f68bca8217022c00d8b950116006c34284fd005e241a045c08b0d0a042c27d8bb882173024a01808b82161a1433f866119c21754342807f011613a444792e7130a049c4b080ff02aa089c036816f209d022e342811704364f6ca14808a822f1a142748117128203fc1a1888f1309045e342867f0cc233842ea80bb03c2076c048808b81fe022c27d83431481042e13c868481ff32ac27d893c81ab0354997405980b211da07dc0590b1103de02c8a0a81d301649af40e580b2387206ec0592099035602c869e81a7016475140d180b24c7a064c0590ee9030e02c92728183016435040bd80b247ca057c059248102a602c91f480f301e47a040a79e124c0a052c3b9042e035204fc2b9070d026e68a947f19d102662fc80a70419024607f942880ff306404c8db50122016460c807f18de0b7c04c8db509d2144c28d85191b0e36944be8d5f25a219ac2418115236253743bb87570a7e14f436d87250ef61c8431b814902960bfc90784cd05ee037415685b1270d01fe60c809900fe36d204ccc192812) (q (ReplayFast.packedGroup 6 0x3e92061c009166902f60048834815b0024a8640958012428a046c0090fdd022600494ba81030024a3140798012195a03bc3c5140e04544e840758a4a3a3c2b4406d80122d8202bc06d079614c4191881b191a1e549a580cd00ad01b60bc810a80d700249404057a50e04e424b84bc807f00840434039822a00de1f594168067002434c401190c2504400881a301510096004852f03c217ec03a90a3013a44e4a8286152789007ea03811509ee111a00ec009196d005600480888023039c0e5856a8013004432d8693001201241138e4903f2260a004c011080e002400e83370982041c00f80150cb2197448f827b002219640098e47063d007600f80110cb619643498ec30ace004c14d400980221a5432e80090d26007414d801f0cb619640a5401f802a004400f80ed0d2a196c32c8693039e004c139831f089e08a200fc65d003e00944b0401f8cba1a540198025003e39c42bd82788067101c00840258cba004434a815e803b004c0084015802a004432c865d080e3d0413d84c100f203d4a7540159e7e004434a865907fe101c2028f390af63d0479b801513323b8c0098e38802b00440768f410cba4bd40a94011807e005400e80110bae1c2a00ec01d011a00e43208659004a02040194025803a3c4c01c8ed90542381406f806b0022187c32d865d06f20b6438888ed2ad6385401a8eb5027e399a00ec011011a009434a865b0cba02542878e3f0812007411386b126e2556c02b8759013a5574991808d0a1e130403b8011004a18e432e863f0bfa044c17c837912c200e4008861f0479007604a8039003a00dc320806d066a023401c865901022af201bc039003a23c404686590cba0e24103831b024e031c17c80371bc9025600a81bb00221a4c31492c50029023600a80110d2618a42eb85e50ab501b603680110bae0054349862908e20afa03bc1751e4d01b600885d7002a00fc38581b700da190401c801d0d260a549f6406d8c82196c9b89586807f004434986288073004434986290bae0df440b91e5052a04d2019c3191e65009600a80110d2606ec271862925360092017c3070635007e32e8126802b00cc7008033002a007c70b84d71c16017c7098e1b08ae00bc2608659007238247cd926f06360c1c184803f1c0900e600f80330802385a019c015003e0044349862914ee00cc32c806d07f60fdc7938f951e823da422b831b00ee00e41838eed011a3d62036c4c10c7218fc273840100da3ce479b8f0f072600e4319825504a63acc1be800080db196418d8307061201b47b08f171ed63d2c76e8455054606a412980f680db00e40368f791e363d3c7708457011b06a4151825301d101b601c805b08aa3e6c1c9926f0c6601ac01f8f2b04a63bc2035ced904a63c4a01fc1a901ba030c1518ed0806729dc26086591f163e3479f84d71eea1184200831b1eca0c1c1848b551eaa3ba493780dc802b00cc53b805b0022007c30f86950cb200fc7938f410ae63e2c7ca92a306360c2422b8f591dda06a41518253002900fe01986950cb2197428e85770cb2197428e80110bae1a4c314865b1fe2484c40a82f900524dc48e6801d11e200dc06381e1063e4fe404a8000806f394c72f81091cad00ce008801f0c3e196432e8dfd1c26386c70b802f08ae0fec705805f0a3a4654700855d1bd24a8c23f81a71c0a1d8c15180c8804b11bc507401f804a007c017ca7701ce37f2012c69509d215cc00886930c52196c7c680251cde0cdc26084c31eea175c23783f313ae1ac475f402581ea197476586950cb6196432e86931ef6528479f8ebf29960a6c18f80bb0acd007e274865d004a386c00f84570abe00bc6f280f51d96049ca508e0902e2035c6f0402f866e128c2618e0907ee382a012c011006600bc3b388ed255a1a5427485730c72196432e863f04f613042738337004a3c3c03c953b01ea3dec01c817f1d65009600886930c52196418f831b00ee0be4183838d004a05ac72f81611cad0096008861f003a00941ad40338d2a13a42b986930c5218e432c865d0c7e3cac13d8f450982139c18d833700ee0be40998e731de23dec0848ec4805f157c22b9291002100960b48035006600dc2008e5303e638aa00fce171c26197470d95510abe35aa00ac02f0179004600881730b5e0054036801f1bfa3be47688a77054e48e4359865b0cba38540358eaf006200d49b881291cbd007e036801502e616bc008865b0d2600fc113937104ee4cac00f81ef011a29dc0128ee90542550495692390e221acc16983790159009653b86930cb6089c99581ef003e09dc9b88b1d0b5e197406c837901c201ac01a81291cae00941ea85c31cd5038635986bb24721c54aa082d3053e3b3206cc6590d26196c113932b03de007c9b885af015a1acc91c9541063e0002056c65d00d600d40948b0a811b0054349865b007e089c99581ef052e01b458e81730b5e00447098df50c42550470f87010b861d3c046406d802a05cc008865b0d260074113829700da02b47098df51c0237e415080e70cb6089c13b85af0cb2554c18d837905f208fc38092ad0e9e1c4416b86211c3e170c04640ad8d26196c113932b03de007c14b86b126e216bc32c865d00b629dc1298ee900023b34056813f063e395c0a281411dda3a4c20083fb070a18ec76e8ee11db23bc422a824d0352) (ReplayFast.packedGroup 6 0x1f8c3de878b067e0d140208d231bb653446688b6f22ad01061a68041004a346490a8d1e808329ac90a8a66805b01cc3f187bd1a9635345fb8d47067e47243ce8ca5059e09647a88cda804f0024023800304460884013939f25ce4f92013c009009a00940978c9b0d1a0b9c099894a800716340018019a8b62c645e540038b1a14bc00480470cf601940f094450936000c2d4806b0066018c11791df0145005e30089de8013005c00480b6802f021c00b80091b9a37446158027004a36ec03f804118fe429c3f1878b003200b402b8d70803300246dd8d4301a20062020c009004a36ec03f8dd11b9a01cc3f1833f0f163314a1480e9029e35c4a49802d1a85009e0048b8c8033040c6c84017801200642f880190012005c0128b308033005c29780810112002411491ba802f05c4004801704ee00641908027011201a40328379008601fc63f88a91b9a350c6b8866509ee121434087e30ede1e2c80293051f12524c0798041076614ec0ad86e30dce03041a8858f215501a600b801900d2021e00494b680d317d4035952b2851009e0048dba8033002497040178012325a008d4cf004e00642ee8b1d04ee005c5798a9d104613dc1a6854d0d0a4fec3f487eb15c60d14356876b0022111a013c0190bba2c7400b855d00ae008401384ab15f649c403f40278032177458e80170baa015c01080870d0a1fa43568ae308ea162c58b401980122c4a00bd34313662c3400b9335004a2c645394017953a0d341a58a8500ca26cc0128b0c80130f3c03987e30f52002400b85930416488c9e083ba802f0f3c03987eb0ed61f8c3c587a9002e024403f8493092e12040348533015e006491185a507620eec2628345020e457c04e8099051a0a447a88198803301a400c820b004d00660488655002e082c03480af0bea0f3c03987e30f7a1e2c03f84810032167433d80a928aa16048ab9209029e096419c85910bc60b8c8a940af8122193470180168133021c04c409d8122005c24980870a660f3c03987eb0ed61f8c3c587a900fe120491185a507760ec42628345020e457c054809999ea341c29c807481230f3c04880730fc61ea400b8009015e164c05c8121023e027495983b124ee4ba404c409d8122027405d8217266502ee00b80690036002405785930172047c8cd80730fc61e2c00c8c35112a308c922807e8173027400b8009015e164c04880730fc61ea4a8b83b124ee23e461a40af8416027603987e30f5216941d88017244602441dd84c5252a4a72048c0730fc61ea400b80090176082c2d283b10122545c1dd81070989024603987e30f52002405d820b244616745e79429128206ac0484099986a4be41a280e11a2d006604c80af00310266004863c808700145194017879e0024021801701323e3c04e409980e61f8c3d484370c56026200bc04300e61f8c3b787a9015e005c1dc8437032218ac17a907e815f002405d800900e61f8c3d4820b2446352a054c00901750276021800919b64a2c4a7409980e61f8c1dc826520fd010e02180091a61010e03f8ea505ce0c8403987e30f7a1e2c3d4806904ee02644448d7d0b0249dc206920900860ed412c82ab06721244a36409980e61f8c3d492231af900260348099017a00241e780730fc601a404c833f127a015c3de87a9195603fc08a83eb0692333a04cc009079e01cc3f1809d098a085c02b809900d214b42fd806b0209027602b89608133258400483cf00e61f8c262821704de00241e780730fc6131410b94c7079e01cc3f1876f200a01fa00ec157003900b627b802c80130f3c03987e30f520eec10587bd186a01a42c092770762294c2fd89e9013214b41a18008813301cc61a80690fc61ea493b83b10776082c3de858114a6308c02b8c0900e61f8c3b7807f12c24012034d45b003201cc3f187a900d247b49114069a8b601a400c8c35067e271c58c8b5c812f193406e4069a8b6006403987e306961ea41f1405f8242545a02ec96b01dd0016002868f0536004c002868f052a4c4c14d809706c209dc1bc86c102ae1a7402e82a123c2017c3e4838d25420dbc03480a880bf0de41c28e2300c6112c9a6949b24564e4422880a8800b0014348868d1b520e340098298800b055c1bc8099084e018c205800500be09dc36082a3245602749a6949b0d92114423580b9015e1884367409d8d221a3402b809d14a2498a04cc691070a0b92012c02527f614bc78385dd00fa038c2ea804712460262071c025244204942978f0703c251ac00980e2804b4b5c9448025092a039405d80ec81cb078429780e481db081c03e852f03c24b5c944849528a200946e989730db2360ca178ddc81c74a2496b81e10a8e233c360836f0df24e22042c56d0ae20214a0240d38a26001a068c4c126b631fc4548d430cca03b433e87e30fd21fac3b7878b0d5a1dac263900710c2504448686030c0a14dc0d180e312ce03440698d71246a1c142a591b9082e524a076c4fd131903a6615849f01d203dc00d80ed062a502a081c07f11e642a207bc0f7062a1aa207bc01b1b7603b66e98d911a86021c331847511e6468a074c6dd1ae1039e2fd852d0065004643084c7200e11941528010801300241b54071801201c2072c00905a9038600485ec81bf00242d140dd80121d4a06cc0091171035e00487aa8193002418740c78012)))) (q (q (ReplayFast.packedGroup 6 0x3400d83170dc1006e01185df003601e4011801d07ae0094916852b0a1200f4041811f2442078474083c8803b52cc013801d2605009e603801b012601a200ec02309260f7402f801c804b006c02c40238036009429980230a1a0034144402580360094011850d001a32ba012d4d30046517c02a850d001a006c92780a707864f3c0c191fd17162412011c01b00d2006c001c00300c9007600d80648007000c00e401f8696007a001c0110006058c274888f00ae007c1a3804c803f0044022401d8126004600880250045004600e807f005a01b401f80710082000c0088581081a011c0219429004e002c16f802b0042007c035848508661d743c2877129ae42ba015c051006e00ac6f9402d80fe053c036803f0082000c008840d00e201d40168021003e24248b5402d805a014401b84f30a4d011e1a2800a8083008c03f868d1e0e018c2fc80412852062c0c3882a8083177400893fb007e010402387b5004d01c602084750059018e2ea807280c301dc49e405d8a32001a028c02d0a7200da01ec05526050036260800c806708dc000402f824e0144847401d803a008e00583450085007600e8010802f0d3400b401d8bba000c2fa80230c5217fc00e8f5b007a54fa00ec02300660334734805d005e008c01980cd0bea39a402e838500e246340e7801c80bb01c41c6806301ce079a019c5f50c52175c15f85dd0bae008c03885f50c5226eca728297009e1ac48c1805c804750140118033005f00bc1c7403380460e142fa85d70bfe177400192ab039e055c01980850c8a02349178f29007b096403040238bae4aac1c4838d0bea175c01180cf019a4e6c90c8033010a079c019808d030e48bc01e93f504e9008e1c691ff0bea01ec0028023011a037c15b922e80f70afc9d540038006374a03cc003014101d600189988057000c015407380063762035c0030db101a6001874880cb000c4a8405d80061d4202cc00322c9015e0018b72809b000c5f4404780062c7a022c0031751010e0018d248083000c6ef403f8006353a01cc00319a500de0018d9c805b000c6e440278006322200fc0031b05005e0018a6e8023000c6ee400b800630ea004d4f50492354ca4740038012175400485dd00fe007c0048017004e01ec00180730fc600dc07e85330fd61dac3c58011005a183c085822127f600fc00587a10992122c09b8539037e0f8403a840b0fb6047c2478611075d00b603f801f0012005c00180730fc600dc07e878b0022053c9848057001703f4016833f069632d4026800b16b500de0048017004e14cc0018ded0125009e9f2801f25ce009a00fc017004e000c00480110cf60f4402b80470416019403485dd004200dc33c81230fc61c6c00f834d14d6299c0408a6c803f0014299811723d61f8412b865100f1005e032801f002e4db400b8039003e00249fd814c802f00e400f80430012004400b85dd27f628440408bce802f520c2ee8041174a005c5d3404180820d046674041a906005c1a08cd08073007c0218003004e0de400480110bba048c3f187eb0ed61fa43568047041600dc19f8cc11d4a13dc1a6803900b2011442b804080b3217402c40458fd21ab4022808b1945016609187eb0ed61fa4356804100ba30c402c8ca280bb0114668404199920164650403782461fa43568c23187230d402e804517e1007e0208009010e4fec023820b0006177409187e30e3601ac02180270022022461a801f280e05f401b401f8006009c021806b001201042ee808727f6011c10580110112376c001802706f2010c035800900821774091808702e24fec023820b0022022461a801f29060bcc3f180910fb2043408c81151b8a048c3f1876f004e0de427b84a5011621e407d408b916a111a00fc7e30e3632046ea8d451b7a22b400f408982461fa43a287e329060de40448c39011613dc01c941705e6024481489908123121403f408b9b7e370c8008c76811302246e08a1718f502260b881230fd21ab402284f702461fac3b587e90d5a1f8c61788af1a8e00e402c4045942e01142c5408780121774021801127864f5c0f18081942e046a020c043000600440498041290651c44e389c9002f005c51b406b800601ac04988c480d7000c09187e90d5a1d146b58043001200442ee898718d201ac9fd8081098e35e48008d74810334ac8008d2c80d700440218c69130e048c3f48745263a4004a0f4043804e01aca14804327b501ae9f28043800601040138009002201ac085804327f6011c105811d0baa01cc3f180fd1d4a00e4016c0730fd21ab461c8c35005a0176a5884c6808701cc3f187bd0f161a3404982e71ea250a4a0993fb0baa01fc134814f02ca011c111894b00860172035c00304f101a6001810a80cb17540044043a61250946cb4027804e01062ee8008804f000c0048011004e339c9cf85f90082059c64d404180ca01cc3f486ad008230d42ea808b016501069fd834502e21754674807f00ca01cc3f5876b0fd21ab43f187bd0ede19ec02e802d2ac221b45bd8058804f32bc001c027000614b400485f700d62f2a013c00301620022001c0090bba00440018027008230e45de88c91869010600485dd00ca0094008834d14da29ac5008a1727c5009e004800300fe177400880730fc61ef401385d5005a010461c8c35242a30ba020c07f00e6) (q (ReplayFast.packedGroup 5 0x43940a38141228e424c28d85190a2603d447b8f7b2942008489a90f9209205c489782550e1d009e002800b00263f9401b82f9035a009c001924f0a2604cc9579397228e176473c912f028a412484994331ef6091c01990f8804f002c00281ad00263f949098139212605148a3851b272e44bc01383fb2279009e0098fe5212605148a38035001603c401480131fca00dc17c805b0bb2177c013824726e20e4c000944b21f20a840f880d4804300140098fe503d2049c87281412125004e01690e50026451c0a1909301ea434400194ea8027002c00285130a3200bc009802d21ca43448ca90930326003401081cd015500b6005802d00730014a7b4037807200dc87240398016051c0a091472126144ca71403780163fc420c9093028a144c8a3402f801600b628d800b249e451c460802d29c6424a016c143028a43941b18fe48057001406d912e804b00145dc4023800a4e7a00fc00528b500760029334803300148d94007862e001600580070d12002c002803d062a0072002c00b004601f400c8001004a00dc2608005003e049c00b80070bc2101c1fd840121263ec4848802f08aa00e41c981d30d6648a41f385b52132186c066813c8047002c01280050056008a012c00b006e0014011800709d20094241802d00fa129c19f87770dbe052401e83151982071450a403d806e13041c54039898253ba00cc017000a019c00c402d8016005c0028023005a047201bc023069a002c0698005149100b618a808f00de0002015c315020900960028023003e4eea00ec01f000a008c19f80608033027c12540058016001418a838f01a63fc2002c023067e007c655800b000a0e3c0f08023067e330449e811501a617642ef8019194a33145fd8cca8033327465880a51561001600e80050031007601180f90016007c011833f195630fc00e80d31969008e0128bf7001602d400f8c09001630d4011807d01d5008e00585e10016007c0118bf9004a2fb401583b90bbe3032015c00b00fa308c011802517da304423a8007004f002c27484011af500960058025000a01f400d8487004a001459d800b00fa00942ef800500da2cc4005807d004a01b461a827f068217645e64005800a0252012c00b124201f46118023000e13a401289e9182604440e292590eee1b7c0a44025803e3022011c0d30015008605f8c22803f0174005401d801619ac16f800709d20454a6e86db0e4a052474a82fc8037178400540178bb2002a008c5df0017002c00b801b00220cfc01c401b803e01a2007c00f21f1003682490c302ee424a001c02100360034001401b801a008402580648007000c034400d8a1a) (ReplayFast.packedGroup 4 0x4952006c0090002012c203802b0b3a055c08080d8800b01748ca8009009600ac2ce8005007206b40ab80d6800b006c309802b006200340008047000a43aa006c001008e17fc0028ab3001900160df8019004a073401a859d000213a41a2801f0086010489c8005025900c60008047024e00f4018805520c100c6000804712c100be1a280368057004402d4009802e00740008047001e00240218041005e00d401b82df0cd6537439282ff046600aa004c325068a30bc01d833d00122f52005ceff00221ac2000c03100ba0074000800b00a253c2000c0010466002c5de8345005d00c6024803080bb30bc1a2802a80b752d40164005800a026a02cc005272d002e460800a80af001464d4055800a28a2029c00528ad01468f4800a809b146c005404b8ce2002a024c66d0015011e28c800a808b001466d4043800a33d2020c00519d100fe0028cd6807b00140f44037800a253a01ac00517d500ce002894680631a2c005402f800a313a016c0051a2900ae0028d18804f00146854021800a324a009c0052805003e289800a801b0034929800a801b46540058013124223c4010800f04ee177c013821721f2467c11580490062013c0298fe5209200343d1402780262632007c00b002600ac2ed8227001d008600289350027002c0098fe5004e))) (q (ReplayFast.packedGroup 3 0xc0098003000a04540174005800600bc001801d000a13e4052834500a6015c01380150089001610b936f0f5e1ec43ab872127a1000e00e8003002230aa001c01f0006006c00b8035187230bc97487a90f9e477498b4003800230241dc8bf7004602f402b4001800a000c02b92c9060e0002002c0070003000402680170002003c004804b003600140058059007220540d681570052031c4998b1d048e3bfa005c005232a00c4004804b00360004015859d163a101c0ab800d027203140dc8019012e3bfc00580ad032500660068139019600240008047080e055c02580c9093a091a005c0090096002c77f8313009e) (q (ReplayFast.packedGroup 1 0xd14001802d0002001419f80170042030c0f14001805a000402080050006005c00e803f014a04540194005800e0044002802c800f0d1400140058002) (ReplayFast.packedGroup 0 0x110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37534 : (runProg 6 (evenMask 217) (s37534,get4 s37534 0) p37534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h63 h64 h75 h76 h84 h88 h90 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s37534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4019 u76 76) u109 109),(R Z6891 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R (R Z4965 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5377 u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2826,(R Z5990 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4555,(R Z7097 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5070 u84 84),Z1082,Z1082⟩,⟨Z2083,(R Z5499 u117 117),Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6252 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4779 u76 76),(R Z7557 u104 104),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1369,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1369,Z1369⟩,⟨(R Z2264 u36 36),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3506,Z6464,Z3506,Z3506⟩⟩,⟨⟨(R u30 Z669 30),(R Z4884 u76 76),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1620 30),Z5275,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2512 57),(R (R Z5787 u63 63) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3725,(R Z6654 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4171 u84 84),Z6932,(R u65 Z23 65)⟩,⟨Z897,Z4986,Z897,Z897⟩,⟨(R Z1920 u117 117),(R Z5401 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2888,Z6028,Z2888,Z2888⟩⟩,⟨⟨Z295,(R Z4659 u117 117),(R Z7163 u104 104),Z295⟩,⟨(R u7 Z1135 7),(R Z5091 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z5537,Z2145,Z2145⟩,⟨Z3321,Z6328,Z3321,Z3321⟩⟩,⟨⟨Z484,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R Z7623 u104 104),Z484⟩,⟨Z1447,(R Z5193 u90 90),Z1447,Z1447⟩,⟨Z2313,Z5650,Z2313,Z2313⟩,⟨Z3570,(R Z6512 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R Z4908 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5819 u109 109) u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3760,Z6718,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4291 u90 90),(R Z6986 u88 88),(R u1 Z44 1)⟩,⟨Z958,(R (R Z5020 u63 63) u127 127),Z958,Z958⟩,⟨Z1968,Z5433,Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z6078,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4733 u76 76) u84 84),Z7328,(R u71 Z321 71)⟩,⟨Z1183,(R Z5117 u84 84),Z1183,Z1183⟩,⟨Z2189,(R (R Z5571 u63 63) u127 127),Z2189,Z2189⟩,⟨Z3373,(R Z6384 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z557,(R (R Z4830 u76 76) u109 109),(R (R Z7754 u28 28) u104 104),Z557⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5211,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2412,Z5741,Z2412,Z2412⟩,⟨Z3637,(R Z6554 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z765,Z4930,Z765,Z765⟩,⟨(R Z1736 u36 36),(R Z5329 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 Z2644 116),(R (R Z5846 u63 63) u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3806,(R Z6782 u88 88),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4431,(R Z7072 u28 28),Z141⟩,⟨Z1047,(R (R Z5046 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z5468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z6128 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4751 u76 76) u84 84),(R Z7446 u28 28),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R Z5146 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2232,Z5612,Z2232,Z2232⟩,⟨Z3443,Z6422,Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z4860 u76 76) u109 109),Z625,Z625⟩,⟨(R Z1578 u63 63),Z5233,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2461,Z5768,Z2461,Z2461⟩,⟨Z3677,Z6602,Z3677,Z3677⟩⟩,⟨⟨Z800,(R Z4947 u90 90),Z800,Z800⟩,⟨Z1765,(R Z5346 u90 90),Z1765,Z1765⟩,⟨(R u116 (R u100 Z2709 100) 116),Z5954,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3858,(R Z6835 u88 88),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4069,Z6895,(R u1 Z7 1)⟩,⟨Z859,Z4970,Z859,Z859⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2837,Z5998,Z2837,Z2837⟩⟩,⟨⟨Z269,(R (R Z4585 u63 63) u127 127),Z7103,Z269⟩,⟨(R u30 Z1093 30),(R (R Z5075 u84 84) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2093 57),(R (R Z5508 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 Z3117 116),Z6268,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z443,(R (R Z4784 u76 76) u90 90),(R Z7584 u88 88),Z443⟩,⟨(R u75 Z1375 75),(R (R Z5174 u84 84) u117 117),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2269,Z5636,Z2269,Z2269⟩,⟨Z3521,Z6480,Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R (R Z4888 u63 63) u76 76) u127 127),Z683,Z683⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5282,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u57 Z2521 57),Z5796,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3733,Z6672,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,Z6939,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z4990 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R Z5406 u90 90),Z1924,Z1924⟩,⟨(R (R (R Z2928 u88 88) u104 104) u128 128),Z6044,(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R (R Z2928 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4689 u63 63) u127 127),Z7299,(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5549,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3327,Z6350,Z3327,Z3327⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4806 u76 76),Z7674,(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R Z5198 u90 90),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z5711,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,(R Z6520 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z4915 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5312 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2599 116),(R (R Z5828 u109 109) u117 117),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3776,(R Z6726 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4331,(R (R Z6996 u28 28) u104 104),(R u65 Z64 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5028 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1973 u104 104),Z5438,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2957 121),Z6092,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4737 u76 76),(R Z7401 u28 28),(R u71 Z326 71)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨Z2210,Z5578,Z2210,Z2210⟩,⟨Z3382,Z6398,Z3382,Z3382⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z4834 u76 76) u117 117),(R Z7765 u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5216,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2426 u63 63),(R Z5748 u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3645,(R Z6568 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z775,Z4934,Z775,Z775⟩,⟨Z1746,(R Z5333 u90 90),Z1746,Z1746⟩,⟨(R u116 Z2648 116),(R (R Z5852 u63 63) u127 127),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3823,(R Z6788 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4453 u117 117),Z7078,(R Z163 u36 36)⟩,⟨Z1054,(R Z5051 u117 117),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R (R Z5472 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6136,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4761 u76 76) u84 84),(R Z7450 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5150 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z5616 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3449,(R Z6430 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z647 u109 109),(R Z4865 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1584,(R Z5239 u109 109),Z1584,Z1584⟩,⟨(R (R Z2477 u46 46) u64 64),Z5772,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3692,Z6614,Z3692,Z3692⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1790 u36 36),(R Z5350 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5966,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3862,(R Z6845 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u117 117),Z6900,(R u1 Z14 1)⟩,⟨Z873,Z4976,Z873,Z873⟩,⟨Z1888,(R Z5387 u90 90),Z1888,Z1888⟩,⟨(R Z2851 u63 63),Z6008,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z287,(R Z4627 u109 109),(R Z7130 u28 28),Z287⟩,⟨Z1121,(R (R Z5081 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u57 Z2102 57),Z5515,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),Z6292,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z453,(R (R Z4789 u76 76) u90 90),(R Z7591 u28 28),Z453⟩,⟨(R u75 Z1386 75),(R Z5181 u84 84),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2274,Z5640,Z2274,Z2274⟩,⟨Z3547,(R (R Z6496 u28 28) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z696,(R Z4895 u76 76),Z696,Z696⟩,⟨Z1659,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3739,(R Z6686 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4239 u117 117),Z6947,Z35⟩,⟨Z917,(R (R Z5011 u63 63) u127 127),Z917,Z917⟩,⟨Z1937,(R (R Z5412 u90 90) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z6052,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4707 u63 63) u127 127),Z7307,(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R Z5106 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z5553,Z2175,Z2175⟩,⟨Z3339,(R Z6360 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u75 Z532 75),(R Z4810 u76 76),(R (R Z7693 u28 28) u88 88),(R u75 Z532 75)⟩,⟨Z1490,(R Z5202 u90 90),Z1490,Z1490⟩,⟨(R u126 Z2391 126),(R (R Z5716 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,(R Z6532 u88 88),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R Z4919 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R (R Z5319 u90 90) u109 109),Z1712,Z1712⟩,⟨Z2629,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2629,Z2629⟩,⟨Z3783,(R Z6738 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4383,Z7055,(R u65 Z68 65)⟩,⟨Z973,(R (R (R Z5035 u63 63) u109 109) u127 127),Z973,Z973⟩,⟨Z1977,Z5454,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6112,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4743 u76 76) u109 109),(R Z7412 u88 88),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1201,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1201,Z1201⟩,⟨(R u75 Z2219 75),(R (R Z5585 u63 63) u127 127),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3388,(R Z6406 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z603,(R Z4849 u76 76),Z603,Z603⟩,⟨(R u30 Z1521 30),Z5222,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5753 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3661,Z6576,Z3661,Z3661⟩⟩,⟨⟨Z780,(R Z4938 u90 90),Z780,Z780⟩,⟨(R u100 Z1752 100),(R Z5337 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2665,(R (R Z5861 u63 63) u127 127),Z2665,Z2665⟩,⟨Z3828,Z6800,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,Z4513,Z7086,Z194⟩,⟨(R Z1073 u117 117),(R (R Z5057 u84 84) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2023 71),Z5488,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6154,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z7506,Z387⟩,⟨(R u30 Z1293 30),(R Z5155 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2248,(R Z5621 u117 117),Z2248,Z2248⟩,⟨Z3472,Z6438,Z3472,Z3472⟩⟩,⟨⟨Z652,(R Z4869 u76 76),Z652,Z652⟩,⟨(R Z1602 u127 127),Z5244,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2493,(R (R Z5778 u63 63) u127 127),Z2493,Z2493⟩,⟨Z3710,Z6628,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),(R Z5368 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2809 126),Z5974,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3868,(R Z6869 u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4139 u84 84),Z6925,(R u1 Z18 1)⟩,⟨Z882,Z4982,Z882,Z882⟩,⟨Z1897,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u127 127),Z6016,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z7136 u28 28),Z291⟩,⟨(R Z1127 u94 94),(R (R Z5085 u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z5519,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6308 u88 88),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z460,(R (R Z4793 u76 76) u90 90),(R Z7596 u28 28),Z460⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5187 u84 84) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u100 Z2282 100),(R (R Z5646 u63 63) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3563,(R Z6504 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5299 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),Z5814,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z6708,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4261 u90 90),Z6955,(R u1 Z39 1)⟩,⟨Z940,Z5016,Z940,Z940⟩,⟨Z1955,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1955,Z1955⟩,⟨(R u121 Z2949 121),(R Z6062 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7315 u104 104),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5111 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,(R (R Z5562 u109 109) u117 117),Z2185,Z2185⟩,⟨Z3355,Z6370,Z3355,Z3355⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z4817 u76 76),(R (R Z7743 u28 28) u104 104),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R Z1498 u94 94),(R Z5206 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2402,(R Z5730 u109 109),Z2402,Z2402⟩,⟨Z3620,(R Z6542 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4923,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1729,(R (R Z5323 u90 90) u117 117),Z1729,Z1729⟩,⟨(R Z2635 u52 52),Z5841,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3789,(R Z6768 u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z87,(R Z4407 u117 117),(R Z7063 u104 104),Z87⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5459,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6120,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4747 u76 76) u117 117),(R Z7418 u104 104),(R u7 Z337 7)⟩,⟨Z1207,(R Z5141 u84 84),Z1207,Z1207⟩,⟨(R u75 Z2225 75),Z5606,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3417,Z6414,Z3417,Z3417⟩⟩,⟨⟨Z618,(R (R Z4855 u76 76) u117 117),Z618,Z618⟩,⟨Z1559,Z5229,Z1559,Z1559⟩,⟨(R Z2452 u127 127),(R (R Z5760 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3671,Z6586,Z3671,Z3671⟩⟩,⟨⟨Z788,(R Z4943 u90 90),Z788,Z788⟩,⟨Z1756,(R Z5342 u90 90),Z1756,Z1756⟩,⟨(R u116 (R u100 Z2700 100) 116),(R (R Z5868 u63 63) u127 127),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3835,Z6814,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4537 u117 117),(R Z7090 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5064 u84 84),Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z5492,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3069 u127 127),Z6236,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4774 u76 76),(R (R Z7526 u28 28) u104 104),(R u65 Z421 65)⟩,⟨Z1341,(R Z5160 u84 84),Z1341,Z1341⟩,⟨Z2255,(R Z5626 u109 109),Z2255,Z2255⟩,⟨Z3498,(R Z6450 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u30 Z658 30),(R Z4874 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5783 u117 117),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3716,Z6642,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z843 65),Z4960,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1848 100),(R Z5373 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2816 126),Z5982,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3995 u76 76),Z6887,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4027 u76 76),Z6892,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4966,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1859 100),(R (R Z5378 u90 90) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2828,(R Z5992 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z247,(R Z4559 u109 109),Z7099,Z247⟩,⟨(R u30 Z1087 30),(R Z5071 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2086 57),(R (R Z5502 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3095 u28 28) u52 52) u58 58),(R Z6256 u28 28),(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R (R Z3095 u28 28) u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4781 u76 76),Z7563,(R u65 Z430 65)⟩,⟨(R u75 Z1370 75),(R (R Z5169 u84 84) u109 109),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2266 u36 36),Z5632,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3515,Z6468,Z3515,Z3515⟩⟩,⟨⟨Z679,(R (R Z4885 u76 76) u117 117),Z679,Z679⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5276 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2515 57),(R (R Z5788 u63 63) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3726,(R Z6656 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4185 u63 63) u84 84) u127 127),Z6933,(R u65 Z28 65)⟩,⟨Z909,(R Z4987 u117 117),Z909,Z909⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6030,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4671 u63 63) u127 127),Z7293,Z296⟩,⟨(R u7 Z1137 7),(R Z5093 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R Z5538 u117 117),Z2151,Z2151⟩,⟨Z3322,(R Z6332 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4800 u76 76),Z7629,(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z5194 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5651 u63 63) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3572,(R (R Z6514 u88 88) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z4911 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5308 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5820 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3762,(R Z6720 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4299 u90 90) u117 117),(R (R Z6987 u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z961,Z5022,Z961,Z961⟩,⟨Z1969,Z5434,Z1969,Z1969⟩,⟨(R u121 Z2954 121),Z6080,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4734 u76 76),(R (R Z7357 u28 28) u104 104),(R u71 Z322 71)⟩,⟨Z1184,(R Z5118 u84 84),Z1184,Z1184⟩,⟨Z2194,Z5572,Z2194,Z2194⟩,⟨Z3375,Z6386,Z3375,Z3375⟩⟩,⟨⟨Z559,(R Z4831 u76 76),(R Z7755 u28 28),Z559⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5212,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2422 u63 63),(R (R Z5742 u63 63) u127 127),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3641,(R Z6556 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z770,Z4931,Z770,Z770⟩,⟨(R u100 Z1740 100),(R Z5330 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2645 116),(R Z5847 u117 117),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3808,(R Z6783 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z155,(R Z4439 u109 109),Z7074,Z155⟩,⟨Z1049,(R Z5047 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z5469 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z6130 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7447 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u75 Z2233 75),(R Z5613 u117 117),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3445,Z6424,Z3445,Z3445⟩⟩,⟨⟨Z628,(R Z4861 u76 76),Z628,Z628⟩,⟨(R Z1579 u63 63),(R (R Z5234 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2463,Z5769,Z2463,Z2463⟩,⟨Z3689,Z6604,Z3689,Z3689⟩⟩,⟨⟨Z804,(R (R Z4948 u90 90) u117 117),Z804,Z804⟩,⟨Z1782,(R Z5347 u90 90),Z1782,Z1782⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5956,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3859,(R Z6842 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4091 u109 109),(R Z6896 u104 104),(R u1 Z9 1)⟩,⟨Z864,(R Z4971 u109 109),Z864,Z864⟩,⟨Z1871,(R Z5383 u90 90),Z1871,Z1871⟩,⟨Z2838,Z6002,Z2838,Z2838⟩⟩,⟨⟨Z270,(R (R Z4587 u63 63) u127 127),Z7106,Z270⟩,⟨Z1108,(R (R Z5077 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5511,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u128 128),Z6272,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z447,(R (R Z4785 u76 76) u90 90),(R Z7588 u28 28),Z447⟩,⟨(R u75 Z1379 75),(R Z5176 u84 84),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u100 Z2270 100),(R (R Z5637 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3524,Z6484,Z3524,Z3524⟩⟩,⟨⟨Z687,(R Z4891 u76 76),Z687,Z687⟩,⟨(R (R Z1655 u94 94) u128 128),Z5283,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2522 57),(R Z5798 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3735,(R Z6674 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,Z6940,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5006,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z6046,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4691 u63 63) u127 127),Z7300,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5102 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5550 u63 63) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3328,Z6352,Z3328,Z3328⟩⟩,⟨⟨(R Z491 u90 90),(R Z4807 u76 76),Z7675,(R Z491 u90 90)⟩,⟨Z1484,(R Z5199 u90 90),Z1484,Z1484⟩,⟨(R u126 Z2386 126),Z5712,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3603,(R Z6522 u88 88),Z3603,Z3603⟩⟩,⟨⟨(R u71 Z733 71),(R Z4916 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z5313 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),(R Z5829 u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3778,Z6734,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4339 u109 109),Z7023,(R u65 Z65 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5031 u109 109),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1974 u104 104),(R Z5439 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2958 121),Z6098,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4738 u76 76),Z7403,(R u71 Z330 71)⟩,⟨Z1195,(R Z5122 u84 84),Z1195,Z1195⟩,⟨(R Z2212 u11 11),(R (R Z5580 u63 63) u127 127),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3384,Z6400,Z3384,Z3384⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R Z4835 u76 76),(R Z7767 u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5217,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2427 u63 63),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3647,Z6570,Z3647,Z3647⟩⟩,⟨⟨Z776,Z4935,Z776,Z776⟩,⟨(R u100 Z1749 100),(R Z5334 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2649 116),(R (R Z5856 u63 63) u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3824,(R Z6796 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4455 u117 117),Z7082,(R Z164 u36 36)⟩,⟨Z1060,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R Z5480 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6142,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4762 u76 76) u84 84),(R Z7452 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R Z5151 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z5618,Z2243,Z2243⟩,⟨Z3469,(R Z6432 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z649 u109 109),(R Z4866 u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1590,Z5240,Z1590,Z1590⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5773 u63 63) u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3696,Z6618,Z3696,Z3696⟩⟩,⟨⟨(R Z809 u76 76),Z4952,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1791,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z5968,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3863,(R Z6847 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4119 u63 63) u127 127),Z6918,(R u1 Z15 1)⟩,⟨Z875,Z4977,Z875,Z875⟩,⟨Z1893,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1893,Z1893⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6010 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z288,(R (R Z4635 u109 109) u117 117),(R (R Z7132 u28 28) u104 104),Z288⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5082 u84 84) u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2112 121),Z5516,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z6298,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z454,(R (R Z4790 u76 76) u90 90),(R (R Z7592 u28 28) u104 104),Z454⟩,⟨Z1389,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1389,Z1389⟩,⟨(R u100 Z2276 100),Z5641,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3548,(R Z6498 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),Z5296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z5807 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3750,(R Z6688 u104 104),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4243,Z6951,(R u1 Z36 1)⟩,⟨Z926,(R Z5013 u109 109),Z926,Z926⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5413 u90 90) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6056,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4711 u117 117),(R Z7309 u88 88),(R u7 Z311 7)⟩,⟨(R u71 Z1167 71),(R (R Z5107 u84 84) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z5555 u117 117),Z2177,Z2177⟩,⟨Z3351,(R Z6362 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u75 Z535 75),(R (R (R Z4812 u63 63) u76 76) u127 127),(R (R Z7696 u28 28) u88 88),(R u75 Z535 75)⟩,⟨(R Z1495 u94 94),(R Z5203 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2393 126),(R (R Z5724 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3611,(R Z6534 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1717,(R Z5320 u90 90),Z1717,Z1717⟩,⟨Z2630,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2630,Z2630⟩,⟨Z3784,Z6764,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4391 u109 109),(R Z7058 u28 28),(R u65 Z69 65)⟩,⟨Z976,Z5036,Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z5456 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6114,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R Z4744 u76 76),(R Z7413 u28 28),Z334⟩,⟨Z1203,(R Z5138 u84 84),Z1203,Z1203⟩,⟨(R u75 Z2222 75),(R (R Z5586 u63 63) u127 127),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3390,(R Z6408 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z606,(R Z4850 u76 76),Z606,Z606⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨(R Z2449 u109 109),Z5754,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3663,Z6580,Z3663,Z3663⟩⟩,⟨⟨Z782,(R Z4939 u90 90),Z782,Z782⟩,⟨(R u100 Z1753 100),(R Z5338 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2693 116),(R (R Z5862 u63 63) u127 127),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3829,(R Z6801 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4515,Z7087,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5059 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2024 u104 104),Z5489,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3058 121),Z6158,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4768 u76 76) u90 90),(R (R Z7512 u28 28) u88 88),(R u1 Z392 1)⟩,⟨(R u30 Z1294 30),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2249,Z5622,Z2249,Z2249⟩,⟨Z3475,Z6440,Z3475,Z3475⟩⟩,⟨⟨Z653,(R Z4870 u76 76),Z653,Z653⟩,⟨(R Z1603 u127 127),Z5245,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5779 u117 117),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3712,Z6632,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z817 1),Z4957,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u67 67),(R Z5370 u90 90),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u126 Z2812 126),Z5976,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3875,Z6880,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4147 u84 84),Z6926,(R u65 Z20 65)⟩,⟨Z884,(R Z4983 u109 109),Z884,Z884⟩,⟨Z1898,(R Z5397 u90 90),Z1898,Z1898⟩,⟨(R Z2876 u127 127),Z6018,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z292,(R (R (R Z4647 u63 63) u109 109) u127 127),Z7146,Z292⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5086 u84 84) u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2125 121),(R (R Z5520 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,(R Z6310 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z461,(R (R Z4794 u76 76) u90 90),(R Z7607 u104 104),Z461⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2285 100),(R Z5647 u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3564,(R Z6506 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R Z704 u94 94),(R Z4904 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1675 1),Z5300,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2556 u117 117),(R (R Z5815 u63 63) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3757,Z6713,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4275 u90 90),(R Z6961 u28 28),(R u1 Z40 1)⟩,⟨Z941,(R Z5017 u117 117),Z941,Z941⟩,⟨Z1957,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z6068,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4725 u63 63) u127 127),Z7316,(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5112 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,(R Z5563 u109 109),Z2186,Z2186⟩,⟨Z3357,Z6374,Z3357,Z3357⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R Z4819 u76 76),(R Z7744 u28 28),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨Z1499,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1499,Z1499⟩,⟨Z2405,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2405,Z2405⟩,⟨Z3632,(R Z6544 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4924,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1730,(R Z5324 u90 90),Z1730,Z1730⟩,⟨(R u116 Z2640 116),(R (R Z5842 u63 63) u127 127),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3801,Z6771,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4408 u117 117),Z7064,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z5041 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5461,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6122,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4748 u76 76),Z7420,(R u7 Z338 7)⟩,⟨Z1208,(R Z5142 u84 84),Z1208,Z1208⟩,⟨Z2226,(R (R Z5607 u63 63) u127 127),Z2226,Z2226⟩,⟨Z3433,Z6416,Z3433,Z3433⟩⟩,⟨⟨Z620,(R Z4857 u76 76),Z620,Z620⟩,⟨Z1574,Z5230,Z1574,Z1574⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5763 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3672,Z6588,Z3672,Z3672⟩⟩,⟨⟨Z794,(R (R Z4944 u90 90) u109 109),Z794,Z794⟩,⟨Z1757,(R Z5343 u90 90),Z1757,Z1757⟩,⟨(R u116 Z2703 116),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3837,(R Z6819 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4539 u117 117),Z7091,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1078 30),(R (R Z5065 u84 84) u109 109),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2053 u36 36),(R (R Z5493 u63 63) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3071,Z6240,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4775 u76 76),(R Z7527 u28 28),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5161 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2258,(R (R Z5628 u109 109) u117 117),Z2258,Z2258⟩,⟨Z3500,(R Z6452 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z663,(R (R (R Z4875 u63 63) u76 76) u127 127),Z663,Z663⟩,⟨(R u30 Z1608 30),(R (R Z5267 u63 63) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5784 u117 117),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3718,Z6644,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z845 65),Z4961,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5374 u90 90) u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z2818 126),Z5984,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3997 u76 76),Z6888,(R Z3997 u76 76),(R Z3997 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4039 u76 76),Z6893,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4968,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5379 u90 90),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2829,Z5994,Z2829,Z2829⟩⟩,⟨⟨Z267,Z4567,Z7100,Z267⟩,⟨Z1088,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6260,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4782 u76 76),(R Z7568 u28 28),(R u65 Z431 65)⟩,⟨Z1372,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1372,Z1372⟩,⟨(R Z2267 u36 36),Z5633,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3517,Z6472,Z3517,Z3517⟩⟩,⟨⟨Z680,(R Z4886 u76 76),Z680,Z680⟩,⟨Z1638,Z5278,Z1638,Z1638⟩,⟨(R u57 Z2516 57),(R Z5794 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3727,Z6664,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z6936 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4988,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5403 u90 90),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6032,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z297,(R Z4679 u117 117),Z7294,Z297⟩,⟨(R u7 Z1139 7),(R Z5095 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5541 u63 63) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3323,Z6340,Z3323,Z3323⟩⟩,⟨⟨(R Z488 u76 76),(R Z4802 u76 76),(R (R Z7633 u28 28) u88 88),(R Z488 u76 76)⟩,⟨(R u30 Z1455 30),(R Z5195 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5652 u63 63) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3574,(R (R Z6516 u88 88) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),(R Z4912 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3763,Z6723,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z6993 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5024,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1971 u104 104),Z5436,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6082 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4735 u76 76) u90 90),Z7398,(R u71 Z324 71)⟩,⟨Z1189,(R (R Z5119 u84 84) u109 109),Z1189,Z1189⟩,⟨Z2200,(R (R Z5576 u63 63) u127 127),Z2200,Z2200⟩,⟨Z3378,Z6390,Z3378,Z3378⟩⟩,⟨⟨Z561,(R Z4832 u76 76),(R Z7758 u28 28),Z561⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5213,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2423,(R Z5743 u117 117),Z2423,Z2423⟩,⟨Z3642,(R Z6558 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z771,Z4932,Z771,Z771⟩,⟨(R u100 Z1741 100),(R Z5331 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 Z2646 116),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3818,Z6785,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z158,Z4443,Z7075,Z158⟩,⟨Z1050,Z5048,Z1050,Z1050⟩,⟨(R u7 Z1997 7),Z5470,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z6132 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4755 u76 76) u84 84),(R (R Z7448 u28 28) u104 104),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),(R Z5148 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u75 Z2234 75),Z5614,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3446,Z6426,Z3446,Z3446⟩⟩,⟨⟨Z631,(R Z4862 u76 76),Z631,Z631⟩,⟨Z1580,Z5237,Z1580,Z1580⟩,⟨Z2472,(R Z5770 u117 117),Z2472,Z2472⟩,⟨Z3690,(R Z6610 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R Z805 u76 76),(R Z4949 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1787 u36 36),(R (R Z5348 u90 90) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2735,Z5958,Z2735,Z2735⟩,⟨Z3860,(R (R Z6843 u28 28) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4099,Z6897,(R u1 Z12 1)⟩,⟨Z866,Z4974,Z866,Z866⟩,⟨Z1879,(R Z5384 u90 90),Z1879,Z1879⟩,⟨(R Z2849 u63 63),Z6004,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z271,(R Z4591 u109 109),(R Z7124 u88 88),Z271⟩,⟨Z1109,(R (R Z5078 u84 84) u90 90),Z1109,Z1109⟩,⟨(R u57 Z2097 57),(R Z5513 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6276 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4786 u76 76) u90 90),(R Z7589 u28 28),Z450⟩,⟨(R u75 Z1381 75),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2271,Z5638,Z2271,Z2271⟩,⟨Z3545,Z6492,Z3545,Z3545⟩⟩,⟨⟨Z689,(R (R (R Z4893 u63 63) u76 76) u127 127),Z689,Z689⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5284 u63 63) u127 127),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u57 Z2524 57),Z5800,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3737,(R Z6678 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4223 u109 109),(R Z6941 u104 104),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z5007,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,(R Z5409 u90 90),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6048,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4693 u117 117),(R Z7302 u104 104),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5104 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R Z5551 u109 109),Z2166,Z2166⟩,⟨Z3335,Z6356,Z3335,Z3335⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4808 u76 76),(R (R Z7691 u28 28) u88 88),(R (R Z492 u76 76) u90 90)⟩,⟨Z1485,(R (R Z5200 u90 90) u109 109),Z1485,Z1485⟩,⟨(R u126 Z2388 126),(R Z5713 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3606,(R Z6524 u88 88),Z3606,Z3606⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z4917 u84 84) u117 117),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u65 Z1704 65),(R Z5314 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2611,Z2611⟩,⟨Z3780,Z6735,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4365 u63 63) u127 127),Z7024,(R u65 Z66 65)⟩,⟨(R Z969 u67 67),(R (R Z5032 u109 109) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1975,Z5440,Z1975,Z1975⟩,⟨(R u121 Z2959 121),Z6100,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4741 u76 76),(R Z7406 u104 104),(R u71 Z331 71)⟩,⟨Z1197,(R (R Z5123 u84 84) u117 117),Z1197,Z1197⟩,⟨(R Z2213 u11 11),(R Z5581 u117 117),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3385,Z6402,Z3385,Z3385⟩⟩,⟨⟨(R Z572 u28 28),(R Z4836 u76 76),(R Z7808 u104 104),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5219,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2432,(R (R Z5751 u63 63) u127 127),Z2432,Z2432⟩,⟨Z3649,Z6572,Z3649,Z3649⟩⟩,⟨⟨Z777,(R (R Z4936 u63 63) u127 127),Z777,Z777⟩,⟨(R u100 Z1750 100),(R Z5335 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2657,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2657,Z2657⟩,⟨Z3825,Z6798,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4465 u63 63) u127 127),(R Z7084 u88 88),(R Z166 u36 36)⟩,⟨Z1070,(R (R Z5055 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z5481 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z6148,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7491 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5152 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z5619,Z2245,Z2245⟩,⟨Z3470,Z6434,Z3470,Z3470⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1591,Z5241,Z1591,Z1591⟩,⟨Z2484,Z5776,Z2484,Z2484⟩,⟨Z3707,Z6620,Z3707,Z3707⟩⟩,⟨⟨(R Z810 u76 76),Z4953,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1793 100),(R Z5364 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5970,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3864,Z6857,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4123 u84 84),(R Z6922 u28 28),(R u1 Z16 1)⟩,⟨Z877,(R (R Z4978 u63 63) u127 127),Z877,Z877⟩,⟨Z1894,(R (R Z5392 u90 90) u109 109),Z1894,Z1894⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6012 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R Z4639 u109 109),(R Z7133 u28 28),Z289⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5083 u84 84) u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2117 121),(R Z5517 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),Z6300,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z456,(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z7593 u28 28),Z456⟩,⟨Z1427,(R (R Z5183 u84 84) u117 117),Z1427,Z1427⟩,⟨(R u100 Z2279 100),(R (R Z5642 u63 63) u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3550,(R Z6500 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),(R (R Z5297 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3754,Z6690,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4249 u63 63) u127 127),Z6953,(R u1 Z37 1)⟩,⟨Z935,Z5014,Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z6058 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4717 u63 63) u117 117) u127 127),Z7312,(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5108 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,(R (R Z5558 u63 63) u127 127),Z2180,Z2180⟩,⟨Z3352,Z6366,Z3352,Z3352⟩⟩,⟨⟨(R u75 Z538 75),(R Z4813 u76 76),(R (R Z7736 u28 28) u104 104),(R u75 Z538 75)⟩,⟨(R Z1496 u94 94),(R (R Z5204 u90 90) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2394 126),(R Z5727 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,(R Z6536 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R Z4921 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,(R Z5321 u90 90),Z1718,Z1718⟩,⟨Z2632,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2632,Z2632⟩,⟨Z3786,Z6765,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4399,Z7060,(R u65 Z70 65)⟩,⟨Z982,Z5037,Z982,Z982⟩,⟨(R u7 Z1984 7),Z5457,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6116,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4745 u76 76),Z7415,(R u7 Z335 7)⟩,⟨Z1205,(R Z5139 u84 84),Z1205,Z1205⟩,⟨Z2223,Z5601,Z2223,Z2223⟩,⟨Z3413,(R Z6410 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z609,(R Z4852 u76 76),Z609,Z609⟩,⟨Z1554,(R Z5227 u109 109),Z1554,Z1554⟩,⟨(R (R Z2450 u109 109) u127 127),Z5756,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3665,(R Z6582 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z783,(R Z4941 u90 90),Z783,Z783⟩,⟨(R u100 Z1754 100),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z5863 u117 117),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3830,Z6802,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4523 u109 109),Z7088,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5060 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2044,(R Z5490 u117 117),Z2044,Z2044⟩,⟨(R u121 Z3059 121),Z6166,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4769 u76 76),(R Z7518 u88 88),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u30 Z1305 30),(R (R Z5157 u84 84) u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2252,(R (R Z5624 u63 63) u127 127),Z2252,Z2252⟩,⟨Z3489,Z6446,Z3489,Z3489⟩⟩,⟨⟨Z654,(R Z4871 u76 76),Z654,Z654⟩,⟨(R Z1604 u127 127),(R (R Z5246 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2503 u128 128),Z5780,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3713,(R Z6634 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z823 1),(R Z4958 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1846 100),(R Z5371 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2813 126),Z5978,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3881,Z6885,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4163 u84 84),(R Z6927 u104 104),(R u65 Z21 65)⟩,⟨Z885,Z4984,Z885,Z885⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5398 u90 90),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6020,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z293,(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7147 u104 104),Z293⟩,⟨Z1129,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1129,Z1129⟩,⟨(R Z2131 u109 109),Z5533,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3318,Z6316,Z3318,Z3318⟩⟩,⟨⟨Z462,(R (R Z4796 u76 76) u90 90),Z7608,Z462⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5191 u63 63) u84 84) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2291 u76 76),(R Z5648 u117 117),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3568,(R Z6508 u88 88),Z3568,Z3568⟩⟩,⟨⟨Z705,(R (R Z4905 u84 84) u90 90),Z705,Z705⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R (R Z5816 u63 63) u127 127),Z2560,Z2560⟩,⟨Z3758,Z6716,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4280 u90 90),Z6967,(R u1 Z41 1)⟩,⟨Z942,Z5018,Z942,Z942⟩,⟨Z1959,Z5418,Z1959,Z1959⟩,⟨(R u121 Z2951 121),Z6074,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4727 u63 63) u127 127),(R Z7322 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,(R Z5564 u109 109),Z2187,Z2187⟩,⟨Z3359,Z6380,Z3359,Z3359⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R (R Z4825 u63 63) u76 76) u127 127),(R (R Z7749 u28 28) u104 104),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5208,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2406,Z5732,Z2406,Z2406⟩,⟨Z3633,(R Z6548 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u36 36),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2642 116),(R Z5843 u117 117),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3803,Z6779,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4409,Z7068,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5042,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6124,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4749 u76 76),(R (R Z7434 u28 28) u88 88),(R u7 Z339 7)⟩,⟨Z1235,(R Z5143 u84 84),Z1235,Z1235⟩,⟨(R u75 Z2228 75),Z5610,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3437,Z6418,Z3437,Z3437⟩⟩,⟨⟨Z621,(R (R (R Z4858 u63 63) u76 76) u127 127),Z621,Z621⟩,⟨(R Z1575 u63 63),(R Z5231 u117 117),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2454,(R Z5766 u109 109),Z2454,Z2454⟩,⟨Z3674,Z6592,Z3674,Z3674⟩⟩,⟨⟨Z798,(R Z4945 u90 90),Z798,Z798⟩,⟨Z1758,(R (R Z5344 u90 90) u109 109),Z1758,Z1758⟩,⟨(R u116 (R u100 Z2704 100) 116),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3840,Z6823,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4545,Z7092,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5068 u84 84),Z1079,Z1079⟩,⟨Z2054,Z5496,Z2054,Z2054⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6244,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4777 u76 76),(R Z7528 u28 28),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R (R Z5164 u63 63) u84 84) u127 127),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2261,(R Z5629 u109 109),Z2261,Z2261⟩,⟨Z3501,(R Z6456 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u30 Z664 30),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1609 30),Z5271,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2507,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2507,Z2507⟩,⟨Z3719,Z6650,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R Z4962 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),(R Z5375 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2821 u117 117),(R Z5986 u88 88),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4007 u76 76),Z6889,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4047 u63 63) u76 76) u127 127),Z6894,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4969,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5380 u90 90),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2832,Z5996,Z2832,Z2832⟩⟩,⟨⟨Z268,(R Z4575 u117 117),(R Z7102 u104 104),Z268⟩,⟨(R u30 Z1090 30),(R (R Z5074 u84 84) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2091 57),(R (R Z5507 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3106 116),Z6264,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z440,(R (R (R Z4783 u63 63) u76 76) u127 127),(R (R Z7578 u28 28) u88 88),Z440⟩,⟨(R u75 Z1373 75),(R Z5172 u84 84),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2268 u36 36),(R Z5634 u117 117),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3519,(R Z6476 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z682,(R Z4887 u76 76),Z682,Z682⟩,⟨(R (R Z1653 u88 88) u94 94),Z5279,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u57 Z2518 57),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3729,Z6670,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4201,Z6938,(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4989,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5405 u90 90),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6040,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z298,Z4683,(R Z7297 u28 28),Z298⟩,⟨(R u7 Z1141 7),(R Z5097 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5542,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,Z6348,Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4805 u76 76) u109 109),(R Z7637 u88 88),(R (R Z489 u76 76) u90 90)⟩,⟨Z1458,(R Z5197 u90 90),Z1458,Z1458⟩,⟨(R (R Z2319 u46 46) u61 61),Z5710,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3577,(R Z6518 u88 88),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z720 7),(R Z4914 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R (R Z5311 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3775,Z6725,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z6995 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5025 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1972 u104 104),Z5437,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2956 121),(R Z6084 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4736 u76 76),(R Z7400 u88 88),(R u71 Z325 71)⟩,⟨Z1191,(R Z5120 u84 84),Z1191,Z1191⟩,⟨Z2206,(R Z5577 u117 117),Z2206,Z2206⟩,⟨Z3380,Z6392,Z3380,Z3380⟩⟩,⟨⟨Z564,(R Z4833 u76 76),(R (R Z7759 u28 28) u104 104),Z564⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5215,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2425 u63 63),(R (R Z5746 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3644,(R Z6560 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z774,(R Z4933 u117 117),Z774,Z774⟩,⟨Z1743,(R (R Z5332 u90 90) u109 109),Z1743,Z1743⟩,⟨(R u116 Z2647 116),(R (R Z5851 u63 63) u127 127),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3821,Z6787,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z162,Z4447,(R Z7077 u104 104),Z162⟩,⟨Z1051,(R (R Z5050 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z5471,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6134,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4758 u76 76) u84 84),(R Z7449 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R Z5149 u84 84) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,Z5615,Z2236,Z2236⟩,⟨Z3447,Z6428,Z3447,Z3447⟩⟩,⟨⟨Z646,(R Z4863 u76 76),Z646,Z646⟩,⟨Z1582,Z5238,Z1582,Z1582⟩,⟨(R (R Z2475 u46 46) u64 64),Z5771,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3691,(R Z6612 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z806 u76 76),(R Z4950 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1788 u36 36),(R Z5349 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2738,Z5960,Z2738,Z2738⟩,⟨Z3861,(R Z6844 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4105 u117 117),Z6898,(R u1 Z13 1)⟩,⟨Z868,(R Z4975 u117 117),Z868,Z868⟩,⟨Z1885,(R Z5385 u90 90),Z1885,Z1885⟩,⟨(R Z2850 u63 63),Z6006,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z285,(R Z4607 u117 117),(R Z7129 u28 28),Z285⟩,⟨Z1112,(R (R Z5079 u84 84) u90 90),Z1112,Z1112⟩,⟨(R u57 Z2099 57),Z5514,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3197 126),Z6284,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z452,(R (R Z4788 u76 76) u90 90),(R Z7590 u28 28),Z452⟩,⟨(R u75 Z1384 75),(R Z5178 u84 84),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u100 Z2273 100),(R Z5639 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3546,(R (R Z6494 u28 28) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z693,(R (R Z4894 u76 76) u117 117),Z693,Z693⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R Z5290 u109 109),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u57 Z2525 57),(R (R Z5801 u63 63) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3738,(R Z6680 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4231,Z6942,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5008 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6050,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4705 u63 63) u127 127),Z7303,(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5105 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5552,Z2171,Z2171⟩,⟨Z3337,(R Z6358 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4809 u76 76) u117 117),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u75 Z531 75)⟩,⟨Z1487,(R Z5201 u90 90),Z1487,Z1487⟩,⟨(R u126 Z2390 126),Z5715,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3608,(R Z6530 u88 88),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z739 71),(R Z4918 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R Z5316 u90 90),Z1706,Z1706⟩,⟨Z2613,(R (R Z5832 u109 109) u117 117),Z2613,Z2613⟩,⟨Z3782,(R Z6737 u88 88),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4367 u63 63) u127 127),Z7054,(R u65 Z67 65)⟩,⟨Z971,(R Z5033 u109 109),Z971,Z971⟩,⟨(R Z1976 u104 104),(R (R Z5442 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2960 121),Z6108,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4742 u76 76),Z7407,(R u71 Z332 71)⟩,⟨Z1200,(R Z5124 u84 84),Z1200,Z1200⟩,⟨Z2217,(R (R (R Z5583 u63 63) u117 117) u127 127),Z2217,Z2217⟩,⟨Z3386,Z6404,Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R (R Z4837 u63 63) u76 76) u127 127),Z599,Z599⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5221 u63 63) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2434,(R (R Z5752 u63 63) u127 127),Z2434,Z2434⟩,⟨Z3651,Z6574,Z3651,Z3651⟩⟩,⟨⟨Z779,(R Z4937 u90 90),Z779,Z779⟩,⟨(R u100 Z1751 100),(R (R Z5336 u90 90) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2658,Z5860,Z2658,Z2658⟩,⟨Z3827,Z6799,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4467 u63 63) u127 127),(R Z7085 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R (R Z5056 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3047 121),(R Z6150 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R (R Z4765 u76 76) u84 84),Z7497,(R (R Z386 u88 88) u104 104)⟩,⟨(R u121 Z1280 121),(R (R Z5153 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,Z5620,Z2246,Z2246⟩,⟨Z3471,Z6436,Z3471,Z3471⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4868 u76 76) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1601 u127 127),(R Z5243 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2487,Z5777,Z2487,Z2487⟩,⟨Z3708,Z6626,Z3708,Z3708⟩⟩,⟨⟨Z811,Z4955,Z811,Z811⟩,⟨(R u100 Z1796 100),(R Z5366 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5972,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,(R Z6858 u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4137 u84 84),Z6924,(R u1 Z17 1)⟩,⟨Z879,Z4981,Z879,Z879⟩,⟨Z1895,(R (R Z5395 u90 90) u109 109),Z1895,Z1895⟩,⟨(R Z2874 u117 117),Z6014,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z290,(R Z4640 u109 109),(R Z7134 u28 28),Z290⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z5518,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z6304,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z459,(R (R Z4792 u76 76) u90 90),(R Z7594 u28 28),Z459⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2280,(R Z5643 u117 117),Z2280,Z2280⟩,⟨Z3551,(R Z6502 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1672 1),Z5298,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3755,Z6698,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4251 u63 63) u127 127),(R Z6954 u104 104),(R u1 Z38 1)⟩,⟨Z938,Z5015,Z938,Z938⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5415 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6060 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7314,(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5110 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,(R Z5559 u109 109),Z2183,Z2183⟩,⟨Z3353,Z6368,Z3353,Z3353⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R Z4816 u76 76),(R Z7742 u28 28),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R Z1497 u94 94),(R Z5205 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,(R (R Z5728 u109 109) u117 117),Z2401,Z2401⟩,⟨Z3619,(R Z6538 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R Z5322 u90 90),Z1720,Z1720⟩,⟨(R Z2634 u52 52),Z5840,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3787,Z6766,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4401,Z7061,(R u65 Z71 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5038 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z5458,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6118,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4746 u76 76),Z7417,(R u7 Z336 7)⟩,⟨Z1206,(R (R Z5140 u84 84) u109 109),Z1206,Z1206⟩,⟨(R u75 Z2224 75),Z5603,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3415,(R Z6412 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z615,(R Z4853 u76 76),Z615,Z615⟩,⟨Z1556,Z5228,Z1556,Z1556⟩,⟨(R (R Z2451 u109 109) u127 127),Z5759,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3670,(R Z6584 u104 104),Z3670,Z3670⟩⟩,⟨⟨Z787,(R Z4942 u90 90),Z787,Z787⟩,⟨Z1755,(R Z5341 u90 90),Z1755,Z1755⟩,⟨(R u116 (R u100 Z2698 100) 116),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3833,(R Z6808 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4531,Z7089,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5063 u84 84),Z1076,Z1076⟩,⟨Z2050,Z5491,Z2050,Z2050⟩,⟨(R u121 Z3060 121),Z6168,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4771 u76 76),(R Z7523 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5159 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2254,(R Z5625 u109 109),Z2254,Z2254⟩,⟨Z3495,Z6448,Z3495,Z3495⟩⟩,⟨⟨Z657,(R (R Z4872 u76 76) u117 117),Z657,Z657⟩,⟨(R Z1605 u127 127),(R Z5260 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z5782 u63 63) u127 127),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3715,(R Z6636 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z840 65),Z4959,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u126 Z2815 126),Z5980,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3975 u76 76),Z6886,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4167 u84 84),Z6928,(R u65 Z22 65)⟩,⟨Z887,Z4985,Z887,Z887⟩,⟨(R Z1919 u109 109),(R Z5400 u90 90),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2878,Z6026,Z2878,Z2878⟩⟩,⟨⟨Z294,Z4651,(R Z7158 u104 104),Z294⟩,⟨(R u7 Z1132 7),(R Z5089 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5534 u109 109),Z2136,Z2136⟩,⟨Z3319,Z6324,Z3319,Z3319⟩⟩,⟨⟨Z473,(R (R Z4797 u76 76) u90 90),Z7614,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3569,(R Z6510 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R Z4907 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R (R Z5302 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5818 u109 109),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3759,Z6717,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4283 u90 90) u109 109),Z6976,(R u1 Z42 1)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨Z1960,(R (R Z5430 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z6076,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4731 u63 63) u127 127),Z7324,(R u71 Z320 71)⟩,⟨(R Z1177 u88 88),(R Z5116 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2188,(R (R (R Z5565 u63 63) u109 109) u127 127),Z2188,Z2188⟩,⟨Z3372,(R Z6382 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4829 u76 76),(R Z7753 u28 28),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5209,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,(R (R Z5737 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3635,(R (R Z6550 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z758,Z4927,Z758,Z758⟩,⟨(R Z1735 u36 36),(R Z5327 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2643 116),Z5844,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3805,Z6780,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4419 u63 63) u127 127),Z7069,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z5043 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z5467,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6126 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z7445 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u75 Z2230 75),Z5611,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3439,Z6420,Z3439,Z3439⟩⟩,⟨⟨Z623,(R Z4859 u76 76),Z623,Z623⟩,⟨(R Z1577 u63 63),Z5232,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2459,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2459,Z2459⟩,⟨Z3675,Z6600,Z3675,Z3675⟩⟩,⟨⟨Z799,(R Z4946 u90 90),Z799,Z799⟩,⟨Z1763,(R Z5345 u90 90),Z1763,Z1763⟩,⟨(R u116 (R u100 Z2706 100) 116),(R (R Z5872 u63 63) u127 127),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3854,(R (R Z6829 u28 28) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4552 u63 63) u127 127),(R Z7096 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1081 30),(R (R Z5069 u84 84) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2055 u36 36),(R (R Z5498 u63 63) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6248,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4778 u76 76),Z7542,(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5165 u84 84) u109 109),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R Z2263 u36 36),(R Z5630 u109 109),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3505,Z6460,Z3505,Z3505⟩⟩,⟨⟨(R u30 Z666 30),(R Z4883 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1614,Z5274,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z5786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3722,Z6652,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),Z4963,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5376 u90 90),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2825,(R Z5988 u88 88),Z2825,Z2825⟩,⟨(R Z4011 u76 76),(R Z6890 u88 88),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37534 ok37534)
