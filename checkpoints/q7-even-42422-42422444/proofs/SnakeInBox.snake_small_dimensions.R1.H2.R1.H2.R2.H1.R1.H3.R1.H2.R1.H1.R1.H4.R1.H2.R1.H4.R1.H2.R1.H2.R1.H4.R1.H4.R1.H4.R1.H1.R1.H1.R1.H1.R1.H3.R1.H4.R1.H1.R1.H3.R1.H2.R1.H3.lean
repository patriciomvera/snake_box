import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s33730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 7822284264148849655836) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 1117010363385823290) (lf 14564253893) (lf 14564253893)) (node (lf 13208400238163494748198) (lf 7969786148149640167432) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731907717) (lf 9328607272) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 1008918473160097832) (lf 97318390292621) (lf 97318390292621)) (node (lf 7584096273) (lf 9150666042126304673878) (lf 7584096273) (lf 7584096273)) (node (lf 974899) (lf 7305658333195195957270) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 100064618299446) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 981884780365135924) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1103475377260806166) (lf 122609976533143) (lf 122609976533143)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 1026938371845161046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 125351439925300) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001999) (lf 1103512762401538096) (lf 53332690001999) (lf 53332690001999)) (lf 3391797))) (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 8486511165991677591580) (lf 125355869642914) (lf 125355869642914)) (node (lf 113813212455107) (lf 7896125303430559924288) (lf 113813212455107) (lf 113813212455107)) (node (lf 16711999717) (lf 7305577262904345001996) (lf 16711999717) (lf 16711999717))) (node (node (lf 112710479126669) (lf 819749699241558060) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 123152416636968) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1103466580228128776) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 747687700647411744) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 1116992772206690358) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 131948912001076) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956297300) (lf 1103492969715548186) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3162383)) (node (node (lf 1946378261) (lf 131950455947370) (lf 1946378261) (lf 1946378261)) (node (lf 5570617411) (lf 1080963973643714614) (lf 5570617411) (lf 5570617411)) (node (lf 14967038159) (lf 1103503967650562116) (lf 14967038159) (lf 14967038159)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 112155286732840) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793849485) (lf 8412724209487914467392) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 855760899175350284) (lf 16175177933) (lf 16175177933))) (node (node (lf 647215) (lf 105562176487476) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 1116987273641361452) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 1103466580496564236) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023607) (lf 7969786163542802956324) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856606773254) (lf 123154631229498) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 1026932871938015284) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 1103478676735262756) (lf 16711950553) (lf 16711950553)) (lf 3195163)) (node (node (lf 2214846487) (lf 85765799706652) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150469) (lf 1026920777712959542) (lf 55530505150469) (lf 55530505150469)) (node (lf 6913040483) (lf 666607513789169672) (lf 6913040483) (lf 6913040483)) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 918820095219302428) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 123151745237032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 8855401042256591503444) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143398363182) (lf 7010456383720266088468) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7600842271574581133446) (lf 123154631229492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607917) (lf 8412580083304722071596) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 1103472078591655956) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577847519) (lf 999900283486847014) (lf 16577847519) (lf 16577847519))) (node (node (lf 12416376969) (lf 981896878281670732) (lf 12416376969) (lf 12416376969)) (node (lf 532509) (lf 1035945568885194804) (lf 532509) (lf 532509)) (node (lf 999920078253801626) (lf 1103500667102363686) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247)) (node (node (lf 10625612834976808796176) (lf 8264961085922410414108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172895966150788) (lf 1026932871938015290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789637) (lf 828752500516749320) (lf 15369789637) (lf 15369789637)) (lf 3440987)))) (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 8486367050803601473564) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 1080983764853276730) (lf 14564253833) (lf 14564253833)) (node (lf 15504007335) (lf 8191246156226359771144) (lf 15504007335) (lf 15504007335))) (node (node (lf 221195) (lf 117656804573224) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 981901273039798312) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890732048) (lf 8486529214475047567450) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1666396739890462770) (lf 8191210135125922136086) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 954863185621057590) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 100062672109620) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1103489670912180246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761)) (node (node (lf 120407194837147) (lf 1117010364661170262) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 1080990361923141684) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 134703731900490) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408183))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 819749693805658152) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300426) (lf 8043735284817523802176) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040039) (lf 8781316788803793485836) (lf 2040039) (lf 2040039))) (node (node (lf 112711552835717) (lf 918828887084204043) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 819749693805723692) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1103475376321282056) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 891803990382395424) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 105562444922938) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 963875879145439284) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 134701583253536) (lf 14564384981) (lf 14564384981)) (lf 3293455)) (node (node (lf 1946329101) (lf 85765396955164) (lf 1946329101) (lf 1946329101)) (node (lf 14161584323) (lf 8412634131997808754742) (lf 14161584323) (lf 14161584323)) (node (lf 6510338137) (lf 1103512763877933126) (lf 6510338137) (lf 6510338137)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 9060122635) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 123151745187880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464516) (lf 7896161338824648720460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 828753600296828940) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 112155286732811) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 954857684640153644) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406084) (lf 1103475376589717516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 8781623046772594769956) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 126452897726522) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341787) (lf 1117004865827602484) (lf 4228341787) (lf 4228341787)) (node (lf 1558297154224275530) (lf 1103490771363348516) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178785)) (node (node (lf 4228112411) (lf 963856087936040988) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 963875879145439290) (lf 14295802051) (lf 14295802051)) (node (lf 6913024035) (lf 5682272789415183171592) (lf 6913024035) (lf 6913024035)) (lf 3342673))) (node (node (node (lf 319495) (lf 1026906486276390940) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 131948912001064) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 8855446078252865290324) (lf 7449862223) (lf 7449862223)) (node (lf 16175194287) (lf 6125057704176870785044) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473613) (lf 126452897726516) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880044) (lf 8486457131592242069548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511405016791359471638) (lf 134702523645972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510730462) (lf 8781623047872106397734) (lf 16510730462) (lf 16510730462))) (node (node (lf 14563844233) (lf 1117004866834595916) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 1008926169741606964) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 134702523826218) (lf 14832853205) (lf 14832853205)) (lf 3162411)) (node (node (lf 10625756967207516225552) (lf 864776894657544220) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027664488512300269574) (lf 963886874261880890) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676933) (lf 7969732104954111623176) (lf 15906676933) (lf 15906676933)) (lf 3244383)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613961) (lf 123152416636986) (lf 1613961) (lf 1613961)) (node (lf 16577781959) (lf 666609712812425228) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269899) (lf 125353386082344) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 1117009263874179112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 747682203089240090) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 112155286782004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 1103503964563554326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 981871590655615114) (lf 1117012563415990362) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115624272048) (lf 1117024657037197364) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025162911) (lf 1103489673596534846) (lf 123710025162911) (lf 123710025162911)) (lf 3277119))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 963864884028997672) (lf 56628003282983) (lf 56628003282983)) (node (lf 5167996997) (lf 8855392024062220468288) (lf 5167996997) (lf 5167996997)) (node (lf 136355549855972) (lf 7305586270103599759372) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7527046280383705464964) (lf 94565113888779) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 954857684640104492) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 7453232293481722200100) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474325) (lf 116553870163979) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 1035933474257109044) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 134703328296992) (lf 16711885015) (lf 16711885015)) (lf 3277077)) (node (node (lf 121506572181645) (lf 1008892084880736284) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 954863183674900534) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315872) (lf 1103512765085892696) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 85771235524636) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 136347495333928) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 8412679180088710447180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929871) (lf 972878683977744396) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 116557561364532) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 1026915279751823404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 1103490769752735756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924184) (lf 7305703377987562766374) (lf 25233924184) (lf 25233924184))) (node (node (lf 12282224791) (lf 9329000506) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 1026937269984591924) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 1103512761596231716) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326241)) (node (node (lf 6375858207) (lf 1035913683047710748) (lf 6375858207) (lf 6375858207)) (node (lf 14295867589) (lf 1035933474257109050) (lf 14295867589) (lf 14295867589)) (node (lf 15504007363) (lf 693629111553441800) (lf 15504007363) (lf 15504007363)) (lf 3359063))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1368199) (lf 1368199)) (node (lf 3288703019) (lf 963875879145439272) (lf 3288703019) (lf 3288703019)) (node (lf 14966972615) (lf 8412697199984778100822) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 7305658332095684329492) (lf 1974385) (lf 1974385))) (node (node (lf 139273) (lf 9060565044) (lf 139273) (lf 139273)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1103492969312894996) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162371) (lf 972885284000301124) (lf 3162371) (lf 3162371))) (node (node (lf 118757323341960) (lf 1008922874092453972) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576148527) (lf 1080983764853276724) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1103512761998884906) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 2885984291) (lf 981870486714007580) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1080980466318344250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 7453232278088559411208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8265105201110486532124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 125351439925306) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941383) (lf 6493920523659648335884) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 136348770959400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1026940568519524392) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 9150666049822886068324) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 828753601236353050) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1035927979182309430) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 123151745237044) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1103473178505953306) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 18143888236565) (lf 1080989263955099748) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 963870381587251254) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 1103503967247908926) (lf 14967070935) (lf 14967070935)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1080958476085461032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 9150548936441364922432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098538) (lf 828747003226963980) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253963) (lf 9060171828) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 1026915279751774252) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 1103503963624030216) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 828759099465662500) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 119852807700491) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 954875276826345524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777877) (lf 134705073340448) (lf 1777877) (lf 1777877)) (lf 3277079)) (node (node (lf 990878240020267148) (lf 774704901707366428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 8412724203990356328502) (lf 1613893) (lf 1613893)) (node (lf 15101313244) (lf 6124949611188743929864) (lf 15101313244) (lf 15101313244)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 85765799510027) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732491784) (lf 112155286781992) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 647239) (lf 9150611993433217990732) (lf 647239) (lf 647239)) (node (lf 61030076833871) (lf 5682272796012252938260) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695879) (lf 119852807651339) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 1116987273641410604) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1103512759985618956) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 882806693175001126) (lf 2007277) (lf 2007277))) (node (node (lf 7896026205551422750854) (lf 136347495383051) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 483373) (lf 1117009263874179124) (lf 483373) (lf 483373)) (node (lf 122610245066907) (lf 1103486373450989606) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 12819095703) (lf 819740897981153308) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 954875276826345530) (lf 15369543813) (lf 15369543813)) (node (lf 195719848542276) (lf 792708304429383688) (lf 195719848542276) (lf 195719848542276)) (lf 3227993))) (node (node (node (lf 1188959098322862084) (lf 3489988619) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 1080969471201902632) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583948877) (lf 8486529212276024311894) (lf 7583948877) (lf 7583948877)) (node (lf 16175177905) (lf 8191048005539336503318) (lf 16175177905) (lf 16175177905))) (node (node (lf 9731940489) (lf 131948911951883) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 864791188308672564) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 1103466581167652886) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260675) (lf 8191327250706466537534) (lf 3260675) (lf 3260675))) (node (node (lf 118759605043336) (lf 1117009265149542484) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115691372719) (lf 123152416636980) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832738461) (lf 1103490772168654896) (lf 14832738461) (lf 14832738461)) (lf 3244337)) (node (node (lf 11476967587) (lf 85769020981276) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 1026938369496236090) (lf 15503843527) (lf 15503843527)) (node (lf 65428391780423) (lf 6494019600652427411464) (lf 65428391780423) (lf 65428391780423)) (lf 3391845))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 8043645193033766928412) (lf 15235080355) (lf 15235080355)) (node (lf 1630405) (lf 1008926169741606970) (lf 1630405) (lf 1630405)) (node (lf 13208400242012120989734) (lf 7969849198544423469064) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1122437) (lf 112155286634507) (lf 1122437) (lf 1122437)) (node (lf 130304007577771) (lf 112157300195368) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513262256589733904) (lf 8486511200076538052698) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 811091) (lf 7969741119849947774998) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 100059450884107) (lf 1543675923) (lf 1543675923)) (node (lf 100067571941522) (lf 1008906378532012084) (lf 100067571941522) (lf 100067571941522)) (node (lf 135804653068439) (lf 1103478675795738646) (lf 135804653068439) (lf 135804653068439)) (lf 3482023)) (node (node (lf 85232590831888008332066826) (lf 1035945571099918422) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 1080989262411497524) (lf 12819292335) (lf 12819292335)) (node (lf 53332690001951) (lf 134702926594110) (lf 53332690001951) (lf 53332690001951)) (lf 3473717))) (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 9150593952646429409308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 8265060184905422045248) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892581) (lf 7453151215494289850380) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 94567060160556) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1117015860944044072) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 134699301470216) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 792723697592205344) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122309) (lf 1116992772475125814) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 136347495383092) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 1103500666297057306) (lf 123709622509781) (lf 123709622509781)) (lf 3211535)) (node (node (lf 18143888187405) (lf 131950724382826) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 8043645207327418089526) (lf 6644359235) (lf 6644359235)) (node (lf 14967038111) (lf 1103512763743715396) (lf 14967038111) (lf 14967038111)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 116553870114856) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 8486511185782886891584) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177901) (lf 882782497342226444) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723245044590002182) (lf 105557411659787) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 819749694074175532) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 134699569905676) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 909828290805055524) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 125353386082362) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 1035940071326974004) (lf 16711622839) (lf 16711622839)) (node (lf 2040025) (lf 134702523777060) (lf 2040025) (lf 2040025)) (lf 3244315)) (node (node (lf 4228128799) (lf 864776894657495068) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 8855464076158700388406) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 6051198663690790535176) (lf 7181475939) (lf 7181475939)) (lf 3244369))) (node (node (node (lf 1105927) (lf 954848891969896476) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 125351036928040) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9150548947436481200212) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 765693303332274196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187857) (lf 125353386082356) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 7896161321232462676012) (lf 132503030833297) (lf 132503030833297)) (node (lf 65426780905495) (lf 1103473178103300116) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577847487) (lf 1071957877524906022) (lf 16577847487) (lf 16577847487))) (node (node (lf 14563860617) (lf 1026932871938015243) (lf 14563860617) (lf 14563860617)) (node (lf 434221) (lf 117654858416180) (lf 434221) (lf 434221)) (node (lf 990912328639266970) (lf 1103503965637296166) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408169)) (node (node (lf 10625756950164884652048) (lf 8486322014807327686684) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 112157300195386) (lf 1630279) (lf 1630279)) (node (lf 15369789605) (lf 7231862342004387381256) (lf 15369789605) (lf 15369789605)) (lf 3473755)))) (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 864776897476165660) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630345) (lf 1117012562409111610) (lf 1630345) (lf 1630345)) (node (lf 16577847527) (lf 8781650052977196253192) (lf 16577847527) (lf 16577847527))) (node (node (lf 352267) (lf 119855827861544) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1008922871206674472) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271053890715664) (lf 8855464095949909688410) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 2023669) (lf 7305793441184017317910) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 954863185889493046) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 1080963973643681844) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061571222) (lf 1103490770423824406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529)) (node (node (lf 120407060603027) (lf 1026940568519524363) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 1117019159478976564) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 134704671424600) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522871))) (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 94561892663336) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 8265096213702441074752) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974501) (lf 5682272791614206427148) (lf 1974501) (lf 1974501))) (node (node (lf 112711552966797) (lf 981879285827190828) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 94561892728876) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1103478674856214536) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 972868784883023904) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 112159246352442) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 981890277923356724) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 134701985955872) (lf 15101272279) (lf 15101272279)) (lf 3326223)) (node (node (lf 86322065875085) (lf 85765799608348) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 918834386655871030) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 1103500669518282826) (lf 53332690018337) (lf 53332690018337)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 85765396856839) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 126450682724392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 990904631520952460) (lf 8486457149184428113996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994217999302828) (lf 7231889365801174908940) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433745) (lf 112159514787892) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 963864884029112364) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 1103478675124649996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161176) (lf 828755801064947750) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671546515) (lf 126450682773515) (lf 10671546515) (lf 10671546515)) (node (lf 3959840795) (lf 963886874261880884) (lf 3959840795) (lf 3959840795)) (node (lf 1558297154224275482) (lf 1103492970386636836) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211553)) (node (node (lf 6375596059) (lf 981870486713958428) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 981890277923356730) (lf 15369543875) (lf 15369543875)) (node (lf 15504023779) (lf 675614713043927048) (lf 15504023779) (lf 15504023779)) (lf 3391829))) (node (node (node (lf 581639) (lf 1035913685262712860) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 136347495383080) (lf 95668988559498) (lf 95668988559498)) (node (lf 13893198023) (lf 9150593983432754987092) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 6493992585651732906004) (lf 16040911055) (lf 16040911055))) (node (node (lf 139277) (lf 126450682724363) (lf 139277) (lf 139277)) (node (lf 1080961229026328720) (lf 8265105209906579554348) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 1103486372243030036) (lf 119311441748167) (lf 119311441748167)) (node (lf 16510730430) (lf 8781541985277836836906) (lf 16510730430) (lf 16510730430))) (node (node (lf 14564139157) (lf 963886877550231636) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244535) (lf 1026940568519524404) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 1103489672254357546) (lf 14832853197) (lf 14832853197)) (lf 3195179)) (node (node (lf 10625756967207516209168) (lf 918820090991296540) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12027736546106338197510) (lf 1008922871206674490) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676901) (lf 828753600028393480) (lf 15906676901) (lf 15906676901)) (lf 3277151)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 8412670146501176623132) (lf 55528894308389) (lf 55528894308389)) (node (lf 1777801) (lf 1080987063388209210) (lf 1777801) (lf 1777801)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 126453166161960) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 1008923970718318632) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933443) (lf 1080987063388291168) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 765696601867157530) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1026920779659116598) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 116553870164020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1103512760656707606) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 981870491076804746) (lf 1026943867054456843) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953567416) (lf 864791188308705334) (lf 12953567416) (lf 12953567416)) (node (lf 15101321423) (lf 1103490773108179006) (lf 15101321423) (lf 15101321423)) (lf 3309887))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 1008900880973791272) (lf 56628540153895) (lf 56628540153895)) (node (lf 5167996941) (lf 9150539929242110165056) (lf 5167996941) (lf 5167996941)) (node (lf 61030076604459) (lf 7453160222693544607756) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 100064618266676) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 963864884029063212) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369477) (lf 1103490769484300296) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 7969741127546529169444) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 116557561364538) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 105560230330420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 134703462531104) (lf 15101272277) (lf 15101272277)) (lf 3162391)) (node (node (lf 86321998758028) (lf 1116978477548240924) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 8412679167994082541622) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 1103512765488545886) (lf 123710025212121) (lf 123710025212121)) (lf 3244363))) (node (node (node (lf 11074084997) (lf 819740903148535836) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 100059450884136) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097415308) (lf 8486484170782192386124) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856929839) (lf 7453340366678639755276) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695883) (lf 117656804573236) (lf 1695883) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 1035922479140782124) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1103492968776024076) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 7453277330577507614758) (lf 16712130777) (lf 16712130777))) (node (node (lf 14429708439) (lf 131950455947322) (lf 14429708439) (lf 14429708439)) (node (lf 11584834533905444192282) (lf 1035944469373550644) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610379350219) (lf 1103475378334548006) (lf 122610379350219) (lf 122610379350219)) (lf 3359011)) (node (node (lf 10671579287) (lf 85769020932124) (lf 10671579287) (lf 10671579287)) (node (lf 15369609413) (lf 105560230330426) (lf 15369609413) (lf 15369609413)) (node (lf 15504007331) (lf 738665108095631368) (lf 15504007331) (lf 15504007331)) (lf 3490135))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 981890277923356712) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 8412724221582542372950) (lf 16040714439) (lf 16040714439)) (node (lf 7584210993) (lf 7453367392674450538516) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288604689) (lf 7113965579) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 8855464070661142249516) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1103500665894404116) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 972886383511928902) (lf 3187075) (lf 3187075))) (node (node (lf 118759605059732) (lf 1035944471588290644) (lf 118759605059732) (lf 118759605059732)) (node (lf 96111964126363120197550110) (lf 1117012562409111604) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 134702523875376) (lf 15101304989) (lf 15101304989)) (lf 3326251)) (node (node (lf 2886000675) (lf 1008892084880883740) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 1117009263874179130) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 7969741112153366380552) (lf 1892455) (lf 1892455)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 8412679153700431380508) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1080989262411497530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 94567060111404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 119853881704488) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 1103458883646619656) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 8191102050933888303130) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 100064618692662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 125351036928052) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 1103475377529241626) (lf 66526963769429) (lf 66526963769429)) (lf 3260685)) (node (node (lf 18143888236557) (lf 1117018060974129252) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 981884780365168694) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 1103490773510832196) (lf 122610245099679) (lf 122610245099679)) (lf 3195205))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1116987273641295912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849541) (lf 8265123235300205346880) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630363545428901930) (lf 7010456379322219577356) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385035) (lf 3892740107) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 1035922479140732972) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 1103512759717183496) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130743) (lf 7010555471708161441828) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836371475) (lf 119856096297018) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 963882476215304244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 134706147213344) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 120956816359564) (lf 7084324429206577840156) (lf 120956816359564) (lf 120956816359564)) (node (lf 55530505150531) (lf 8486511180285328752694) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101313240) (lf 7231754255613330292744) (lf 15101313240) (lf 15101313240)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 85771235573788) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 116553870164008) (lf 1400875) (lf 1400875)) (node (lf 778319) (lf 8265105231896812109908) (lf 778319) (lf 778319)) (node (lf 61030076833839) (lf 6125012668180596998164) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433759) (lf 119856096297012) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 7822284272944942678060) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 1103464382010146836) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 891813892429758502) (lf 2007261) (lf 2007261))) (node (node (lf 10134659209) (lf 136348770959418) (lf 10134659209) (lf 10134659209)) (node (lf 483357) (lf 981902372551442484) (lf 483357) (lf 483357)) (node (lf 122610245001371) (lf 1103489671985922086) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 14966579351) (lf 7527091322972686172188) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 963882476215304250) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542244) (lf 855758700152094728) (lf 195719848542244) (lf 195719848542244)) (lf 3277145))) (node (node (node (lf 9740061023700435124228) (lf 9328558120) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020201997) (lf 954875276826345512) (lf 3020201997) (lf 3020201997)) (node (lf 7584096335) (lf 1026938369899003990) (lf 7584096335) (lf 7584096335)) (node (lf 132507124990128) (lf 7231862349700968775702) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 136348502523956) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 918834384642424884) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 134700240994326) (lf 122609976631447) (lf 122609976631447)) (lf 3285391)) (node (node (lf 1269787) (lf 981902375571374166) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 1080987063388209204) (lf 106115691372703) (lf 106115691372703)) (node (lf 8265136760400524181660) (lf 1103492971191943216) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309873)) (node (node (lf 12013838499) (lf 1080949679992553500) (lf 12013838499) (lf 12013838499)) (node (lf 15503909063) (lf 1035945568885194810) (lf 15503909063) (lf 15503909063)) (node (lf 61029808136231) (lf 828759097586614280) (lf 61029808136231) (lf 61029808136231)) (lf 3424613))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 8265006121918684200988) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 1026940568519524410) (lf 13356277897) (lf 13356277897)) (node (lf 16040911075) (lf 7453367386077380771848) (lf 16040911075) (lf 16040911075))) (node (node (lf 1187977) (lf 116557292929064) (lf 1187977) (lf 1187977)) (node (lf 95119232770189) (lf 1117004865827602472) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513271052682756112) (lf 1008926170412744794) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 811059) (lf 7305676347593705472022) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 100064886734902) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 1026920777309929524) (lf 3557072917) (lf 3557072917)) (node (lf 135804116066455) (lf 134702523662358) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 85232590957989897477251082) (lf 1080981567373705302) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819292319) (lf 1117018059967332404) (lf 12819292319) (lf 12819292319)) (node (lf 12913153249393756520526) (lf 134703329247300) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522869))) (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 9150611967044938924060) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 8412634137495366893632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712081639) (lf 7969660049559096819724) (lf 16712081639) (lf 16712081639))) (node (node (lf 95118293049477) (lf 94561892663307) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 1117018059967332392) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1103472077786349576) (lf 14698602707) (lf 14698602707)) (node (lf 2007253) (lf 792724797103849504) (lf 2007253) (lf 2007253))) (node (node (lf 10182836931262867980292) (lf 105562176487482) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 918839882200645684) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 134701180551200) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 2214830101) (lf 136348502524010) (lf 2214830101) (lf 2214830101)) (node (lf 13356277955) (lf 9150449851752004452406) (lf 13356277955) (lf 13356277955)) (node (lf 8265145767599913156766) (lf 1103500669249847366) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 117653515960360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 1008911876761583680) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 909804095509102604) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 105562444922932) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 864785690750566444) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237781) (lf 1103472078054785036) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 7969849213937586257956) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 125351036928011) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 112157300195380) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1103486373316771876) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 6375612447) (lf 918820090991247388) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 918839882200645690) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806307) (lf 6124985639985762959368) (lf 6778806307) (lf 6778806307)) (lf 3260753))) (node (node (node (lf 73735) (lf 963856091224653852) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 126450682773544) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 8412724220483030745172) (lf 6375989319) (lf 6375989319)) (node (lf 16175194343) (lf 101165002129428) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 125351036878859) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 8265096202707324796972) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 1103475377126588436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577716415) (lf 7969885243834116915238) (lf 16577716415) (lf 16577716415))) (node (node (lf 14564139159) (lf 112157300195339) (lf 14564139159) (lf 14564139159)) (node (lf 434205) (lf 1080981565829988404) (lf 434205) (lf 434205)) (node (lf 999919527894007962) (lf 1103512761730449446) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457321)) (node (node (lf 10625756967207516225564) (lf 819740901202378780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630687883331) (lf 1080976068271767610) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307497681061) (lf 7305649318299359805448) (lf 130307497681061) (lf 130307497681061)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 8855301932278463594524) (lf 55528894275619) (lf 55528894275619)) (node (lf 1777861) (lf 1026943867054456890) (lf 1777861) (lf 1777861)) (node (lf 16040911047) (lf 5534689831825006821388) (lf 16040911047) (lf 16040911047))) (node (node (lf 614411) (lf 119852807553035) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 1026937269984591912) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 7453367393773962166294) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 963870384875814966) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1116992771199516724) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1103492969447112726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913)) (node (node (lf 711654513434574986) (lf 1035947770123173978) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 131948912394292) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 134705074077790) (lf 15101321435) (lf 15101321435)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 30239321546787) (lf 864785690750451752) (lf 30239321546787) (lf 30239321546787)) (node (lf 981897982089117834) (lf 8412670166292385923136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040037) (lf 7010438364923710062604) (lf 2040037) (lf 2040037))) (node (node (lf 6346382602072256233604) (lf 1026915282100977708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 864785690750517292) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 134702523547656) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 828753601907441700) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 112159514787898) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 1008911876090232884) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 16443179040) (lf 15101272279) (lf 15101272279)) (lf 3195157)) (node (node (lf 121506572230805) (lf 864776894657396764) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624729795) (lf 9150503894947532996662) (lf 13624729795) (lf 13624729795)) (node (lf 6510338081) (lf 1103512764146368586) (lf 6510338081) (lf 6510338081)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 85770967089180) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 7113965608) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 954875278302806092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 882806691430170636) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 116557292929076) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 981879282807029804) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 134702523580428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25233924214) (lf 7969759143044550311974) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282159251) (lf 9060565050) (lf 12282159251) (lf 12282159251)) (node (lf 3959775259) (lf 981901273039798324) (lf 3959775259) (lf 3959775259)) (node (lf 1558297154224209946) (lf 1103500666968145956) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244321)) (node (node (lf 4228112407) (lf 1008892084880834588) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1008911876090232890) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (lf 3473749))) (node (node (node (lf 1122439) (lf 85771235967004) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 918839882200645672) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 9150611997831264501844) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 6494001592850987663380) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 126453166161972) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564880016) (lf 8412679162496524402732) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441748119) (lf 1103489670777962516) (lf 119311441748119) (lf 119311441748119)) (node (lf 16510599358) (lf 7969903260431649685546) (lf 16510599358) (lf 16510599358))) (node (node (lf 14564139145) (lf 963886877818667092) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244511) (lf 1035947767908483124) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853149) (lf 1103492970789290026) (lf 14832853149) (lf 14832853149)) (lf 3244331)) (node (node (lf 1335331) (lf 954848888547131420) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 1035944469373550650) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 7010510420318724866056) (lf 15369543845) (lf 15369543845)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 8855392004271011168284) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760544960648) (lf 1117015860944044090) (lf 118760544960648) (lf 118760544960648)) (node (lf 15503777959) (lf 6124985642184786214924) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 9329000488) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 1117010363385823272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 9150666047623862812768) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 101165404782618) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1026920779927552054) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 117653516009524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 134700509429786) (lf 53332287348821) (lf 53332287348821)) (lf 3178765)) (node (node (lf 981871590588432522) (lf 1117015861950873696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953567408) (lf 918834384642457654) (lf 12953567408) (lf 12953567408)) (node (lf 15101321375) (lf 1103492972131467326) (lf 15101321375) (lf 15101321375)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1035922479140667432) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 8265105220901695832128) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 6125012663782550487052) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 100059182432267) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 981879282806980652) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1103492968507588616) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 6494019616045590200356) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670533) (lf 117656804573242) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 1080969471201902644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 134703730999328) (lf 15101272277) (lf 15101272277)) (lf 3211543)) (node (node (lf 120956816408724) (lf 774704901304713244) (lf 120956816408724) (lf 120956816408724)) (node (lf 15235375299) (lf 8486466144289054965814) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095064) (lf 5460866824533992112136) (lf 123709958095064) (lf 123709958095064)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 819740903416971292) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508196) (lf 1008906378532012072) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 981896876067078220) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 7453367388276404027404) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1302663) (lf 117653515960331) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 94565114003500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775721031) (lf 1103500665357533196) (lf 52232775721031) (lf 52232775721031)) (node (lf 16711884985) (lf 7969786164642314584102) (lf 16711884985) (lf 16711884985))) (node (node (lf 14429905047) (lf 131948912001035) (lf 14429905047) (lf 14429905047)) (node (lf 532539) (lf 116555346772020) (lf 532539) (lf 532539)) (node (lf 122610379350171) (lf 1103478676869480486) (lf 122610379350171) (lf 122610379350171)) (lf 3195173)) (node (node (lf 12819095707) (lf 1080949679992504348) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 1080969471201902650) (lf 15369674949) (lf 15369674949)) (node (lf 1035953273856082082) (lf 747672307484590088) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178841))) (node (node (node (lf 1122313) (lf 94560953106443) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1026926274868150312) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8855446079352376918102) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713584) (lf 693636808134836246) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 270353) (lf 9329000500) (lf 270353) (lf 270353)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1103503964429336596) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 972888582535184458) (lf 3195139) (lf 3195139))) (node (node (lf 972878684649324680) (lf 1080980467862077524) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732417495893935505438) (lf 1026943867054456884) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832804045) (lf 1103486374122078256) (lf 14832804045) (lf 14832804045)) (lf 3522861)) (node (node (lf 87650737709102135901454371) (lf 1026906483658801180) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14430036163) (lf 981902372551442490) (lf 14430036163) (lf 14430036163)) (node (lf 61029808365639) (lf 8191102041038283653128) (lf 61029808365639) (lf 61029808365639)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 9150548916650155622428) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 1117019159478976570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 7010429357724455305228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 94561490010123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1103463281693196296) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 8191210137324945391642) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1080963975187660854) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 126450682773556) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549291054346977364) (lf 134702523695130) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3293453)) (node (node (lf 2214830107) (lf 1080990363735162982) (lf 2214830107) (lf 2214830107)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 1103492972534120516) (lf 14967070927) (lf 14967070927)) (lf 3227973))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 3892740136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886871749) (lf 8412697187890150195264) (lf 130305886871749) (lf 130305886871749)) (node (lf 1630361895557480490) (lf 765688905285763084) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 9328607284) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 94565113954348) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 1103463281961631756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023655) (lf 7305703376888051138596) (lf 2023655) (lf 2023655))) (node (node (lf 47832446984211) (lf 123154362794042) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 981896874993221684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1103473179177041956) (lf 16711950553) (lf 16711950553)) (lf 3326231)) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 1008906379203444790) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101296856) (lf 7453115184498247565320) (lf 15101296856) (lf 15101296856)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 864776894657298439) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 117653516009512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 909391) (lf 8412679184486756958292) (lf 909391) (lf 909391)) (node (lf 110620845065368920025317422) (lf 6272586620770541846548) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 123154362794036) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 7896071249239915102252) (lf 132504104607919) (lf 132504104607919)) (node (lf 47834326425623) (lf 1103466581033435156) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 909828290939273254) (lf 1941725) (lf 1941725))) (node (node (lf 12416376981) (lf 918839882200645639) (lf 12416376981) (lf 12416376981)) (node (lf 532533) (lf 1008923970718318644) (lf 532533) (lf 532533)) (node (lf 999920078253867210) (lf 1103490771497566246) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711)) (node (node (lf 14966841503) (lf 7896026204447548293148) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 981896874993221690) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 972852292208558088) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359067))) (node (node (node (lf 1188972292462395396) (lf 100059182333963) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11068262641749675245580) (lf 963882476215304232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7584096333) (lf 8855464093750886432854) (lf 7584096333) (lf 7584096333)) (node (lf 974947) (lf 7305649325995941199894) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 136347495333899) (lf 11879456905) (lf 11879456905)) (node (lf 3691405331) (lf 954863182198259764) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 1103472078725873686) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 50029725442067) (lf 1008923973335646294) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575607) (lf 1117015860944044084) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 1103500667773452336) (lf 1826911) (lf 1826911)) (lf 3326257)) (node (node (lf 15235063971) (lf 1116978477548388380) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 117654858416186) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012121219142) (lf 7305703361494888349704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8412580074508629049372) (lf 15235113123) (lf 15235113123)) (node (lf 1777863) (lf 119853881704506) (lf 1777863) (lf 1777863)) (node (lf 15504007367) (lf 7969876220142187741192) (lf 15504007367) (lf 15504007367))) (node (node (lf 106507) (lf 116553870016523) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 963886874261880872) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473472877428752) (lf 8855446081551400173658) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 679987) (lf 972878684648833046) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 918834388870463542) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 1035927976698888244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 1103486372377247766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 1117010364392734806) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 126450951569460) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 134703463465030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 94561490010152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 7896161332227578953792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974503) (lf 8191020978444014092300) (lf 1974503) (lf 1974503))) (node (node (lf 112710479093893) (lf 94567328596012) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 136347495776296) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 1103473177297993736) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 101166210138144) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 105557411708939) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 954868679756480564) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 134701314785312) (lf 136903762043093) (lf 136903762043093)) (lf 3260687)) (node (node (lf 2214830093) (lf 136348770959466) (lf 2214830093) (lf 2214830093)) (node (lf 13624713411) (lf 8265060179407863906358) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1103503967784779846) (lf 1843297) (lf 1843297)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 9060024331) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 119852807651368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 828752500785184780) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 112159246352436) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 918828887084318764) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330671253) (lf 1103473177566429196) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 7969885242734605287460) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044239291965446) (lf 125353654517818) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136352328261814) (lf 1080976068271767604) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 1103489671851704356) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 2080595991) (lf 954848888547082268) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 954868679756480570) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181492323) (lf 6493920521460625080328) (lf 7181492323) (lf 7181492323)) (lf 3293521))) (node (node (node (lf 188423) (lf 1026906486007955484) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 7114014760) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 8486511196778003169364) (lf 7449731143) (lf 7449731143)) (node (lf 16175194319) (lf 855765297221861396) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 125353654517812) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 8412670155297269645356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 1103478675661520916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040845503) (lf 8191327237512327004198) (lf 16040845503) (lf 16040845503))) (node (node (lf 12416360585) (lf 1080976069815566412) (lf 12416360585) (lf 12416360585)) (node (lf 368669) (lf 1117010363385823284) (lf 368669) (lf 368669)) (node (lf 15101305051) (lf 1103478677137915946) (lf 15101305051) (lf 15101305051)) (lf 3522857)) (node (node (lf 87046201075363972919820304) (lf 9150404801462079504412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687948871) (lf 1117004865827602490) (lf 56630687948871) (lf 56630687948871)) (node (lf 125909316706469) (lf 7453223270889304653832) (lf 125909316706469) (lf 125909316706469)) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 7896161312436369653788) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564237449) (lf 1035951066443415610) (lf 14564237449) (lf 14564237449)) (node (lf 16040911015) (lf 5682263784414951669772) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155211) (lf 123151745089547) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 116555346772008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 8855473106447699329120) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8191327228716233981974) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 981884783385329718) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 105557411708980) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061472918) (lf 1103500666028621846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681)) (node (node (lf 8043492070650799079562) (lf 1080983766396960858) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624272048) (lf 136347495776308) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321431) (lf 134706147819630) (lf 15101321431) (lf 15101321431)) (lf 3162431))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 954857684640038952) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 8486457142587358347328) (lf 1679437) (lf 1679437)) (node (lf 2040049) (lf 7231799293808627335180) (lf 2040049) (lf 2040049))) (node (node (lf 7526974222789667537028) (lf 1026915279751708683) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 918828887084269612) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 1103486371437723656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 7305658340891777351716) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 116557292929082) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 1026926274868150324) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777879) (lf 134702925594656) (lf 1777879) (lf 1777879)) (lf 3227925)) (node (node (lf 121506572230797) (lf 963856087935942684) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 8265096208204882935862) (lf 14161600707) (lf 14161600707)) (node (lf 6510288929) (lf 1103503968992739416) (lf 6510288929) (lf 6510288929)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 85765396856843) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 131948911951912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464460) (lf 8043744298613848326220) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929895) (lf 909828289194442764) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 116553870114827) (lf 1302667) (lf 1302667)) (node (lf 62125695639569) (lf 1008900880973905964) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002017000365523092) (lf 1103489670241091596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 828759099599880230) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14429642899) (lf 7114014731) (lf 14429642899) (lf 14429642899)) (node (lf 34638576115755) (lf 1008922871206674484) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558295504352788506) (lf 1103503965503078436) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277089)) (node (node (lf 6375596055) (lf 1026906483658752028) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1026926274868150330) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (lf 3490133))) (node (node (node (lf 1237127) (lf 1080949681536499740) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 954868679756480552) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 9150666041026793046100) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317645164718) (lf 828753600833699860) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 7113965575) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564863632) (lf 8412697176895033917484) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881991) (lf 1103490770289606676) (lf 122610110881991) (lf 122610110881991)) (node (lf 15973728446) (lf 909834889216999492) (lf 15973728446) (lf 15973728446))) (node (node (lf 101165137297544) (lf 1008922873824018516) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356211759) (lf 119853881704500) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 1103500667370799146) (lf 15101305045) (lf 15101305045)) (lf 3260715)) (node (node (lf 2617548835) (lf 963856087936090140) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 116555346772026) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 130307497435301) (lf 7305658325498614562824) (lf 130307497435301) (lf 130307497435301)) (lf 3342687)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 9150539909450900865052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1035953265466703930) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 6272559594774731063308) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 131950724382760) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 1008926169741606952) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1080989262411546724) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 855768595756744730) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 119852807700532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882133) (lf 1103472078994309146) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 1286173) (lf 1117015862219309152) (lf 1286173) (lf 1286173)) (node (lf 12953518256) (lf 954863182198292534) (lf 12953518256) (lf 12953518256)) (node (lf 122610245099727) (lf 1103500668712976446) (lf 122610245099727) (lf 122610245099727)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 94565113888808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167947789) (lf 8412679173491640680512) (lf 5167947789) (lf 5167947789)) (node (lf 1630363545429098570) (lf 6272586616372495335436) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647185) (lf 100064886702132) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 1008900880973856812) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1103500665089097736) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7010528450110397169700) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 119855827861562) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 1116998268757737524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 134704670638112) (lf 16711885013) (lf 16711885013)) (lf 3227927)) (node (node (lf 120956816408716) (lf 6715389547731715719196) (lf 120956816408716) (lf 120956816408716)) (node (lf 8338874188302428700867) (lf 8412697182392592056374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095064) (lf 630578716770140168) (lf 123709958095064) (lf 123709958095064)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 85770967138332) (lf 11074117765) (lf 11074117765)) (node (lf 1333088032240467976) (lf 105557411708968) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 647243) (lf 8855464088253328293964) (lf 647243) (lf 647243)) (node (lf 62129856897071) (lf 8781532961585907662860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1433735) (lf 119855827861556) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 1080958476085575724) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775720983) (lf 1103503963892465676) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521802424) (lf 855785095410728998) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 100615985488019) (lf 136348502523962) (lf 100615985488019) (lf 100615985488019)) (node (lf 483381) (lf 1080980466318344244) (lf 483381) (lf 483381)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (lf 3309861)) (node (node (lf 14966579355) (lf 1116978477548339228) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1116998268757737530) (lf 14295801989) (lf 14295801989)) (node (lf 1876069) (lf 765686706262507528) (lf 1876069) (lf 1876069)) (lf 3211609))) (node (node (node (lf 9740061023700435124228) (lf 9060122664) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288703013) (lf 105560230330408) (lf 3288703013) (lf 3288703013)) (node (lf 1071978770998051014) (lf 9150593984532266614870) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194289) (lf 7010456384819777716246) (lf 16175194289) (lf 16175194289))) (node (node (lf 401425) (lf 131950455947316) (lf 401425) (lf 401425)) (node (lf 3557187619) (lf 100059450884148) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415255) (lf 1103512760522489876) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 999917876880851032) (lf 3227907) (lf 3227907))) (node (node (lf 118759605059720) (lf 1117009264881107028) (lf 118759605059720) (lf 118759605059720)) (node (lf 11732412989545260630046) (lf 1035951066443415604) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832803997) (lf 1103489672657010736) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 11208532131) (lf 1035913683047759900) (lf 11208532131) (lf 11208532131)) (node (lf 14430101703) (lf 1008923970718318650) (lf 14430101703) (lf 14430101703)) (node (lf 56631493189671) (lf 8781397851398063046664) (lf 56631493189671) (lf 56631493189671)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 8412724189696705167388) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 1117024657037197370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175128805) (lf 7231790286609372577804) (lf 16175128805) (lf 16175128805))) (node (node (lf 95118293082253) (lf 94567328546860) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 1035951066443415592) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1103464381204840456) (lf 14698586323) (lf 14698586323)) (node (lf 1108019663920054450) (lf 7969903251635556663322) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46731190509587) (lf 1080963975456096310) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 7114014772) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248956297302) (lf 1103486372645683226) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3326221)) (node (node (lf 15944730714125) (lf 1117019160754192486) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1026920777309962294) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 1103500669115629636) (lf 14967070879) (lf 14967070879)) (lf 3260741))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 105557411659816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 8486484164185122619456) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 101164465258508) (lf 16175177957) (lf 16175177957))) (node (node (lf 647199) (lf 105557411659783) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 1080958476085526572) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 1103464381473275916) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023639) (lf 7453277329477995986980) (lf 2023639) (lf 2023639))) (node (node (lf 47832447049751) (lf 123151745237003) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 1008918473160097844) (lf 12953526455) (lf 12953526455)) (node (lf 1843417) (lf 1103475378200330276) (lf 1843417) (lf 1843417)) (lf 3162395)) (node (node (lf 2214846491) (lf 819740897712701468) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 9150593966940080570422) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 7969624018563054534664) (lf 1859683) (lf 1859683)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 918820094950866972) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 119852807700520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 963886875604074580) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143666798638) (lf 828747003763834900) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695919) (lf 123151745187851) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 8265006130714777223212) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317907527) (lf 134700106776596) (lf 65427317907527) (lf 65427317907527)) (node (lf 16376496348) (lf 972878685722574886) (lf 16376496348) (lf 16376496348))) (node (node (lf 14563860629) (lf 981890281211904064) (lf 14563860629) (lf 14563860629)) (node (lf 532525) (lf 1026938369496236084) (lf 532525) (lf 532525)) (node (lf 999920078253867162) (lf 1103492970520854566) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863)) (node (node (lf 53330676293661) (lf 8043600157037493141532) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1008918473160097850) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848296484) (lf 6493992579054663139336) (lf 195719848296484) (lf 195719848296484)) (lf 3391835))) (node (node (node (lf 1188972292932182022) (lf 9060171816) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318390292645) (lf 981896874993221672) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583932433) (lf 9150611998930776129622) (lf 7583932433) (lf 7583932433)) (node (lf 974931) (lf 828753600967917590) (lf 974931) (lf 974931))) (node (node (lf 96766755176584) (lf 136348770959412) (lf 96766755176584) (lf 96766755176584)) (node (lf 12282388643) (lf 963870381587218484) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 1103473178237517846) (lf 135804653068487) (lf 135804653068487)) (lf 3326211)) (node (node (lf 50031738740763) (lf 1008923973604081750) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575599) (lf 1035953265466703924) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034775) (lf 1103503966308384816) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 11476983971) (lf 7527136358968959959068) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1080981565829988410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 7453277314084833198088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p33730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffe03983fe8f271fb43c947b58f2a1ed239fc83f0e7d41162d781e8a087040c0a05041806a0f8281fc1a503c53ffe33b82ea8e43084c78540c381863ffc390503d83ee0afc814c071205140ee01b83e0a07307dc1125037829a046a81ac3fb0a1940ce2d381e88e4f1c9c06150318a7e16f27cccf99013940be15a8fe48e63206c398502d8ce61212815c38b03c1408622f9020a053183c123502781163eca812c0e101f606ea811c7a30e114086032808d0e02400a80fcf270c3940764158804a0373f140f45019873e107a7b4c2a31ed11ec642087b0a02f024c15780e088530254214407b80ca030c390883f0e1201ec0038ff2a02b0b8c0704f9d80ca40523d3c0c31f3a050a392c0c30e421c9441f882f0e121e9c80ac07900120fa2809c52b0b79404607d900e885b0254216500f80e20ac4070500d80fe3ed40f44ffb80ca3fea805c7bf09054026186875ea00f03341764ffd9ffa10b2802c03d0139400e22b8065073e0faa800c06507d53ffe41f87bf09093ff601580e09ff7002403c472b8e56030a7fcc0650285107e319841e9e2716b47894ff78e1a1f0a7fac7210185187e30f82209fe708a411c482b908620ac3444ff180ca093c02080768ef31c343bc4fef9eca01fa7f6c0ed04a20a743af4fa187160b5a7bdc5ad09111d7e0328fa10fda1d7c11b8013000e3dea7d0c0650e221cec7d0479190361e427bfc0c31efe07a27f5c26d05cd3fa639b87429f0b00640618f850de91dc63f687709f13024c7c44fdf83f23f7a3cec82f0f393f9e0fc82928f5b1e543d64fe58cee0bb27cccf9901853f8e02b828503f2087a391c72301853e1e1a880c31f0e0602789c0c309123c4c390472d807e0194076819900f21cb40924fbf81263efa7f0c0fb05cd3f7e049827f04d13f767da81e09f2707dc7c94fdb86ae306a7ecc06501ca026403c8fd78e1a1c627eac107028109761a8825c9fa7125c2bf854a904b01c44124fd1892212e27e7c08b04b93f1e7e38b1e9f9b0d6458f4fcb86ae2b527e4c2af04d53f1e1aa8b3297a70d5c1ae8bd28f1b210c3c64fc58e6e1d327e1c7c90f2a1c7a38ec7710fda1c727e0c0fb050e0b9a4fcc35713f13ebe04780fb050e3eba37ec6fd0f913efe0ff82b704d53ef615882448ecb209c3b24fbb82ba0e4a412c2b110491fc63f885b08fbf210c3ef4fb98b621fc43674835906e20d2394c72901851f2e42187ca94cf299c1ab8a4c8e5b1cb4420870a8eb303e43ac49b986ae26e23b4c83f0ed13ede0f985fb047d1d6e417875a9f6b1d34386c82f0e193ece03380c31f3a052238bc8410e2d1dde3bb82d29f63176c7b7c6891ede1fda7d7c05701591dae420876a9f4701a47d14fad837e066c061809b1f331c8441f87148eb3023c02780ac8e031eb437ec0c30e021caa379c7590ebe1bcc37e87090f563e627d5c72501853e667cc807a9f53030c1f587251f4f20bc3d34fa58ebe1fb43d54fa383e608e27d0c077000a05027cdcf9b01853e7e7ce80c28df71bec0614737905e1cda7cec737105e1c9237dc6fb0e4d3e6e39482d50ef71bf43bd4f9980120faa399c83f0e653e5e033804101da3e5603b8f6581863d943844f93857a01c418e82448e8b206c3a24739842631ca37dc6fb0e7205027bbcf770eb13e460e381409f1f188c1124f8d907e1d627c5c33f072d1d0642087409f1307e413547a3907e1e8a7c3c7411f0b21043914f838e92078a7c0c1e101863dfe7b28748832302440c84f7d81920b9a3aec73910361d727bdc14100ee3de63998f77907e1c227bac1e1024a3dce3a58f7190821cb27b7c84510513c7e04a8f1e9edb1bf43af480d908620327b5c15d072d08a63af80c30dfa1ca2110c221004208a20cac09103293da60f98236832b04440ca4f6785a21dde06187771ecb20fc3904f6380e20af4412c1f704891c0e38188249ec3008c01b821e9ebf02440ca4f5d8d8e0cfc0aa82ff066d1e2e35283d10aea1322383c7070f153d6e10082030d3d3cbe2bc8f2e8e0b12ec3e786cf0e0a20ea7acc15506713d5e05084529eab1aa43654f53823a05c27a8c8330f03210c3c04f4f8d761a841a086d69e9b2b441ab8ab89e970b3433a4f4983f600e27a3c1f900ae088a3c3c8450f0d3d1609881b49e871a9424e85290aee04c42654f41892212ea79fc2f304660c42416c82d0d113cf635a86ea8fbb21143ee4f3b8fba21144184f398ae606da79bc6890fc220dc41647d1908a1f4279ac3951e670b9416e80e09e6300cc01a85d49e5f02840db42638572098a796c5750c8a0f6c22447f1906a20dc3f84f2b891e12e2794c50109f2046a287c3ad0a1d3c9e04a846b075a10b2792c47103b614042d2478f907e1e3a000c009000a000422c84d907d2050c791c7a90c23206c39c46078c0e184434f4f2183b6140c360815883fb034c06c803883f707ec0fe869e9e3f11b42164f1d88ea03823f3c83f0fcd3c6e2b884529e33192436f4f178d421ad436b4f1589061e8c789c83f0f7d143e04a846b0849142628786950a113c463478f0f8af21b7a786c4190c753c2e36685db1e1320cc3fcc8430ff13c1e2b886de98eb1a7434a81d303aa0cda634c4190a9d31866308c690a2e31d2630c5190a363182782c6ad0d9d3c0e506835b17a93c0625084a300713bfe2bf8efd892e152277dc23304a9) (ReplayFast.packedGroup 6 0x3ec05842e985de032c17451418af202ac0dd513f88fa2c9289ec47d178944ee23e8b10a27315bc2de51378a8244b289ac5c10bb544ce2478515097544c63f687f69f6317047d8512f8ae616da896c5730b7944ae2b784c8a25312942af512782160632892c49f0f15448e24f84c8a2430d1436b511f8bb21fec407511d8ad2127c265511b8f961fe42ec86830971446635186dea22f127c267511587aa444e24e84cca2230f54268510f87b617c2886c6c702aa0cda885c83b0d9d442641986cea09b1a8c82651078b9e173401c51058a3612e41dc8452a207127c2ae501585b64052880c66901c143fe09884caa1fb0b0433750fb85c20e524a5c16b036923ae4758357129543e6170867aa1ef07e413250f5811a022c87650f3906a203a878cfd321df1f8441a86cea1db170c31e50eb8922153a874c08d08c61fd2873c01f043d41fe2bc8f2f01c2407604781b69e3740742ff409983c241fc04c4e9d80b202ba1bbc35106ed3a26214842d074e3c6a73cc05b044939de73b81c71d1139de73c8e77039e3a7273cc1cd0392074473c4e898396072474450e58e2e1e92871c3eb21c3408c03b50df808a019c07390dd104e1ccc38a50dd8346026286dc6a30449436607484350092027286bc5730375435602183eb21a7408c03c50d1809e02ba867c597094a1572866c1d302220632865c64908a1432635f86eaa18f14fc2dd50c58566423c17550c3813241fc0f150c1839a0c340a050bf8bda0f842068569099542f60ac84f102f11c7615181f30e3942ee0758049086e027285cc04100ed186601a810d021e0ffc30bc6170c321a7a85bc5d50d3d42d635286de8373023c0dc50b38aee1b7a858c6c10dd10ec62c785b4875f0ec41d7869e9f0f022c1528f86a15f3ddc11c4fd5861a3f543ae8236a15b0c340818f690eba0502405c80b0fc21522855c6670dd142a615a86eaa14f07bc7f88f77046d429623883fea147116c3fa50a180de0764070509f8d7e163c376509d807a10dc03c909b9fae026a84cc4370909425e1c683869f071ccc7c1509583b20acc1c6831f070d3ffe15a8ffea127104c0b95091854e3eaa847c6410dbd42361a881c90301422e3a0874b03c1422632182949e3b077478e50878a4a12743c550858b5e120a841c39b07d142060848158a0ff1c5c3a54f1d85823c7283ecff7090541ee2d7807f1f6a078a83cc437013541de01b8224a0eb18341ff507383f60892838c1430eba08fa37cc6110df141be3fa872b0e121eb403b800907d141b635086de9f8b16ac26b81e31f8a050a835c4e1029141a63fa8f82a0cf12dc0935065832e04da19dc26d0675418e39886f8a0c30e941ff505f8052087a82ec4d30be60ffa82dc28d0dbd41661cd83eaa0af1afc37450438af206d280cc7dd0a91403604c8fa50e314016386807e8e3b026438e825ea0031fd43a48ff98b5e078a1d5c3ab07521a7a7fac057051a111c0584ff383961fd27f6c0771fb33de47c84fb788ba12127d6c6bf0b1e1ba27d2c70d00ed3e862bb81b68677065c056433386661a5c19d4f999f4a0faa7cbc06520193dee0438f989e4301a47f9484581ce3eb2379c06b0de5210e0e08f9684bb022c12e484181e2120a41fc45b1ef520de14f8fa0883f023420f482f811a4062416c06b1f6d1cb6082872c9053021c7ec48278382410a40fc1c11ff120760e08fec903711648004817810e4012408c06f1e4101de032807680fb019403e407980ca01e203fc06500fd06060448180846f01a411b409d810e027212fc08b04bd060e0448182830f02240c343ed80d60fb21f5c06b07d502660438098883b023420e43e980d60fa21f8c06b07e10fbe03583ee830b02240c2423b80d208ea11fc069047d08e60348238847b01a411e414980ce05220a1c067028505160338144828f019c0a3414180ce050220dc08d0835026e043809a84c3022c130480b906e20b23fdc8370ff51ee642187b88def20bc37b47d9905e1f62397c82f0e5d1fd641f8ff48de320fc37847af907e205a3cbc83f0f5d1e163cb87848eeb1e5c3ba47678f2e1d9a3f9c7f50fe51f963fa87e48fa71fd43e947cf8fea1f3a3dec7f50f79201e41388109007209c40347bb904e1eea3fec8270ff91a26422868883eb21140fa47ef908a202a3f6c84510051e563ca881e8fd71e543f747c98f2a1f223d0c7950f411f6e3f6881c8eaf1fb43ab479b90361faa3aac81b0fb51d3e40d874e8deb210437a475390821e6a37fc8410ea91a26414868883eb1d4c0fa40198dfe006237cc6f900311bde37b80188deb1bd400c46f18de20062828c0ed00ca41421b9c35103920a941b95055857209aa7b4c0691ed13e4608380671f21413e0df904e9f7b01c47de42638126098a212c095084902c604780b0848b01c41224427812a109a215c095085509260388248848f01c4123424b80e2092a135c09304d50996049826484cf024c1334269812609a2265c6a5099505660378158815f023c05740ad811e02b22f8c6a30be1134635284d0899b1a9426644c98d4a1322267c6a5099d1b5e35086d6831f02440c7418d812206320c9c09103253f260498fc8a0a71d340f050519fba01da827c089020a06640c0500d8b5e4032826c6450dbd412e3248290a0930a7c079838b05a1411e32484489fab0724034830d1fa9)) (q (ReplayFast.packedGroup 6 0x43561cd90d49da301cc038806d1bde3abe75782531da1473e3bc82d2a39b170489a86b11edd472e039806f093a14328e4c97304662422444c983121a08cc44451c7803600a43228649044d22b613f82e691370d5c49748919122226c1078213115924f62b686de91bb24f41ab88dc924b0d5c4924eb984a2093c75c51c580e201bc1be83329f3b1c3c3d48f9c8de71bcc11c51c38ada06ea8e0ca1b0a32287a8dfc1ef237b0aac11c51bb89063e967d287c2a3731e743d951b78c2a461a8dac43f23670e9c21251b1819216640ac51af8d821baa8d6c5591ebd46ae7ad8244a353151c0c351a780ce073c39451a5876a1a7a8d1c0c7018a0e9c02e8038a33f156c287519d854608fa8cdc11509fa05628cbc1ab224d433e2b58423219d46561ae8b20a23f3bec34f50af8ae216e2820c1b721ae3d460858f5e9df711bc1da84269ddb148c1d84ec386fa0cfc1c94e6580de01b40b848919cca224410788e29ccb085410888769cbf01c4123802f01c1396641987f90bb1394e3328e478d7a1ba24d3c685060d268e2e185d8933f15cc2dc499d8d820df437646818d021ff42ed867d0d0a1b347a883068d031e0c41c83070d021b324adc6dd128f06dc0da8055016124b62e1911f0c6d247e2e187f70fde18da48cc64f0b8e18da482c64901560a4a476c01f2081225e29a911c90b70d2442d887b0d6a216a43dc5430dad216e068802f048a216c428883d0692034c04a808f012618c4323866f05260a54161820910f6247c44b899d134608cc45bcecb1dba18cc771487b81a200bc122887b133e248c44c89a70466193c771487b92321b3441c876506ae22dc4768efb10f522f63fd882290b721441a48095011e024c45e885b052a19243238881125a251c1098ec30866391a42dc905117a0bcc1048e5312b61ab436683651066216c3c0919b023a0c1a729ce530c5a251a729c01d005e175c11248a7a15e01da428c851232e229a47fc7d109cd21ce47f812110e5390604a80910ada1582717c433086238ba71bc2a30fe938ae1cf8f8492830c0c34f485186b2214249dc64d0ddd23863e784b891b718fc36f489f88323bfa436c579089d21a6297850a8f0b399472f819b1c350d2601283451276467c3c2834910a30d5c44f43499dda3974068802f048a0e3442883491cb639e48cd434991a219241ad86ad012a023c048886910c221b436685c310661fe42ec84371ca60d2471548d1811e0074049802f044a0a52428ce5d01a200bc122838d011e024435186470dbe23440d98e3710a1234608e89410d5a3ce47d0856d11a2467447048d18d9e20cc3e5835711a23d0446d4e379c6e39041a88e589cbb023c0498293051e191c74f483d811e024c1708e5c8f0b0d1449d8905233e229c3c2919510b51e1672d82092336047445e82f3060e1e1441e8e62a3431b74149519f86b2465a7d0c08f01223e828cbc3631179398e35686cc9c771b0c81a4e358cc21f6c3944e2b9c5638d41868e3a9cb3023c0488e591c81246635686a9123138f62e185da9c6f024c71b8e3d0336067c7314e3d9c6e023c0498e17033238f273ac4190a9124ee49d895a9cb7023c049809123320a5272cce5b061a396473a81a31c553a4609c83128c0b181434f4e5b811e02447488e5b034638d28c9c08f003a024c01786df1d27436c14a4e5d8c860a4a71bc08f0126024471b8e93034639727ebc2951d3f007401782249d2f0c4c730ce9f0d99390604780911c823982733c6ad1fad39068c98e67033e3902730ce611d2d23861ab88e09faf0c4c3678e9f8e0e20f2499c49109761f3c41d8f04804b0094499894186b621461ab8850902f00f403c8fd7102d00964a0802d019e465c0ac8f431266034c0688025011e024483f8f39036e15b474f4eed86ae22da74fc35711a2232c47088db0a3623d404a809301221064776834d1d3d467628d835711a1466636e81b69e73023c0488f38928324cc01680cf232e05640478091036605748cc893b86ae23fa499c02d019e05648ca885b232e46740ae89332332256a499d19510b600b4067919d023a05647a18933120a023c04886ad036e15b42b9893b1282124428d8704a33b465442d919b811e02440d9492992520d7445e51998d721b5a8cbc08f0122057c0d945318d7214c436b519586ca22f2730ce61034638ea8c9c199033638728c8c2b703fe091a8c7cf79028146361589186a31719f434184e4840f0814103869ea313022c14d8728a30f07dc12343a98752127431183e0a30b17ec1f75183820e1e9a8c0c427085a15ac894517f811a11843fa517d855207447d5517b849e07bc10b51798b52162a729c431086e394a8bbc0fb050202c28bac1d5031945ce2e18f0aa2e312442a5516f8bbe45b678486cca2cf01bc8b3516b886610c470f5169a1e618e2869d0d307d1459e0398508a1c311cc374431788b243841f7430f861e1a0418b5165807a10cc04d51638a8e106a8b0c7950ee5457e0e381070301457615982e6a0cf012c833465f8c66197a8adc093057203828acc2bd0489455e08b91558b323d7a8a9c103020e383a8a8c1171ebd1e9e03387a69fd3071c0c08fe90285453e02f85ed0449453602f8038a2970b7c32480a30525452614d81f104de097a8a3c1d3022205627cfc1c11f3e051a8a2c1d505720e1a8a1c28b05df) (ReplayFast.packedGroup 6 0x14545b3517d86c20d544e0517b9a6e16b46d75179868e362a8abcb1f06b6274a8aac9c306b62c3a877c0f1237541062b99040a17f017c85f50c381ce430a85ec1db21793f160e28fc49f0f07247c3507b81e241ea7cbc0f11f2d43760789232a15b03b49114e938db23a4a7cec0f11f3942760eb9154a0f301a48be502181da078a7f4c45b22f10c5e07883169fab07748ab4377854a0dda75fc1cd215937fe1548fd48c3311cc30c499381e240824c5c6ab24690276023809c92cb072c8d44963808245ea4aac467230924fe075907891f3041c7f448df808a437246ac0eb21390976152825c907f03d441f483781e620da20fc463083d20be22f882e905b0a9c4164829807a20a2464c201248922c602f922e915f115c91248a985624882447c1d7242922360229206904f15e48f147e580ce209a379c1d7235914c61a285308a7b17ec379427784ee14f43f2864306ae2552441c4750576038243cc8791bce094475f4879849a093c6ff48758262133a409c35d06ae249a29ec2770a7a0d5c4a747e586ae0d8c45247bb8a6616f229ec35706c614f432388a48eeb203c31dc8350d9914f61ab853d011a022c3ba863d101e204c3fd87e508fa18ec49f86dd0b7118ee044808d0afa153431d827d111e163444647758b86251231dc63b132518860fb82448a7b14f432386450c4114f629e89630c920d8c457463b8b1a262a310c363115114f61b1853d0c92259487a85c3101e1fec13e88828a7b22c487a85c3101e1fec43a827d8426176a13bc77511ca235431d88f9011a021c13b88c908fa237c29e87bb08720ee41df8621119d09de13e8649113a23cc87a85c3101e09dc3fd85da8a7b20e446a86dd0a791dd631d88f904fa191c44e82cb10f114f62c685b50a2614f4295877491ab235446f88d921de233c29992558dba16f2877c089011a43ac3f1880724aa022404690eb0fc6201c31d88f904fa022c3398f0d11e5235646c8089011a495c3f188d521d6233a46ac8d90112023492b87e31dfe235435f854d0afa153c24686dd21de13242018506a4af18ec47c880708fa4956464864511ca43d447950ef811a144c29b852511fa235440ac6ab0f7b43bc77f463b8dba022404680870c8218fc47988c911ca43d440987bd0fca10e41dc83bf119e18ec46f881511b2153c77f848d11aa494e29284c8902b1b74479863f11ca43d440987bd011a021c32088c908720efc46783b9101e20d424f84c90a2614dc292877591fa47ec46a46218a66495a13ec0870116188447c86430c7e227447988e521ea20543ba827d042221e231dc089011a0ee41df88cf0a66494c264462191e6188431d88ea8c43188440688210c9e19d2929c48d093e153c46c463b8c7618a447e46218c76188447e463b81120234045925524a618ec3269251116a1ab436688330f1a23cc327863d11d61a1435e86eb06d20d4c45d463b811a022c31d88f2a4af127c8955253901e20d492986cd0d5a22d292ac089011a230c4799255101e204c40688350fca208436686750cfe1a9c355864d11aa1ba42cc857d0aa2236292ad0f511ca191c1af889ca4a7203441086750c9a49461be91ae8c43023448c90f511d61884472524f8a5e1422926c2112269492e158824aa4931fe43b152478066007c11247258e4a000c00890d2a48b0c64124524383ee0922920c0ef0de548fe3848078a47b3de403c43ed87360fb291dd08102f141261379048a1c711bc15d866e8de7438c379519d83e6467291cc6bf094a166428351298b3244a291bc05b026d48d628b848f09d1403601e900c917b177c45e8674a35b04648d652338b5e1222918c1ef055208da868c0f921a148be13f922d8bda07e4111522b893e157a914c1d7224d489e2e98038a44b0e74218841aa01b03948064ebd83aa0c7c088815902ca3d7c25291550d7e141a757ceaf04a23af2911c1c71f063e42910c60f049542c68588386988f0b9c32182ec86630254037833106563d6c34f83b5007130ce6198c2b0a2e311a619c5150a3230ca7c2c2b1048d39660448107038e3e124bec6a90b823964366496f92fa25bc28c896a92fb146c28b897ca43f47b436651bd8bf646f290ec5790375486e2ba84cea4331a3c34585109e0f19143518f06a42f0364015843d084d48562ad818ea427070407987a6a4233f3c3b89188a41f0c248a2409981ce0262906c0d7018e0baa905c1cf241313840a1510b8dbe19e417547d389ca1f4c8854eeb85560a8c7754ebd849e3af282fc01b20bd481e0d180e701354816363833ca4071a642675201885a3cb26fcc29d1bf147fe13a8f7a9bf30a8c6fc481d861a207204ec27901391bf641c86d0890f1bf424351fd83de08da8fdc6ab0d9d47e61b28864a3ef07cc7904fa385463e8a853c24f214d47d632186dea3e707040f451f181ae031c176495786ae255a8f7c6cb23db1a2441851eb8f523e9c3088fab001a050a3c1c7830eca095a422c089108947a6154900890e323ec1b28870a3cf01bc036811d02dd47963998140a3c719240558452a3b7036401591daa3c30e7c20d5183838e460a8efc13702dd47762b486dea3b7190421350e3802e001c87151d9808601e41e387530e15475e2e085d8a3930b841cb4885a39222128eac22523a7191c36f51d1868a3c5a36bc6bb06861b5a8e6c2f32399))) (q (q (ReplayFast.packedGroup 6 0x24f28c1c4e1230506260c4855ea73f1b1427b869e9d7300fc03c4de183821e9a5ebcbd71bc23ae4756539d964e0d5c5e3539b969e0d5c5f55395866a13de17f939489db13dc276869e959f0d5c5675399868e05340b8539785ea487a9c6c4a5270d2f5e9c68bd6a72b0c0401c5393857e091a9c8c67f09714e3e07890a6a71b094c1268dea9eb31b1c25483010d3d295e52b835506ba28f252bca57147d37ee3638f58866705541994bd79d9e3ae46fd472580d61c9259bcb3706ba0d545914b3797ae2cda436c0ab10d94e2e086810f0d3d4e262bb81baa3b30e748ec50cb8af2432a9c3c56d0ab94e161ab887ea7070d5c4a4538182261432648caa3046632429bfc09f036d4df6070809f20814dee256855e94d70d5c5354a5786ae295a9bcc35d184d4dde2b986dea6eb027c16f8292a6e7006c015806d00e60f8420a5371855e0baa806c25b26e109e613c900ca6e3105c31e536f8b8618da7fec46f1ff94db6356916ca6d715f42dd53698f621f029b3c54122414d962c986eea6c715dc26553618a3231729afcf33072d489e22e82a70e4d17462e89226986730cc61a535d8d5a4bc2516c35d06c628b2978c5c325e11bf637e85daa6b7123c97a4ae38a32146c57148ff91fe20c23f1c5190fc54d661dc9306a6af190422953559f86120a37ec7fd0df94d4e3358476a6a3168437447fb8ff618e2784cf090da1484614d9210a5eb1ab497a52ef8d963c267848e3ca03340643fb40a7814e487256fcadf25dd3ff604a8ffca117413c0df80f521154d3e24d82fd10554d3628a92baa69705ec2a55349826214ec26546398b8618e29a3d24904b14d162e386b10c9e4d0e11985fea68305740da533f87a24c1a99ec5a107ee142299dc46d0b494ce623791a5085943c601b84ae906b0ebc1ff47e38d5643c23bac6a90eea24623f0c7e10fc620d440386cd0cfa18e299bc0df057643242d286eea66b129c95a533388da10a2998c41707721122997cf710f494cb62368426a6571ab458353298c9a1ba2831c17b03691db617e82fb20c6049237bc1f10dee1db47e753278de21e641e3510d867e4432992c2f3062548160aa9204a63f12446345169a2d21b3256dcadb263d47b635485c723da3d52991c36315c94c8617986ad06214c7e558835f164d4c762118448a6371ab43558afea6332acc1af8b28a62f2cf42bf8b3aa62b28fc1af8a26a62703342d241b9812206e2988c0df019a0baa987c02101614c3623a86eaa617049c7b981e291b71a8c46d5309874e109a980c57726014c1e2bb81310a721342411c17b18d118ee31d882295bf0d8c1ae8adea60314ec98053058c8a3c3a340c11d0d014c0e02a80aca60304c42684a33842a084c51952ff8ba61a7a97ec215042628ea43ac57710e94bee78486ca953b083c54e52f98a72132a546c215151943e632190f8a5ef170c3908a6ea5a30ee48b6d16d13451ef628c87bc91c323843ff49bb93764b4296cc215042628b2968d2d125b126ee1ae836513753d5e2bc8f56a5df4bbc59652f585e647ba979c3bf22354bc61088f0aa5af0efc3e6d2d70f9a12e2977c35f156d4bb6595835f15692a361078a8ca5d70d9c4df52e98fda20c2973c5c10d523c2a972c2f30d621a22971c6a9160d4b8628d8b76a5bf0d744e752dd8d860fec28352db8d6a1ba24ddc36313754b664da835f13854b5e3fe89a2a5ab1aa436652d38c9a19ea8d2c3b3234931ce28b851b18e54b461b092d095b70d741b18adaa5a30d9c55652cf80ae02ba966c2c305214b2e28d89e0a5930d744e652c786ca2cb2962c35d14114b0e4e2836116494b0636086eca57f084c4d652bd991a145463f52bb877e3caa95cc3ad08d6109a95bc51714312166248921e909f213c1b2835710b1213e427835b1175203e064880ea56b1afc34f52b3819a10b279dc6c30c39153e79d854e901f063c066803508591fee40787fb13452f561ab8bd4a5630d5458b52af892202ac94a52ad86aa2c72955cb1925530d5459652a786ae2fca952c35d06ae2f325ebc35717ad4a8e1ae92a186ae2f2a94fcb1706aa2caa603c357180d4a761798306a5370f4c413529989224a5294bc4a700714a5628d86d1220b15e441987cb2209487e2e386a9243d4a4e35e85cb0c394a463e787fea51b11bc15d928ca51f1af430e528d84d600dc216528b93a20d84598528982aa1422943c1d3250b04440c752838d0e12ea940c8330d9949fe41986d0a1e743cc48c527d8106018291ac3611655282e5059234a4f7446c419527986ca281a93bc0f7018549d60118224a4e711bc33d52718d7a18c2937c3fb247149b61098680a4d748ec0bb52698052035c135526785be0a5a931d26324cb0d5c1ae8bc6a4c72c4c930c355164d455e4fc9156a4bf0f4c2f849d593aa0d8459a525d843a17c292dc36506ba28127cfc0671f3d43ce8798f54a35327a48d4525986b6270a92bcb2f248b0d844e74a01a48a0d941ae8a00a48b271c1b08b26a46b274c1b08b32a45f2c841ad89d4a44b032c064826b00660632911c6b50dd94886085813693e748841b2835713e5488658c835b139927b68dd835706ca27b28bdd17b240f16a42d78d38a377271c1ad8b1290c7218c1b288cc93f30d944fc49e986ba0d941ab89e894170d741b28a0aa35b2c6c1ad89cea35345f48aa51858a36) (ReplayFast.packedGroup 6 0x7340a14e318ada41b2705c6bf0dd21664403c46d08491ff62e187fd100e4fa42ed4e098b324e326fbc29d24810cee846833b04b937d607b902c80331eb400c4def8356063a6f6c0651f2926367ad82488efb03dc16984850f921df24c1c03f020a06640768183278a01e2464c8c907fe20d401b8323049126060e784d7276125ce232908292d7116426c908292a7117c1cf83e8929b04140df8182929316ac0e29020926f04444474925839e41aa487c39b11d312dc1e248c1867e4712451c5692455222e0e193f0910b03bc03b487f81da1f9401f923c8d771c3c03c468592ae23ea21ec43d11a50c2e18586038c062494460460386ba0d5445c44998206126427344e988ce07bc7cc43e58aee43fa185c3e511ba0c2c35f80d501b21694424868b0ada1b7c1ab86850c92190c495847d12a50f9635d88dd06161af435f860307ca1a2c34a84e9109215b49c386df082e476c1ab894912a643cc4a6484986ae0d9442b44e98d4e1af436086cf10761fcc418838909d20da437185b101ea22143c382f306220c4c9c182331092070403f870f0e9e0d940f0484980e601b470485fb1c151a161b188a289d303540138f5f00de39dc35386bd0d821b3c41d87f310661f2c1c484e90b6203d421e83571292240443f892f046644cc091807100da37d474d807903323f72301c6bd11ba1464424898289d301bc036839309d214e40b844e980e201bc0b583571dce3a3c77c830d12010f9618588dd0d761afc1f286030d7a4e0c35386c10a321b3c41984e1039e15f434284e911361a2c34a80d5004e15a42ae855f0dbe06340989217099d13a61ab84e8911315dc09892f88d0b1f2c28c91330d0a22161ab89008d0b0e24039807123ce4e141198def1dc9180e36086bd0d4e260c48682f310921b3c419883910621f2c40187870d0a25ac4868983039e15f4444831106d21bbc32686030bfe119434183a309760fa479193b08d0b1a1498391f8909301cc036851312de1054342c3b907aa25f44c044e9926a15fc49b443d86ae24d21f2c30b0d761afc35386bd0d820f9448682f31112398418a43e58d821af42be830b11ba1aec35385190b0615fc2c0843d122e263417991fb1cce20c43c3831509d2123c26d83e512e513a61c482a90fa213a434483a307d61ea43c8835706e910f646e86bb0a320c2c353843d0d9e20c43c387d109d21a1417983150bee4bd2342c6a70a321b0436788310d0a1a242e3891a8d0b1b0417a8900887b23742c0857f0b061b0435e857d00e601c4037848f09b63a0421e83e5110910f6039806f00e23a04360890f0466222a1f2c07300de01b46e780711d021af4345869501b2035c031802b0ad2157436f91db0cde109c934842f087a110c8e38e851dd63a2c7188e7d008603c48ff430b8d7e234c46e830b0d7615f428c86a70d9e20e441888030f0e0f949f986c111661af447486a7062a0c3c34283690dde19342ff43e58d4e1af447486c1116615f42708ea90a321b3c41887871072200c1f28369117217d617c831087cb1bbc326860286171aec46e86bf11a61464353807300e24fcc1858ee523f614e441888cd0fa2123c272430b91ba1afc35d93f30d8222cc35e88e911a61464353807100da1b3c41887870fa2212427383e51bea1b843728df71bda17d4185868890931a1c26e831487cb1a9c35d88dd0d7e234c28c86bd11d21b0445986cf10621f441f2884900c6139c09e93ef27ea23329f7c6bf11a61aec46e85190d7a23a49f980d901aa01c429c8ee70b4a448c1dc93eea7eb1464419883110761f2c3f98f2b0b62010c07680790e121bc417d85c90d114fce36088b30d7a23a4754c23310ed39c62f990d491ff23fc8fd46bb8d761ad447d4def80e601b40388def02d639c4754812102464fc607681e10da73ed403c46bb92ae1afc36986bb01aa01b41a2926a92870d5c4a153ef87aa25f44714fb98a363ee29f6c6bf00e601bc25293eca39714948e553ed8b32144231dc63b0ce94fae270881ea7d318e4104825b05214f9e32392030be14f963868078a7c7175c318499589a625bc4bb851513293a2621486411d114d2630d93929f3b11647ce437783920dda865c0ab219547ae2bb9348a21f1914887517d86ba45f204ec0e90139237e07388de831715b40c551238ad2448a776c56f1dd91bee03386fa889b019c8f5444b889a1b742254f998bf63e648de53e183824ec29efc04300f1207e7ce8611103e005400290d2a7bb014c7a453db85be0b6407053cf8ace4f3a336c6bd0cda1baa9ecc5950b7144063339100a7af108c2ae53d587264f4e1c0837f01c14f4629a85b6a79f16342dc53cd82aa14bc0ba53cb852e0a5416c826aa4cf027c9334451811e025422853c981f202c29e3c02502ed4f163a0870aa787127c2518f5e876f129c1db5037825240da9e0cb4f1fa22da29dfc295052e0b6c13553bd86aa2aaa1e7c3cf0942133a9dbc095276d4dee1ab8bc88317062c9bd53bb81be4eea7bec0db1ef94eee06682e6927f012449f53b983aa3d7a873c03321cd4ede1d38038959f0d8c56753b596e60d5c60553b3951608cc63353b18206050a9d7c2e1052d4eb607681e0a7570b84148905507294ea6319825ea74f0ecc21253a580de076408a929702b13d162bb8f44866b0cd40b2833ca7470af412353a18d46)) (q (ReplayFast.packedGroup 6 0x5e41a3806f0d461a34345868f10120e544d88a1b0a0e2884799902520220ad479d86309443165c7af4a1b8a02286a4d8c6db0d161a3c9ed8f5f0b2e15742358506901308248a381d30d420d1c03785130d161a3c1c688090a0e286c87089b094371a8c90389ae93631b64933915b052126be5198a9d15e120268a3811121390c4e4ee88090a2650dc1fe89af0626503409089b110e6084ca0849b18d42169c28d8873042626ca189c6a102420c4c28d835713f90c4e090851314360c4ca0689b094371a84a068a228627144c08e817102a60bcc3508179068e0e240128123024201bc09c86a30d1a1a2c34786ad1cc20c4c18a8369045608cc1ca940d1116288411083fb1e76503c9ed49af93ba20241fe8121096e26bc6318a1b0d5a084c8b749dd823a144ca1b8179067e05c40aa83fd0d42277428d835d1871277608e8513286e05e419f817102aa277239cc7391525277636d85130b7a5062404c3fd0242144c08e943702e205e436d8809228e4d044ee4ae9850e0882445cca51a4a222c6a24809823a144c0908171029e202250ac0791f6a07aa4f3c2510a79202636d86a1202620249f7909d240e0d5c5ce4809a596279a1fec513023a50dc0b8817907fa202450a86a506ae2e5a50ac6a502aa4de2404c6a51696055457e43fd8a260474a1b817902e250d41fe880900de04e434586a10d4a1a3c1848347004a28545a58b5902a6141c35686cd10621e1c62d83950d4a1a8c5a88a430d16168437593db28662ba262dc6a50d422d64356836906260be45894a15942a1a8435292a695d31a8c23a93db04422b9e2d78d24942b0bcc289811d286e05c41fe81390d5a1b3441c88310e061e1c18a831306d22852546ca8d0d461a945738a2e951b1a8c3528a8c942b0c240bc81710db61a2c352868f06ca0d8c50a8507228e4d045074a158d4205e41848347072a08ac0b8802500de076c50a8baf0d4a43ec517823315d12ebe35186a10c612856161868d0d161a9430e864d08ea0ad433b8675204a2852404c06f02721a3434586a10d4a1a3c4b88c6b18b62d3c0a981550a0e0d1c5d782f30d5a398418a831304564ecc1b48f3b072a11d463343fda86a144c08e943702e201bc09c81790d461a8435283e318ba50ec0a98155068e00949038c6b18ca2d3c5d786ad05e620241fe8e6106260da41ca8c67a7b64c8a404cc672766170430083150e0f1c1c404543b8d4a481c62d4c5d8a260474a1b817102f21b6c35186a503b6140462e943b228e05649a09247141e34940cc8d16a8771a945a59379867e4de2a1cc0ed00f150dea1b84b72872144c36d868b0d1e102c2088d850b7a05842d78d090a1a4f840e08b5d0e6e04843a68ef8a873104469854378a261a2c347943718ba50e4696816108161432a1cd435286e16bca184c5d8d461a945438c5d04262d2aa1bd435286e102c208943902c236146c385af08b2147484187a30fa950e6289868b0d4a1a3c28685af18b550de3518d2d1a4a05840298cfb044a019c08181ed03f234a4045840b1a661044698804b12d60e6c00c54358a265032573c21315cd50ce1088ab0a8631a8c3528c651516084c5a7542fa7b60e52a16c6db0b693dbe7b785d8a8570aac14e8d80a85307bca13c29d04715096811807ca8471e8c3cc5421887e0f82439c6a30d4221cc512541f88b20fa2a0ec4031961506e2018d84a8330d7461a541781e24f7a476c42f11d9318e3508c6294371a8c50d8b5e98c72d9c35086a518c6048450e54158b4242aa4c3c96f130d287e07081d727dd284e0a9817090e71a8c3528a130a36287a0dcc11d0db61a8435281b910e625e2a09c68b0d1e01bc039850c9437048450d5411949204844d8540f88ea141a812c6db2049503636d85bc921f012c4874a198d4a28645ae812118b5502e26c84d71b4d50261fd8f3aa6871ac49a151698b8e193c8b4540788622462a02c2c30ff942ce35290b287670ecc2ab842ca237446c88443278d3e18747ad82bd064e0912a01c57507b61322a00c6bf0b461bb22fac2330be9373e032806700d6373a9ffc1c7037e372a9fec06501de0a6c3934e7983ee39e29fdc49d27f31b1c0aa850ca3bb1a948ee530b8206070498551b9873a10748dc83c6a793013c9e453e995a22aac1098a2aa03312442e183bf0bb2106480c4e9580ba132273ac4971ce938e69f48e951c714fde33b90e2a7eb042c087855ea7e715dc2675253893a494a9f7c6db03694fa60d18e388a7b119c29e53c5838603d439553b18cde11d4376538d857609aa9c1d3d30dd938fe2ba84d0833f067c68a81a31981067e0cf8199198538e671f81991c713a560cf8e94a5f32a945288215147549061078211170941b6020906ca457010403c5217820e050a85ac56f216947fe0838182a3f3081c13251e788da156c8d951db88da46ca8e7c1c127e1471e0ff90289eff0a7c7bf50ff8c121a7a836c25300ed41ae3a781e8a0770aa43fa502d89b2147280dc39f08be0faa7fcc03d00f11b4e36981e895af0d5c56b4fdd8e821d2a7ccc1c1203605023d0c7a10e3d3be607a8ff89dd7491c0ac4ee583fe0adc1224ea988d60eb41ff4e9b874e4cb2747c64305211be618a8e6700ce1be2745c2bf04953a160aa81769d0303bc8e780769cfb15fc2d8422780be40ec1134e7788ae1212733c311062a) (q (ReplayFast.packedGroup 6 0x357a443c6ff00820194352824f03de08645098d9b077e0eec44386f49427482c8de8da31b6610c42368dac82eb284c2dc80750d46491c08082e11a9a010450c8309029a05d468791790282184438780f100f145e618480bd016a07348538d97063a358250cc6a122f1284e2dc8075004e00b4345868f0a262864509814f0e0e405250cc5b905c2144c36d85bd14314e6607884891fee01e250cc07514314de66a18ce918f30c4c0124a198a261a8c92386a126f20c4c9cc8d428b731a8c9238027005a00cc36d82db05c216e433b840b0c4e104c208824718f2405422a93eb09d2056c0a78111206234b49f78d431b1633a42d7831314314fae351924702021b6c34586a10d1e0d1c0b38161061240c428693231b4a343c6d88d611a6e17ec15580f5038223ac37d5323a6f20c4c67e84d91a910c4e35086a506264c8c28a851916b14c8e18986a1264650c2189c6a30d420c4ca188517191a084c55143138d461a8435285150a320c4a9bcc6a3004a067c6708cdf0b5e1ce263cc6a3248e1a2c34886a10d1e052c274834702ce4de419e44e98d161a3c28686a31a8636146c78d8b1a0a361c6ab839b09b217ec2748b61042631e29d9c4d909aa34429bcc1d5023527766858da519de502c01245b999460b8450f830905c6040433885b90212042c64f8ca1038e050439e87c913b9287e35083471959277609489dd01ea122c2d78cb702d632b24eec035003e1a8c352842f07c202bc6588437193516e665180f50d46491c65282e105c6007c01a8027005a1a9416d86710b7219dc65d845d13ba1f04242842f07c232c42188437196a326c2368a1f015d277665d8c9d006a009c01686910d1e09b43b5871711be326c1408ca9054e07c412f8633196a11b478f80e10ab6052c08d45b9993a328c07a86db0b7232e441f85ad0f861f1439b874f038a04040f1819913ba347465681111a0a05cc90584091b0d277635192470d420d1c184814d0fca33f464f943102da04844ee8d0f2647145c5be4fc39f86121269ac433034634d297fd191231a0a52749c03700463a4a97dc0f124564f7c6a3465f854e197a965c7a7089a4a9e00a83e8a50b116c9f54a75822e06322a9ca3f25b229d221dc43b0aa6476a462c35506ae23124bfc5732061234632188d092e30344062808f01260bb4149496d92da145c28d897e92db25b428c89708977123c28b84baa4d319142ba83db08a149761ea9252a113023c0499088a40719bc3745119854a1bea715c45f1c5542760cd81e2a0ef3e9c1f547838f060c1a808c037006a0c0a79dc57507b6480c8874e618d7a4bfa6b5c295052e49a480b4c6b938609f44d64c67a5f6268a631c6491e1d3176098914098b7191c88c43df8c8e0f7c92e4c39852a2bc607d80ae95d3173c10d910e953b166482b4a338d462ba2510cd77080635e250dc3bf134527760128d0f27c234da4bec97d16b126c636c8093011e0a4c428497d877e2d22445cd0b1a1203c486a4809805e024c00e808f1d2621420cfc6a10d4a067c5a5470787ee14321fec0ef00f108ee0f7824f04750c4e63682131521009628986db0b7a0c4c1fe8513023a50dc0b886a1004a05540cfd18516b90096289811d286e05c401286a102f20d1c1fe8313033e202435284b700de1b6c351888b283a1c1c4d881bb27de45040528a4916ba074c12983f707ea4f6c1f08d7691170ff418984b71116146c58186ad0d462dd48b68b789117144c3508313286e04740bc834707fa067c4048b7d14a2277412782530b5e34ac69382e105b2092c5c885f30b5e03c423d8d332456408c1f748098d461a84404851b170a29441088ac090131a8c2cbca4916ea084455b419f86260ff425b811d0a2650dc0b886a30d42165c0cf8221194a34946a3803f01da503420180791a921c242d784590f462df45ba897d07dd165e28986db0d4205548c285bd16b9067e28986db0b7a144c08e943702e21a840bc831307fa12dc35188091116067c5be8b7516061ab48b7419f832e144c08e8171004a1a840bc8347096e01bc345868f0a3646140a985071436067c942859727b63af41ca4a1b8d4229440cb86a313ba28846a38faf00ae08946bb81f7143528863508a51032e1a8c02c81a51a4a3ebc1128d2b03ee094469349dd8b5e328a445c4b70d42222c4e6851b13ad222e01286a1068e047436d86a30d4a06ec9f79141013e02948a3888b007e32c4652907707c12026350811d0a2650dc0bc834707120ff425b81710db6507401f8707032e20240dd47078626144c08e943702e20ff435089b116062df435686a316ea0f8c0128179068e01bc09c8a192822054c1fb83fb27b62ddc1ca82330b820da43008707061d26c635092070a024612404c6a30d4a4fbc8a080a51442451a189c3fd096e144c08e943702e205e436d86a30d421a94090812313ba0d1c0128389062606ec9f79147281a20244d89141013e02944458a218a0228841d283e094431a8c6a38da11a6232c41438225038a35dc0fb9051143709446ad488b80de144c351868b0d1e141c4458d471a6232c46cd8fe3050e08940768d6b072a35dc0fb829b1e3a356c4f38da291170e2435186a507c200dc1128ebd111526c63518221194a34946a380ed080616bc6a481eb0e9e3e72404c51302e24fbc8a381d302221b6c0dd80250d42) (ReplayFast.packedGroup 6 0x6ac184826d03e21dcc6978cfb0cbe34523b9c81700ea1a84170821702960a041a38cd71a6a05c43528145199206ac0cb83090ee6341c68f8d97111716bc8564773829607c440b80750d420b8410b81710d4a051466481ab068e0c2413687731a1e348c32fc65f1f211dce0a581f1102e01d40b886a5028a33240d5826d1f6e33e412e87730f92222a7dbc1c3102e01d435082e1042e05c435281451992065c1a3830902961b6c2d790210e9a1cdc8bc81469a6b0c240ae832119be33946758ce301da0a948534cd785c21a8410b83470612205c140814b00ea1b6c08e817106424a1469b8d6f1ac203b415190a69987022c88c4cbf88ba4e6232fc7350ed609721c3cd051a3a35a434586910ce20e1c18483391f2201c4807873b2202115485587db1b1e11b432f8d88842f34b4076814b102e0a046b481f100ca085c1278d570cee01c46c7845d197e1c249154cbf854e022c13687690fea097c0de81c50c6605d46c6846d1b11085e69680ed0296205c1408d6903e201040a282e304da01dc38587130dfe1f2410b8cc3197e065c66b81ab1a3a06fc1ae905099af0c146744cc3885e19c433b8fb71b1d32fe36d868f0ce23a740578d850046335c5328d88902f052c02082e101e201e43848733102e333435083471a6a0c2465e93eb02ca330c3f28cbea7d734d465e86db19aa4a1601291798b7a0c4a69ac6a1068e0c2436d816b02ba335465f85bd27d6330a40bc0f10296010403c870b0e2e01d41368817217610bc219917905c209b4414819701e2052c02080790e161c5c85d88170e121ccc0a286db0d421a941a383091a6a4a1409b816b02ba01742de8d311b3e34249f5c3130382051a942c26d1052065c0788817086610bc0a5804100f21c2c38b90bb028a1b6c3478ced250a33c269ac197085e1b6c34781a31a6a34c4942c3a719ad45e635186a51b0a36241d383e100ba10340bc4ff189b200927eccf8d0e123fc27ebcffb10353a4e02f83e09bff039440b4cd7884e4cb421580dd031a157a664c055026d292e02c86a30d4a292a660c43114ca18cc476c7c10f6210720a5c2db05c2052c07680e51a4a3f04661414b82960514352826d11da37fc6608d31199e20a40cb81a3246e33b2660c27f1d261b6c35186a50c8609b402f83e1085e113c660881719853306351805f044a07dc01486a504fe3a4c1f0842f028a09b43388cc9246e205c65e803f00f21c4c3e4883f090a3f5c66b80bf19823c7c2a2898299931a8c3528e9307c210bc36d86a105c209b40cb81b7105233246638fd70f861d6c666867708060d1c66c8cd1061220b27ebc671107e121466b8e7788aa075c0ba4dff8d4a34946a38cc51052065c0d18ce11b67017409b48ed82961a8c35282871a8e01644768a4b874e5082476c14b050e351c02c82811a7e022c6928065028a1a943388d4b08ae292c03c8005007e338409b81ab032e345c7c381bf1a8a23b43a3872b03060a9c2a38d510dce353a476c45711d9292e22b871311db1f2486e840d1a99052e16d82e104da19c41dc804311da052c14380790e1a1c4c3e18a4b19a729946a54a4b850e01e4384873f050234fc0a286a50ce21f2441f8d4f08da292c214842f104e02a42428137111e11746708d171aa2413c37383511a89292e2a2855b1a2e06fc352807913061c243878ce10e7e1d3c02a8137032e3be40c18d4d020e057c67e414b84da0b8416d88ed00860ee40a286db0d4a190c33884530296331413f8e9300f21c4c3e4883f19ae292c23a8a6519a610942a2855b198206dc0df8983246e32f2532c4311ced292e66c845d265a12142188cd2829709b4021814a94271c2c38b90ba91db010c6928fc11986052e0a590ba910f336c46f8cbe8b73292c1ab8a6482eb1a8c1718643202a405c0478fd682974f9438c41458d461a841708671248e16e40a58109021605d41a3816b061205146a68cfd1a2e34947c8873d0c221f2438780ed0d461a942d792fb11da122a0a2c5b901e20b843508175068e0c240a5816b021216e408086db110e48ac38487130e661f242de8313028a33ec445c6710cee344c22e90dc910f0b843508175068e0c240a5816b021604242dc8d231a1e3f6491541758b7203c40a581090b721a8c9238d4302ea009c016901500ea221c0bb417582960424682810b1a3a1a8c9238d430b7201d401986db0d1e0b6c0ba81dd1b1a157c69680ed02ee284c6c293df11161c240f787331aae3e441848fbc942703b420092851b0d222e2dc814b02121a8c9238d430216347469680ed1a0a0224020806502024f7c38487330de2482c1ce8d871e4e36220bacd050d161a4419b8d83048a355c12781ef1bfd052e16d803302ea1a44347814b0236075434582e10d4216e403a816f068e0cf4313824682eb05d42dc86a3248e00cc16d888b029a059408882451a5a4fbc68e8d4319d2355c0cc824f060a26a2445c1010d46491c2dc8175004e00b480a80f108aa00d400f86a50ce2222c6708cfd007e101c03c8d490e121c4c39987c9241612146a7842f08da0f846a584311a8d222e2dc8175004e00b480a80f1110f16e40208455020200d400f80330d461a9416d826d0ce2101c03c87090e161c4c3998f8d0f92121421783e10cee189c12388871a26342c67f85fb1115221e4438d5d1ab6482c2188d6308da))))) (q (q (q (ReplayFast.packedGroup 6 0xb840a883471a5905460a8806d028a1a2c34882db02da058466f8d3719f6221c01284d909ae0cf46998d3903ba05d216dc1451a5905d623881748503353467e8d491fe2338210bc46d089105460a281671a5905160a581450d421a94170867102a20c241a38a1f042e01440ad813702d234140cb8a19038203d42d78ef90ea21f2427484890916361c22b842f2572362210bc2e10d420544184834719d209b410b8ccd11be1c6c3a781a30296287c36d86a30ce20a046828163143216f401293791df2134c0de8eea8503237c38f87c90e361d3c0d180e70d420d1c0e08ef9143210242078d871b0a116484c421785c21a840a88309068e33a40a58a1f0db60a1c6a1903118f2104c50c415182960b84136821700e20cec32f8a1f193e03d40e0815102de327418e90df02061f946578c9b0e6a0a04143876b195232940f88cc304ba115422d8ca102ea075c65c415185c2052c32f833b193e287c0a8821700e20514345869105c60b6c321816b066e0e1c30a92ff048e1ce401b84550a5e0ffa1c3c68b0d220cec170814b0cbe287c0a8816b066e327c10b8071028a0b8c3218cb308b21ce497f8243070e016c86d4387842e190c1c34739838203d4352808f050233240d58ca9032e328404581071f221bec39b82a70e9a32ec0f18f1d0b5a32e232fc41302a10e1e7df8294867705440a58163090d067e6588a4b1969054636d85bd033e054410b833b02b6362c041871d26f10cee36d85bd033e054410b81450d161a4435282e305b60b840b98051026e1c74844833b050206ac1c38337143235a468e8d830b5e0d445ce438782e606ac33b840b0cbe07741c3465f9a0a361c6b48d1d1b1a363c07a846501160a9c8c1433b8c8608a631392fe82a305440bb419f842e052c0a286db0d461a2c350868f05c2190c1a38321063a08a464f8cb702e232bc73c8ca506764bfc2de8615062616bc2868739033d0cee352826d0502332465481ab03e2197c650422982ce085c17086a1068e0c843b98cdb03820c746758cf300e20514345868f05c6190c43984d30a1614340a384710e6a1cdc0ba876b0e821d340eb8ef919ba066c0838cbd0502013c1148ce503da0cea3b9c1670d420b8410b8347063a0c84038826d0ce2221c68787731b2e070408187e505020a1c39a873d1ade35343b587c903e2097469180f5107e330c73b8dae910f059c17086a1068e0c8401284d310e71b6c2de80830e3a102c991433988e60ce238ec6a320710ce69a4861b006e0ffa10bc14b042e329c19c8d611aae059c0b08ce319fe009426c840b1ab90ce60b68d56842f052c10b833902a2121e0b28cac82a301bc170814b143e05440ba845504da19c465b940d01ea16bc2448cad0f82057438b8c9d11be31e464d828719490ce610b815b02c233a410b82e102b6058ca06816102960b6c6c586db058609b463c8d431f8209fc0dd8ccd1ad2039c0d188df008a1c7443987190eb63da49a38e3c842f09b410b888b0672121c0b68d0521be05a40b68ce8890f05b466643399116121c10b814505c209b43388339174e221c6688d0b21be33ba443c0f509d21f0c3e087370e2e221c66bc1c109b2051a5d3c6a502ce014409b8197199a34146c381c10b5e000486143398d161a4450c877302ce0ce2445c487042e052c345869105c209b43388a1f193e32cc64d83390382039c86f8c9d02d632dc26c81470e7a1f24274c4592465121e10b8069029609b433884e90816327c64d81c1010e039c86f8c9d02d632dc2d7867719760aac22e8487086e50723b9ccd51a1e437c67944e982961b6c345869105c2190c1368339143e333468290df19d205a46c59031080a114c6c285af086e2e9a114c073011e1b6c0278167080a00e49f783ad0892434210bc2870502052c33b821709d21dcc1148ca489d319dc143814b0d161a441708339143e189c2098411081613a23b9c217050219dc678828702961dcc114c411081608a23b9c6db193e32a4445808b01ea11740b58f9f22f232da114ccf10db61a2c34790310ee6222c209850d264608a2445cc9f195232740e0808b01ea117440bc1030df508a60348d6f1b4a343c045882d08b203d40e082288ee7059c0b58414842f19dc143814b0db61a2c3478cbb0c4e102c2098411206214346d884e902ce4c8a0a5c1450d420b840a588170502085c1a383090ee60c7418f888b01da19dc66b90a719e30a8c1558d7099af03b40328d5319fe335c6b2808b038218449134cd78d4a33fc3f28f9119c634640d58cc89117085c17086a1068e1dcc18e8309102e0a040a58d291a4e0a8c9c74773842e1a84170877302ca335c67d816b19be040c69781cd11160d1c184867701e234ec22e8cc299af222c04582170ee605940a5804100ca03b466b8d0703860a9433b8d1308ba4f947d54cd781da052c44581f1042e1dcc0b5881704da070466b8ceb054a022c032867719ee11743918fab0ed61c3412f93df0c6633b45258cf099af03b40a582e10d42085c1a38309008248f43f2488b85c21a8410b83470ee605940b58309102e0a040a580411a02339469487e501da48f23b9c2e10d42085c1a38309102e0a040a58075028a1a9466b8d3502e233240cb81ab0ee6346c6808d6f111634a23b9c81700ea1a84170821702960a041a38cd71a6a05c435281451992) (ReplayFast.packedGroup 6 0x387406e80db197a46dc70982531c32386c9f58e29055a4e547108615048e46444648e1709a61dcc0458e2708d23e7a9f5c0dd01b619dc307866ea72b06f41568467272a138471381d71c1e454c9f2c0890df54e562268f9f01160fc60088e1707e217cc8c851b79b6a03b406d81f7236e461c71085f30c1e38a423390d5229e387a9c7cee50116385a9bcc27f05d54a1618482449cc31854710413b83fe385c04581f71c26383494282bd09c2389c0ee81ed0be632f49bc8e610276388a730c0cd04020ecc73053799c26383426c8e2509c2389c0f6802f005203842368e2302764d1e6788db482770e7c03580412006264c3d2813b0de94c8e30781ff1c2e07dc70984d3006e00bc01492771c4213847138f1d158a03fa942c1ff1c2e07dc70984d3006e00bc01482a71c5248cc78e8e2709c2388430d927788e60ffa919c2a71c520a6c70c860f1589489e0ec8158a3ef3b9470b51c788da389a8c4c2b1231a092c6b88e12a2c3115c1ce841ca24f17cc893514d871607a2893c2b71c2e022c1588e19057e38a4033829901ee11743398e34a2331f6c33050df839a019c18690711f563ecc3ad8013047d41c6006800f20e142fe15e89371c2942b63399276a1330e2c3fa87490e521e4c184832106e6383470786fb275a040477550898382070c706832d865a3872836c1f10546093c11c461781fa36d402080e3019232f4060845708b2116c22e8e231c42389c71485011d52185c30d83091ae2385411b8f779eee01da562c0fd1b6a384407180cb20da38545629089048d2b1607180fd1b6a38448368e1501962b147109099048d2b1670880fd1b6a0704045806501c6207c270922b1c4e1c2438687f51d6e0a9c5628e1ca133038c07e8db51c2241b470a8201040600dc0e080cd197a0ffc27584d30ee638949158e270b5e1c243f3858aa11332f422b845908b6388c7108e270ee63aa2836c08b03820a8c127884323d2116c22e8e1d158a389a81cc4d31c2214bc71281710b5e1404713845b038a162a804c4d309c2348a7f8c1c51c213f9604280fe9f8314047134f1388b63c4a7dbd0971c353e9603680fd01c13e6e70880830612019403a80e302f20c8419f831f1c2a387415481c30fea429c04580031c26385c9cc827f0ce20ba2775c19703193af670880e3019a032470f916b27be1c2438987970f9222bc24185450b4e16b42d28e269d77070c14f87f49d6f022c1528faa8107020c75b8e3982ca386a041c16102aa01bc22c845708ba38847118e29012a0eb47548e390d8a186c04193949d6f055422a8cbd02f20c9418d845908ba38847148eb58c1a20d273cc2371cef3ddc03f4e39812a116c22e8e271c52021478e4d71849e386c1908e149adf0eac8a64d3b80e232f483680771c2600ec0fb804300720eac70f4d2f839a386c1908e0c8ca7194c69d8e188cb719cc562465381ea0e7c22b806d01fa10448b58d2f1c4e194c0e181c1037e38747068e0f02c602447128f1d210a38a43e18fa712a60fac26985fb228e0cb470a46539a5e389c208916b1c3e03f407a839f00d6115c046865b07d61e947d387b10f863eac20e908514ca0a6471286710ca605b41768e290dce0e4a32dc41122d603f467b80f5073e01ac22b808d0b5e42143e087bf0f8a1ec43fa874f083a0a640f4865b07123f947144d2f882245ac07a84570b5a120c69787c29a7734ec0e0895b1c1934ee69a806b011a115c07a87f50f7e33c407a84571c4a4214208916a9a6b0a6414d829d0542385c70a91c71c5134be7d3895309c2135470681631c4934a670c825301ee0a84339919105a609bc70b427184e21222693c38d1c35348e0ac8e0c9a3f1174714481984de093416947af926e38540fb80f70f5e1efc40c8fa70fb6119c035848904e217cc8c891871c2e0af48c48e1d039a38341248cc38642386a138c4671036400c1f782711c46160c6618e269a370a9c12f91610cb9346618e8e1a9a2b3e447074d13873e0e7471084051c3d341e04591f69a030c2467cce17228a383a49bc5fb08ce03dc33989e71b6a386c0b68e251c2213a43e18fa707d60fbc1cc839f04e213547118e2708da24dc2134cf79c4a33c60b68e1a93cf03dc15589e699d7384407f81c31e3a3872453c003001e229a30bc1592336044c30b4ce5a012383266ec55b1ebd24de0e081bf1c1a383c90e893699b732f436f4cc388b2330c40c87af1f4e1efc1f58df5073210bc9964cc3854219cc22c86609943383c0df8e108c7b2e9c70d4271873e388c1cd8e1f00220e64150867301ee1164035872b0e52030c3e487950ee210bc138865d0be617ec70a863d1c4e476c2ab90bf1c2645243dbd1911c2d18f6339883f1c2109c61cf839b0746005c00880f708b201ac21c87b70fde18f41388f9b06aa484263cc38b1c392e9e70881bf038a070c7078e271c3a451c2808ebc958b1b9c7144a1981da38424adc1611c351816305860491bf027c0dd488b89960f9489348878c82256a439d1010cf51f96620851b18591e1619d835906be2c3a279ce390f0913ae27984eb0d3d1dce27c84ff1eb51ce62e086008cbf0d5c563438799560e2c65741898ada062219dc35d06c60d5c56242db8af211220bac4370862388a0a8c1511d6a0a7c75b415185360a9475d414b81e23e9453241458296051465181450d42)) (q (ReplayFast.packedGroup 6 0x1c241f5800900f93e667f8837708ce01ac153808b0e4e1fd439586110e121eb47cc8fd70bf638548c6924b1c260c2402080772312383427092a712493f5e04582a708ce01ac1bb872b0f5a1fd47e2c7091fad3e6603583770e561eb43fa87090be63f5a7bcc2b105d60bb422c846d0f22388c80187ab0fb63de470b82a70cc718cc3314f7984fe07fc14193ca9ae30a9c9d447918be61e4470a82b124960bb417592ff0c8e18c41a08e1a8f2317cc2fd8e2908ea055e15a866e82a711341f440cf8c2a385205dc37702ae38840678e150176116c71381db03ba075c7068e1d1c1e0c340a98db51f22122e308870f0d89054e0ab8e211ae2033c70a80bb08b6389c0ee8e1d03b638341868e1103ae454c0ab8e2108ae388c1bb85af21823e6439e90490f9219c4245842f257102ee1bb8e11017638740ec81d503ba383470791531c4e054c712819d1f89054e3c8934681770ddc0a987911b6a02ec70880cf1c2a01a40de82a90e4e1d3c7bc8e0d03b6389c2d68f130ce207a4824c0c901b60e241c582ed1c313de60678e1500d20ddc05d81bd05523eac3ad830d047e004c37d40bb86ee055c71080cf1c2a022405d8e0f03a607540eb8e0d1c3a389c86f84d71ae31024712479186ee033c70a87910112000c0068e0f03a607547068e1d247a43023c8ce1106ee055c71080cf1c2a1e44714860d0806387c6b882a905460a7470e8e171c3207749fb8e2727be05d42d6907c9ae3055c71084031c3e0ddc0678e1500d206f468acfab11931c349ef479186ee055c71080cf1c2a01a40de82ab1f561c34362d3df0d890dde07a8e1082a7055c7108153081636d20a9c377019e3854154823504623874464815286ef055c71083770d8b100c70f4377819e385403481bd00864f7c362870904661ccc3fa8089001a383c0a081d31c19055e0678e1500d206f422c81571c1a07640e981db1c3a383c7138e11055202242d680f51f561c9c3fa8fa70f221efc68a8db51e26120c3388d7109aa38947bc8e29209217cc2068e1f008605d46f690e304660dda824c3eb0736103470f4f799a2a36d40678e1500d2055c7068e1101ea11640e98e0f011206f40ec8e1d05523eac3868fa70bf6398603c800907d535c60678e1502ae38340ec8e1d055206f40e98e0f0112384407a81db1c4e01a422c87270f36162e2d6858a9a2b11640ab8e0d03a6383c04481bd019e38540348e1101ea076470e82a90e4e1e6c0ed8e270826389426a8fe882af11640678e15037a384407a815709c2389c0ee81d71c3a383c8a982a9061a4f920abce1108b203d440f8db519ee38440de80f50b5e055c2c8c7370e9a3be41b081e882af033c70a8cd702ae1642678c95b1b692976186923091933de403f46c5819e385403481bd1f2a022470781d303aa1b12421c20704d51b166728e1c8b230c3470e41df81e638420abc1bd03b207540ee8e0d22a64824713415383b2075468a8e0c819f077c0678db51986054a067c0cf03be3844076806503b6389c0ec8e1d119206f403b870d02ae3b9470b845b1d6d055e66181de819f077c06d80d5019e32f402080431c26387c0fb8247048a1b1419581571add077e0ef85908f27346470e47358c2a091a2c8ce0d0b2238420efccf103bd16466da88c901da1644714940f03ee07fc7098e17008201dc38487110e661dec39a8e1d20924faa39ac1bd03aa4c8c8a981428b2336d422e8591008246dc70945919192210c07681bd0b2201dc006918e8b23019446481bd01da210c7f68f951c1e0ab40ea8e1c83bf102c0b98e251c1a054c1848e111192388426c8cd70e6a1cec3a087931ae238840a9831d0612384446481d722a6077c0ff9191281e17cc9ca8e2883bf075c7078e1d1c2e0d441b9908d14ba077c2c88a6082a738444648ee51c2e054c0ee81d71c3a383c0d98351033a26aa0a9c8c91dca102c71081531c1a386c0b68e2509b238446b8ce27249e16ac2dd8a9282a7385c0ec81d303b6054c0b18e1d1c1e389c712835109aa2972464cd711c1a256c4644d719cc235c44644e619192102c06d824b0c1e39829f7c1d70dd9398671088c91dca385c04581bd1c52119c1538e11082639847124d719ae217cc30786151c5238849cac4111c3e0c247088467073603d49ca83eb1c3a1ea40ea81dd0c22454c4928e269ae3036c12583091c22104c208840b1c4a387c7108cd71e4625aa464c0db1b6a4fbc8c3824b1c2635c47068e1b063a23229f7cdb500ca06f406480db0be6183c30a86131c52388423393ef1c1a07640e98e1d1c1e3844156808901da435439187291c3e1dac3ed86610ce250441228ee503da385c12e826d05960bac70c541181aa033c65e82431ae20cac0ab8d6f1c254fbe3078e290c2a3884233941127de389c0ee88c8a82336d406480db048a07dc70982531c32386ca0882ed0c4a0d1aa08cdb51c36094c70c838d1193232470853ef9c4213842f981bd0612051c39e87ad27dd503e06d9028a7d74fac70c540b89aa25cc2c5879b0f514fbe27083ee86ef0ddc70b484386123b9470b82a70116036c12281f71c26092c0de8e1b1086102c0b68e211c4a119c730c4d901ea4b2a421cdb51086119c73048c99b6a03b470e81bd01b6019446483090c423b941258e131c2e18543078e211c52119c7cfceb70e1a48aa464cdb501da) (ReplayFast.packedGroup 6 0x386c0b08db500fe3844384838b0f1e0dd2130c25119e1045620f814f0222383c044811502261e4c65e82e31c320ac413084630aca181c71045659c2a01a423383770e45118e130814f05c638641588e1500d20444707841f01121e4c231872312b628646da42618222383c0a782e31c320acc70e82af1c2e0d441588e1503e6107c06f8793020200d43b5874104c2061c3198545085a388a171c2e31c2a00cc0898115197a386c19082490c2643fa171c2e304a22592171c1df05c6389c234856512cb36d449b8837881638822b2c41f00d2044470780890f263fba171c45d00d2077c20f814f0222383c044811502261e4c01a87290ef63db41718e1d1c2219cc41b42e381be0ae470b81f3237a0b8c710441f82223282171ccbd0a02181c1ff414f805a009c05d841f01c2038c0a78e1d2052385403481111c1e02243c982e31c42100c2058e1f1b6a010c70881bf287213ac3848e270fea1b9c68f42e3829e38748148e1505c6159471442e3805a107c01380bb01c2053c70e8cbd12ca385c08981150c0a00d401986e30d3e099433785d505c6190c2f1829692cb00d40888113022a107c01680270176038465e90291c2a181468a80e3029e38740348e0f01121e4c08086e71c4e072c393874512ca3ca47114d13863e386a20fc14f1c3a40a470a80690222383c0448793020211541bb907d1c2e107c71091b70acb24dc7c3441f8aca40a470a837720fa385c22a814f1c3a01a40888e0f01121e4c238846b08e6389c7118e290396151c39587b5083e344c6da82511f0f386c84a8e188acb41f470b81111c1e04547c38e2108e211ac2398e270aca388c71485470c662a6a7c3d0291c2a0ddc83e8e1708aa01a40888e0f01121e4c0808f87236f38a423a846f1c4e388c0e587270e8a25961a689649f0f07cc22a81111c1e1e4c8de85fb0ec2341c3d681cb1f0e389c1cf919b88da388a8c4c31f174d3e1e22a83ea829f053c08a8113197a181401a814f06ee044470780890f2607248148e1500d234543948771020200cc1358e1703e63e1c1b3825c9e5310b4213856b0abd34567948e2708ca11847108e231a2a49da794cf29230311647104f298a0249da0a7c377029d1dbe1358e16829f38a48c0814f0222383c0448793039240a470a806908c61cac3da8f291c4e1dbc2fd8e211d52388c2018547115e387a794c463006a42947108e1b205238542fd80690222383c044879303923eac3868fa702c239846da446382260444234846708c6389c7108e231e523aa28c0ce290be61dbe0888e0f039240a470a80690f2600cc1358e1703e60d443b7825d1c3609b40b08db508ba341c12790e71c251dbe044879302021dbc3b587450e46061c23384630a8a38847938e22a053330c01982448f27460414c8033048a46048148e29055a1e4a814d181053200cc81451819c2a0a8c70b829920fb00cc1354d1588de46022c3c1d1174e0c7c70e45059b6a16a422d83770806387c9ef8ff10e121c4c3f387c90b0e21042a2842f0a1d13ae032845b06ee3452101cfd9197a1dcc7138201040613ac71285a91c5207fc70b82a7011611741bb84030816387c6da806511da3c9c2528f5b0a0a38340e78d1491db1174711817520fa18cc1ce88ec9fb300dc1ff8ea924ee11542388e231c52389c7ec8e1503fe385c31984070816100c7128db51c3e45ac2d4839d11da21027ecc4711c4e11547ec506d838a3c4a7ecc4070816100c7128db51c3e45ac2d4839d0086210487787c1049e1ec4709841d03f218cc70b40cf83da17cc06783090486385420582ab047e36d47c6870906ee1b12067c5f3006602ec65e8377019e38340ac919b0d86081c0fd8f5b1c2e384c70a840b1b6a3f6483640cf8be6033c8a9837703da00bc05d82ab2312022c0468e171c460abc0fc846b1c263e946da824f1fb208e28c4c2ab00ce11741bb81ed01763eac3ad823f061a386c70e82b3212d454e0e08e10a1830704080800522a63bac828508d839a1c3403383771d6e385c384800d0fea0aa470a860f23211ede0e6806706ee3dfc83b87090e1a1e8c39981470282134c00680151ce238a419c8e2108b2206c75b85f30f6d41de1bb80789eff073403383770006002400280410282384c39e8737231a1eb42f9881b1c42186c7148e7188ba0ab47d54ceb80d2385c04587090fea32fe70e81c31c212b161288884876716b40e28e2108b2104ca058e248663387c710839b08b201ac04a8377017611b465f8e291c220cc403680fd1f4a403c80b82b31c2a385c70e85fb038641dc75b4331812a11b465f8e291c42387c05d8cbd1b6a33ac2f985fb1c2a4634158900f1c2601848c8924b048e385c0198ac507660cc47064ceb88b20ddc86a4cbf9c42387c7088677017611b415a8fa51b6a11641bb8e7108b201ac1bb90e30dce385c70e808b03860a9468a4c798fd61eb470f85af06ee31e4710806b08b213a41cd90830ce219cc1f584d51c5217cc71390e30dce385c70e808b03860e2c7bf4c798b5e0ddc63c8e2708b6071441f84830ce610bc714850f0c1a151475484d30b0d31e670f85af081631e46da8e29008619cc65f4c798b5e0ddc03982c30816100c6da80ff1c3e4f7c38787130e9e1f2483e809519d63c7463c81e8a0fb0ddc711817508ae120a824ceb71c2d3f5e3b08f8d0f5a))) (q (q (ReplayFast.packedGroup 6 0x634707434f838213640a9432d88b24162191ce211c2a0a74035837708aa00b405d89371c5211bc23a8e231c4e02341cf8ff10e521fd47d58f6d0e123e9c1f4900909aa0c247128463268d0b8e714846f1c4611d4713839f011a07b4035837708aa00b405d822b03ee07fc7098e17053609bc7f887291f5648443b88fa722920fa41f586352012137c26d84e11e3638341a7832c8407080c39a42498c3611c465e8e1906460ffc26985010ee6383417187090e6609221a8c377057a0adc15f8e1d1c2e38a40e6808b1ce10926124824706120af40a381cd1c390c8e1bb803707320e941d68e1f1c46115c8c893931c2e38a43398cc08633386c18c848b1c310c66152825b01164224076830900ca02ec161831904a6386c709909903ee0c8c03c8071005a00ec0218e1f276e100c711845f1c410c8e1c5802d01761c24387878f0e9e0dcc9d68eeb1c1d0c6684483091c32077c01680bb1a3238741c583511c360c8419183191c1a34ec860918e86a3387470b80911c1e0d44440461b8c12492a309d0bd1c4d182670d848b86120c8418e8e0d0f6e387220fc04120ed0fc612881df20090dd670f804304a2196c0a58e230e261f242018c791c21053e70681cd19c9052627081651c1904560e1914c82230afc3078e5e81670ac41ba407b838a45fa016c07b1c421164708802d0d8a0ddc05981111c1a1e4c0808de0805b02cc0168e1500f638840888e0d0f260ddc08a8e290bf6437c70e82b3217e386208ac0b3005a38540888e0d0f26040416082bb1c3a385c0e6830d204d02ce1bb81111c1a454c0168e1500f638840a78e1d01660acc1608e19126e38a2059c0b3022238340168e1507e2386c184814f1c3a01ec71084d91c4a019c3c980bb1f561c3420f81150d7609440a44115805a385408a8e0f0222383403387930066341c7908e1703de098c8a28e131fbe09b41c48f671c31107e119807f268d053e0888e0d005a38543c98101061a053a1f8c1111c1a1e4c080814f8df602ce0598e27022a383c01a808d1c460466236855b085900b608c81111c1a00b415e8e1d039a449a08cc0b31c4e00b415b8e17057e38a40458793056238640ef81111c1a019c15e8e1d039a1cac3da81190fea1d2406f8101006602ec708838b029e073426990330b49046608a8e0f00f638842a2855b105e388a016c1151c1e046401a801f004e00b40198cbd048a091c304939e816700cc0598e1507e20af494280b31c2a044470681cf00f63884270879302020ddc7d9808b1f7e385a1f8ce1d00f6388408081111c1a107c492873d0f5a1cdc0598e15039e1384033879306ee3ecc75b83f0883f02cc70a8309022238340e780330492449c12240b38c36386403d8e210e7638a42fd841f022238340e784e10f2602ec24580b320e2437c1848612883f01ec71081111c1a040415782b31c2e3874186841f1249122e1bb848a8e77186c70c81111c1a073c03d8e2109c21e4c08082b506ee1e9c362c03301161dba30dc1111c1a073c03d8e2109c21e4c08081df0d8a38a43d380330c351b1603d89371c41186e045938d1c2d122e0888e0d0f26073c03d8e2109c204043d3414982da36d208ac1491c52045470a81111c1a071c044807b1c421e4c080837708b2460c37d8e27061a1b9c70e41878dce389a0a4c1151c2a01ec710848b0292045470a81111c1a0acc70e830d06ee061a0a4c3770291184e7db8e1c829301ec71081151c2a0524245c9371c3105260888e0d022a38540c38e1b061a38740a480bb212d09868018e22830f01ec1308e20829301ec7108467022238340e380890f26040418483770df504560198149022a077c7c28e18822b05242458033022a061a245c07b230105260198149057a0dd668c824482930ddc2f98e1d0c1e052403d8e211c52098623381878222383404481c702021e4c37d414980f638847148467022238340e3808900ce1e4c080803500660c241308e1903be091477287230e52037c70b87410fb60d440c38545085a198c711407b822238348a981111c1a05243098e151c360c3470e840b1b6a122c1ba85f306121e4c05d861b00f61aee84b8e1880f7102c6da848b06ea17cc3c981df04a2229c03d461b85660ae470c8e1703be094468346138c2a0dd22b2c45b1c4d122e1ba845d0c1a38a21bac1111c1a454c01a837507fe04442058db506ee134c70681010916050a1bac1111c1a1e4c080845508e211ac7138e23039e02341bb87a706ee0444706806708aa11c471381cf0f2611ac711808d0fea1c2426b8e250802102470f93df1b6905260a484711c4e04447068455039e0ddc080879308d6388c04686fa82930dd4308870f081636d42b28e1502923864171c1df0d890526019814905620b8a2b2c40b1b6a0dd4308870f0e763db43c985650d8a386405b814888c7118c03b456584a22b14231c007046d0dd60888e0d22a604447068101028105260888e0d00ce1e4c080803506ea0ac415982af1c2a387470b81cd011605241bb8faa883f1d748ce4375822238343c98101004e00b405d80e11f4a038c6da8e110382050437d861100061aea171c45d1c52186c1234261856200cc94241498e6e1d6c0a4905d2339053e7d9811586120922088c14f022a38a415a8e19057e385413081111c1e0b0470e82bb1c2e0d440ef841f0f26) (ReplayFast.packedGroup 6 0x9b416942298ce611641988db503be1c2438987a30f9209c2101c1111c4200c416183311b6a02ec8c38e130082094c03e87110ef634a412382e31cbd052e14d84da822318541018615017611cc72f4031866236d470c81110062385430a861a806338640888073017608a4018845d08ae38a471182b5012a0382018c25d0452052c70b82a301160cc46da8e1b06ee386408880730062019405d8fab0eb6467418482831c520ad4817834901c10a0e70c80310296385c1518377066236d4032825d01163eac3ad919d06121cac3f582291c360444039802d01760a0c711809501c20acc70e830d1c1a05640b284d30a0238947f48e2685073864018814b1c2e0a8c1bb83311b6a019412e808b0e561e54331425d8452052c70b81f31c3638640888073006202ec05f8cbf05660e34070902f05da0b9c04a8e290ce209b471186331a3508a60a58e1703e60a8c1988db51c360ddc70c81110062019406f845508e211ac2398e271c4638a41148587039e3832114c63301161cac39487950ee219746b8867104da0baa0a5c3311b6a052c70d824f1c260ddc70c811100e6019405d901704c208a4238846b08e619c41c68e271c4638a47088e1d011a0aac0e18f1282970ddc70c811100e600c405d8e1b04ba405c0a5845508e211ac2398e131c4e388c71481ef011a46fc1558f6d05ba3c8212ece1b06ee3864088807300620cc46da80650176385c04582a31f461d6c7b6828304ba038422a84710e52389c16ec587234e383212ece17012a224c12e8e228507385c0458377066236d403282b5056638a470e8cbf1ce109763068e290c6622520a5ce19022201cc1988db50176405c13088b108d619c470f8e230293010c0a541118292388401883311b6a02ec1bb845904ba388c8018fa70f86044470b8093202e403c70a8283076619c433b84851c5245ac15583f31162093c709428380de38341988db522a6264c15483f68223388401883311b6a097471190030f563db414181111c2a0a8c8ce82dd132605fe184863d1c1904467108031066236d412e8e2320061e943d88149017604448078e2901220a9c319882f1c1e264c0bf8950850709747118e21029202ec1418e150562397c31382ec850700c41988db520061e943b581f30546264c8178e29197e35c41598fea84bb388422c83311b6a0ddc0a4803100ca00b405d8095201e385412e82830766385c176902f056638a470e8cbf1d6e3e9c3ad83ef105a134c184830d1a450ece05d91f1202d0a0e0a480bb012a403c70a8e2100620a0c71482b501c200a40378e0d0ede0b7622c83311b6a0ddc0328e1b071a387465f830d055f3adc3ad919c850711641988db506ee00c403282ab07e6093c7098e1b071a384470e81c304c2385c6758eb71f4e3982130c2af26f109760a480bb012a403c70a8e21066236d433b8e2905560fcc1278e1304ba0b8482f8f3284bb19dc7148679197a1b7c1988db505560fcc1278e130452385c7cc8e2708b20ddc018843b21aa387a114c2af11590526710803101be097436e828304c240bc1768e290ce205241148e14829309b422a83311b6a0aac1f9824f1c2609fc70b8f9903e60522130c28308aa00c41988db505ba385470880ed076638a423a846f04c2389c7118fa7011a41e41fbcd271c390ece1988db505560fcc1278e131c3609fc1c68e17197e3e644c983b287e70cc46da83770a7909861988db508de098216ec28305c21b7497f860f05ba38a21b9cee5104a0a5216ec3311b6a3de47138f991c2e182477242838062037c7ff82eb1c520cc46da83770ce24eec22a806505ba38541418e131c360e347088e1d0916070c7728f9f1c2d0b761988db508aa0aac70d838d1c2238740e189931c4611b4713883f22321f1a141c61f2319097606f8cbd2216115406f83311b6a019401680bb04da336c62382830512385c709808b03e2386c1c68e110376387407681c3054a1ca43b8825d06e5052668d8e270c66466a030c17502960e7403e864f0e121e5c20e4031806240bc71486531c2a17ec71086531c2a00c48178e290556100c70f8149017601cc80b8e17066236d402183770ca6385422e82dd012a0384159806085bb11741bb83311b6a388c0ba839d0c66107446487b28063194c70a80bb006219dc16e8e29055617ec7108073080e100c7128e1f0292405c0708e17012a23b42d78e10829311c42358e271c4602340fe40318ca638541988db500623ffc1758e2905320acc15785fb1c42100c70f8043066236d41bb845d00c333ac83b40318ca638542f983311b6a019405d82d906ee052471080730806387c02180611c2e022c15181f303fa389c23880e1012200c404a8e0f07fe388c2808457073a396470641fd8806387c1988db51fe213aa030c40300e60cc401680bb04fe405c03083f307ee3f640fe41498ca638542f987911c4e052432d8630829311641f1837704da0cc46da85d70432384c2f6827f1c3e105470b839b0116349c70e90791f4e386c0a483e88cb7349c9114219849e07bc020807d04321d5c38846538be60cc430d8db48c6b08ec0208f7689bf3f0470644db84de0b4a231c2a11f550ece8e38e22866320dc1988e191a6a256c7068e1106ee33dc1a7c459038213641a7801125950cc62088e1f1c22102c71083b30ca6389c1988e2286e7)) (q (ReplayFast.packedGroup 6 0xc407183311b6a022c04480b91c2e383c907875e829f033c00780831c1a00c407183311b6a38440e0875f1c360c241c6814f0116022467c414f810638340188e110382052e071833102fe36d2067c00f0106383401880e3066236d40328251049e38647098e1b071a38440e080cf0fea3eac3848fa727be052c70f8009000a1bec119881b0395033e0418e0d1c22070404580891a02033a0a5c03101c60cc403c8db4801f020c706803101c60cc46da80651c3a07340078e19029e385418690a70296384a0a7c00f1c32053c70e81df866236d44128e13008200c40418e0d039a038c0328ee51c2e3adc3869076801f053c1988db5001e094c12882231c2607dc70a400f8062038c1988db50106383470e81cd001e47a470a400f829e0cc46da800f0082384c0fb803101960912007c0831c1a38740e683311b6a019401880e31f2a053c70e80831c1a00c4065808b0006003c70b81df1c2607e411182030e123e3411486211c2908a61868236844700c406583311b6a09441228e14840700c4071833100ee36d20efc14f0106383470e83311b6a094c0ef8e15061a21f20efd38f029f053c70a83310062077c07f41f383ee35ba0efc3310c1236d20a7c3090106383470e81cd0062038c1988db500ca47a485382511c2638640a5c0cf0fea1bec384800500f1033e01880831c1a038c1988db50116003470b81411162184470f870f27bd020e041815500c2020c1988db5019e385430d86c30295033e0188e110106053c71085011c4e071422d84f51c4a16bc1988db50b76033c071806503be0fec54f8bbb11d608bc3fa41df80623844041814f1c4213d471285af0a0216ec71380cf09a6038c1988db500ca1414711807b046208d452a414f819e1e8c01880611c22020c26980e3066236d4016845912aa254c1f78e291c4617cc9fb8e1705461c940e28ba70c25052e06787a30062018404184d301960cc46da8cbd0c3620942f98e1323563ef427e81ed1c42185c1f740cf810600c41988db500c2033c70a861b0d861c2407180c7018a00b465e841f27be384c70f882503ee0cac6b740cf8e1200c4030808309a6038c1988db5019e093c7098e1b27be387c4588e1708060a8c71084590e4a462465f40cf8062038c198807f1b69020e030802d017605640418d131c39020e0188e11019e388401680bb02b2020c18480e3066236d403281c30296385415490a71c26053c2f985fb1c5219dc0ef8e1f1d7a4f7c711870d21c641220efc5ed0c62103436b414f8062038c1988db50552429c7098e110386019486a8e1f11620abc70b414b805a02ec6618158819f38e401680bb02b200c40668331197a033c7148179064a0c6c75a41118a32146c61340cf819e01860308e18819f0cc46da8e25005a02ec0ac803101c6033406380c5197a38440bc85af064a0c6c7cd8835075e1c240678039007601e2030c33100620b0c07f4031829638840f9803108e23fc47134031829638841988db50062044470a825103e6018470681cd1c3a02ec0e38e0f012201cc0e78e271e3a38a4339915b1c2e080c14e81df04461c243888f8d0ef63e8c16988190be609b47098f6107fd0186101814f0296388403980310222385414e83311b6a094401680bb02b20c2411187091f1a3da411b823d1c2e001c2f980931d5241840708e231c3e0aec0308e2884470cc46da80310222385412881df00fd080e1018e1d03e6052c71083311b6a00c40888e1504a2077c1118e0d039e389c2778e2500fe100c1ba422389a6053c0a58e210222385401881df066236d427a85011c4a389c2d4850507e2388c3e18483080645aa101c1f3029638840e681d109bd07ce0a7814b1c4200c40888e15053a0cc46da825103be07cc70f8043030e37b44538709011a17cc3f38e2320723aa20f9c14b0397100c7104187808601f20a7c45b1c4e00c40888e15053a077c1988db504a2061c0a78e1d02963884039845d08ae38a471180951e39061e0a58e21005a02ec04181590a0215920a5c3e30062044470a829d066236d412881df0176279c19184591c52052c70b8093057603840378e0d22a6211c0bf414b822238541988db5006209444f38e2907c60c8c0a58e1d058207cc8a98e0d2142024470781cb030d07f62aa818e83e7044470a808b08b20cc46da8031053a09440ef817f80ca3fba0a5c1111c2a07cc0458459066236d4018829d04a2077c0328fef066236d401881111c2a0a7412881df1cf207340bf411182220afc7148031056e385c04582bd1c3a0a6406881df066236d40a58e130492080c0fe8e20840711740ef83311b6a088c2f99243040607dc03883311b6a00b401d80430072387c1e58224844719cc1148222849300c40888299056e385c04581fd1c42097413741fd866236d430a81fd0492389a137ce1f066236d40188e1b03be044414c82bf1c520adc70b82bd1c3a052c70983e307361054137924306323842137c3311b6a01942f9881b02ca3e9c1a88e0c8297022c032804104a609bc0f880770e121c443b4877b22923f3c0a582d106da19443fa425d866236d41298e1303ee453a101cd2f1bd9044601883311b6a04447108459040617cc3078e29054219cc114822304a6384c3d786608447077c1988db500fa00ec00480430082206c70f8e130f5617b40fb877b0446) (q (ReplayFast.packedGroup 6 0x29342988b8f170e3d5441887870b061b1c1a0925106fa198a2c1c531171e2e1c354834116121afc2c190c90cc74ec4312c2b5072917d635885f48c272d142e2c1a116f20d0423e8b8c8b070da42fa8b1e8b03096c8a545658d6e2d521bac7f123f50d062aa90fb22ae155432182e111e223d41a08b6f0ada1b7c347868b06ea15f49c3927327061ba4933937509cb07e49c64375834215543218e31171e0b745aa819709ca2d8c1c486b716f10d062728b630cc606842aa864307122de42bf90f923921b9c2b28b8f0c4a184c1a08a4d06ea2e1c7738233161115960cb81a116f21adc8598b5489cb06845bc862f171e139428d858689cb1554170862b1702455c3178b8f0c86189c5c38f550b8220cc3fc91350bb208241dc829701562d149798b5505d315dc92942ab8a622e3a11fc19722ad08ee2b581419e32155209fc56b0c8a188c1e9931d0cdd04f60788b8727be1c243d1832d027a14e45aa83b900ea1b145b1848f03422de43148b8f0a321aac07893df0e121ccc47788f323f620cc41887cb0fa212ec4c584e5020616042c187f5028204fc1178a4c827b06845bc8b8700ea0ee43138b8d08fa2d143628b630c522e3c28c86ab0d9620e43818a4d0c462e0420a861501e24f7c38487a3065a3e3409e8b0904761b5476f8ed5067e2ccc17488270ac908ee11d82510dfa19d42e282ab047d04f60d08b79077201d43628b630c522e3c28c86ab0d9620c43e88627171a11ec5268623170203c49ef870d0e12010c47788f3027e04f411786fd1f56160c8c5413f81e24f7c3848a4d03422de428c91fb10621f4441c8765008603c403a83b9027a09540d08b790a321acc47788f30daa14e45aa898b091e04fc272857d0b021fd472982c717191b5620a86150c1a189c774867317191b1629783fb082904f641d87f310621f4441987df03422de41dc813d16aa4c1c29c89d322462dbc35dcfd3033a39f209ec8ef11e6262c09e862317020ef410586f08d6f123c355851b0d9e3ee441988310f961f4425d8f2b09ce126402581c1024a03d439790528cf3021404f80fe8cc706845bc85190c5e2e3a330c49f1111197609983d70999196e23e8b448343197432d81a1171e4d9c505465d83421ad45c7465b834244dc5c7465387921322328c53507c906868ab90c70afa16345b7858f16c6125c35585550d9a20cc3ef854b02f606845aa856f0b26165447888f51f8e4f6c1ca81b7013e4f4a0d0d0c70b1a2dbc2c78b63092e1aac2be85170d9e20cc3e587df1e82152c0d089d30ae618f62488f410a96188608e90628c3f0d6c58f461b8d6e448230bc5c12685184e36a91c88c130efc95d92910bb1174e3e584ba8b3715bc9e8458796aa3d0c8ab456586c2274a2aacfcd157914f62cd81888a57174c13545058aea132227ed011075d13d61be839289d70d5c56c44df85f220aa26dc3571591122e1f1850c890b1164242446380920f143d0809a883f146497743ff8a3247ea1fbc221044a190c7f343f386ae29a21f8c459103d0ed60e081e2876707048284377a7a6500488043758c1e3a2a1b6c6bd0b2608de33586e8832711b411b418d831a064c0eb855c86a310cc70243379c5e3a3205bc51d0faa1f643d1874d07d202fc05b81e286631af4376432b92923ed4a1c43259df23dcc833432388c2458a18dc1b700aa06d218cc08d1c550b8e087929685bb190c8ee42d38216063a168c055015d0ade2979034855f146440a428385060abc6ec824f1d490abe129824d1ba90a0e7518dd304a23a8213fc643110d09c61da842a84df1fe43c089a70bb5098e1df85d884bb0f7490d4249a49238f211ec649052d08de1d3842c846b163c1fd852b2511088e11182318b1e14ac2dd422997960d6c50142238d562fd41ab8b5a8407075c99d41ff8d2a1a7419b41f380e207ca0efc3d11c7d072e32385f082ff4d2c0da414f8e5e049a0a5c517257504ee8b680cf8772209a060c68b0dbd02ee1ac8b18817303ec02b80b11e1e3eba059c10b1bdd020e079846280c303d4851403188961924793856b08a500b602c93b6801f00b418480cf1c2a020c706800f006201844128e13246647da016c331006203fc0678e15001e020c7068031018238740168e172466384c0fb80b2805b030470e80cf1c2a02e40418e0d066236d401880e3005a02ec0ff813b1c1e3fb401d80411c2609fc10f40c18062033c70a80b9010638341988db5001e030405e80e3055a3dfc71480770e1242348f2413ba2ea098c7af856d11bd033e70d80831c1a0cc46da803101c6033c7098041001e0aa470e829d1c320e3405c802d017604ec1848fed1c1e45d48e18f5e82770d1c36a8170819f003c1548e1d053a38641c682a31c2e0aac0678e288173003c1988db50172385414e82ab05520a8c1278e191c52387470b8e131c360e34067c67704fe0ba205cc00f01820cc46da80b91c3a0a7c70c860903bd02e600780c1019d003e00784591c42020c198840702e1003e00780b91c2a033e68c80831c1a00c407180cb066236d4122824b0c2a3844710813b103d02e606780831c1a00c407183311b6a053c70c80b90712052c38787110e9e1dec70882d103820d9c9d6414b819e00c407183311b6a01dc0bf8003029502e6067800f0172052c0bfc08322a638320a5c0cf029600c205cc0831c1a) (ReplayFast.packedGroup 6 0xcfc30145d386b60d9445c459b86ca22ca0f5c07100da39a46e182511cd5079629f8e64816b14fc05a86a324aa21ba05ac53f0b36174c3738603153e0e3406c802b0b1a126421285a70712035c063807300e201b400d8029044a0a0c31885f3251e09ac346886f0c960a3c057819712ca02d43a68fa7203621e47588ed304a637c205ac1eb016a07924b2c07300e201b47578ed11bfa09346f245d392ca48342e986eb0d161af443786470c6125961ca86028ba70b0c2e9486f8dbe15bc52645d38a7e166c370864d01ae4ec4311853f0b361634732811d093228644b285d3026221c4356863b10dd174e4d085d312ee25a44c890191335174e35686cd0c7620cc4ba85d3130926864d28983134128662be859ba25e166c50c486f90de0d9447b4a9f8a7e2952549c54114ab01bc0368176949b14fc8968a188abb180c014855c935f19044d74a19804e006c09b8e6492f73d044bd49ff8ad2445a4fdcf8d0e122b124f3c6472165275e038806d04a609346f949b98f7626e24dec6a91379274e327813c937b193c31d49b9893226e211ec0ab047926e629f89af8c564dca4d3c06f00da14bc0bb498b838a078a4bdc4bb12f5260e356863a92e7123c8f749658b1e459a3ddc56f0f75243635586ad1219256e2bb84d090db193c436437786ee4f4c864459795c62bac28b8ae482a726bc2cb4011a59600440a949558c56089243ec5ad10f92546024809887df119c1f7494d992e31f46458e7518ad14ce299856f09a124de78084ce924b0e6c479c06b08ce3ea2256c4ad24861b0447948f58d861332479c1f7095a4e4c9d186ea895b014c479441f8d56107a255c69f095a12ac01c47938d321e4a479c1f71f1d0cde7178337086e38ca478c5170a362a4a477c45d0ce61222476d2371b6617c2475c4451d39232635491689163015c112478ba5860d743c548ad86b60d5c4eb48a798c23254640851518dd22569ff8dd103823722449c46f084d221e37e90e52175220e0498882910302247f9487d88ae03d403d900a8bbb170410985dc90db10c431b484786ca0d8c4dc483793fa0d644de483588ba42b20ecc1d907263df240fc81f036520be0d981bb0ada4ee2416cf230555207e8e18194902b022c14d8faa8fe3500c34c910e83bf14e40ef47db8a7244923e9c51b1e811f468d7939324091f1e2e581ca8f2b03ac3ca47b78b8e4d0a3dac20903951ebe1a381728f4f07c40f78ecc8f2b10cc3ca47a1893a44aa3cac4571ef51e4e08d85d08f230bb4147478f97b2146c5ef478b86ca27fa3c2c4a50b3244a435f90cd0a150a9615482a51d951dce917835706ca27ea3b8c5a121c11dbe1b2835b16291d7e0899226831b06342b1475b8eb61d7658a835b13911d6e1b2835713dd1d5e600835716cd1cee35584970afe1f4a361c12b026600e21a0c1bf06810ade36182b68e6b06fc4c1432b80860caa1a7c0f5069d13a607a84e88e57022c9fe472988ba37d2273c0db09cd1c9622f91e08e0b10c48b0465d8a72197237ec45921051b5e1428f468dab09b43c246c581ca3fe2331c2e11d1d196e29493fa8c4b14fca06461f89aa25ca309c1991299171629291148b0f190c9d745838ad2440a2c0c6bf282906560e981948acb01b49ee455d8c864eaa2aac643277d14c6098938889cf0dfc99b44998ae240c2240c221044a07e48d042038ab6080a211c05b1e910d06073909c8557071c90b40b9850e02e20fec1d7021606b40fe423f857643da0e8c1d11c6908ee208882683430af41254189877e146c88d41418a72444209fd27b0da104f67e381a116f20d045c6865b027a2e3c350861f13a615e40a0413d827e04f434785c504762d1209fc23f16c61aac0d08b790a322dbc2e28b450d9620cc41d87df0fe63bfc7e98e7d082e15540ce864910da274a09ec13f047e2d8c35581a116f214641a08b8d08fa2d14365856b106620ec3e587f30a722d542478f2b031216c42be899d0aba2c242118b1f09be04f42e0904d170104f60d08b7906822e3411f8b630a321aac23e8b450d9620ec3f985b10afa23c447a8b87027a1af49c18085194605020c4c1a116f208fc5b1851906822e3435586cb10661f2c29c8b551e56123c382804b10621f4424083890b5a139c24c81c1034a3dd209fc1a116f20d045c6865b047e2d8c35581a116f21464365883310761f7c3f9878b16aa123c382811d027e2dbc73e8fd302f6066482189d2827f06845bc823f16c6146435586cb10661f2c09f878b16aa3cac1dc88f111ea15ac2aa81410c921a2c37486eb0b3a4f4c7ab9156827f08fc5b186ab03422de428c86c906822e340c5818908aa19ac5c38f5510661f2c3ef847d168a1e2c5aa848f0e0a3cac02593e3168a08fc5b1834103422de45c091b9027e3bfc5b7418b86fe18920c4c3410cde1af4298861f047e2d8c35581a116f214641c488f111ea274c4448b55091e0aac19f86b70afa4e0c0c581890e0a02140ac8f528a6308fc5b1838903422de45b7857f22ae065c444856485570e4c1cb838106fa4f4c07e926a847f161c11f81a116f2146c155423f8a622e3c309823f13a6160c361858116de15540d08b790c9202ac859929916a916062988b8f047e274c309857911e223d425290cf0b32157c58f93830dda26740bd836916123c1417c88330f1a0d4c2c085548b07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30aa486d2b714212426967829292030d541ae8b1a91f7159c36f48f7a322461c14848f5803e02c229ec4a50a79238e471835706c628aa471ca3d06b2289a33cc0e10b1a19e2470d36118c9237654385191515235e5e9813c879b15d41ee84cb09920f3436143dd8aea12841d986c307ba1342469c29111620a4a466c1451ef9231e74a84ca91830d5c60648b9933a11d492848b386c20d94597437b86f60382455c11d27e522861df916c8f431e1c99045238a461e8244dc0ab0af206da405c49710150dd628c837491231afc2cc86ec8fdf4ec437546398fee1fbc31c48878d7a174434f48838b420382435c6f310d521ee07f860490ef21dc21984311c9921de77784371c9d018e0318431086e36f2435c86b0dd921ce428860490e3165433786ee846f1afc2d0823690df4ee4a008f5e90d7160c9dc45e986fe17a2433c291052a219607d82ec90c715dc32881310a6a16dc37981b48b0316541ca843d85ca10f21bbc58106ed10f621e860326c9006e00d893690bf006c441485780364f52255c01b09551e4e00d879290a7006c47a44238036108a361c01b0d850b8e00d82e28ba3006c2e8437780360dda016c01b0059213600d88729093006ca1747018036441a342c01b20491a0600d93828cfb006c9ed460580364f4a301c01b220113de00d84f68bd3006c9be45d580363cd22e9c01b26bd166e00d915a8b1b006c80a455d803641fa263c01b1e3910f600d8f3281c3006c0704039803600e21d9c01b1e010dd62bf8374875316344cf437184b60b0c48240998ace02621a8c3bf031219f433f88e10bb10c6697991088617084c8e642b9847a241413fc1f904af09ac9c682b90dd507ae32480ab0529079638194050ce9035e00d839307024f6c1cb40d586ae04f2013c419077e4064013892c818f00cc87840b5a5e649fa04cc58d0b6901ce2cc850a80e30c74772406f879a1412036c4e1110d018e1a88dba8037180c00d834500362a4c185887a805701041d9402987360f1200dc01b10ee006c9c240278afa4ca200dc0b500c6009c2b493ed01ae0354301833f0ada21c42b5830b11ba24340f286cf10761fcc00d88630d9e20cc3e5848f226600ac25c401b8c0601c4036801b005216c42be86ed071a0a0c112862b04fd00ae02586cf10621e1c00d80c7015e180c1c4807100da00ac1b2885310be0bcc1b183bf10ce188c435823326420c540e191cf013236e2015c1a51099009e05a80d50c060cfc03188dd071200ac01388fb119a22cc46b851b1e0a20cc41d87cb0fe61f4c7e883b904ae14bc46987e30afe39f40cc86b6805701cc03685391cca131c20a402792ae018c013835712560d942bc8856804f02d446e801b0052009c23e898f06c622ac4aa855c804f180c03180b501aa0cfc18586db11ba00ac013802900de12bc06b83030d3e16fc1ab892f12024d6c49a406f80de01b42978171023a0d5c49789010a3624ca06ac9a700c61a1406a8a550a72180c8e2890d0d9e20cc3e5806f00da07ac0b7856d023a25ec21e427f909223dc23e88c681ab01bc036851302ed018e037806d00c6035429c817681b3116486a40d580c602d401580290616472c06a85390c4e18ac73285d50c060c2c19f85390d4a01cc036802700520c0c34f84c30829035605a806300de01b429c827f07aa0f443188171005603642138603067e0c2c35280d5004e04c42618319031a169218cc02700521ba4181860484ff018c29c825780e601b420a422d849a329a0f5c06f00da009c00d91de83cb21941b288d281af26544c3406380c6174c2cd40638d0a02d418580d5018e01cc037806d004e006c031852f27da504c2868f5f0dbe06dc13f84150bd2111c1d4863080c7180c05a81e506e20c2c3408197121a25bc367883310721d94381886f02d606ec11680ab18b6018c1c686eb0c9a226a031c01b00560f84038806d050607ac2ae80b511ba036406b802b005218c42f9826b084e018c12b88cd118e062447142578426250a031c06d12ca01bc031890904ae377c6fc8dcd1bce378c07b8459065a07040468700845b180c0dd81e5016a0c2c0cb80d7018e01c4037806d00c6006c0148265016222e41c6828312ca07ac20688c10dbe19043228443114218c444885f31212095c6ef8df91b9a379c6f1822d01ee0704081804b06312426301838900de03b401f93f1239e02fc86a8e7a918301c403686a31122329469e82511a8122e630180c70dd63ffc1ca489b8586180c14582e101561b7c351867512ea2664979896690df180c0cb80d7018e21bc44d86df06d226bc1ca82eb0c8e318c9b941e5803600a40f2821e9137180c1c4807100de22e444d8eb31d063aac02091ce9173180c0368e031bd20e344eb8e009137093c1288ec5071a3b02437c07100da006c01490db196e35841278d4c86e302d434088dd00de01b44d3817702de144c08e86850da221bc41989090f960dc2437cf0510661f2c1b8843d913623321b8d133087908be17c822f06e20c42340c8c10c0502d64dc80b483d701c403681eb0d0237141268dc68d03093c1298e6c816b180c05a833f153d166e424884c83cb006c01490db23a902d605a89210b36214c4378913124222cc0f282130d0122864508363116521be2b9891d0d461b7c32388a112360b2c4de8623122d166e05a859b153e) (ReplayFast.packedGroup 6 0x2b6a545c53513fe28362b98c5a93ff14d40a589ff141a29bc35686cd1072200c4ea836114e3188c4e8934513512836506853525360cea506c9ff0eda14d40a5835d0c461ab450686cd10661f2c5388f2b06aa2c8435686cd1072200c54f886d90da171c5454a9f96864d14520486d8d9a20cc406886d151711f45bb4a7196ba2cec23e8b64941b2d3c59c847d16ad27fe315853491b71a8c8e989ba8edb052c29a876d113f05048be476d94de14d40a5876d113e236c4dd89cd8a720f7246dc89f07b615d4594489f92422754632847d0f151db629a876d0aea236a3b6c5350c7e29bc0a5876d06c21ab436688330fbe27344e489c523ba227c4e5476d8a6a15dc46d4535829614d44ff835d0eda2d7c28b8b508edb1ab42e18f0b22da01343668833101a43d43b68a0992fe26de4db8b4b0a322d3a4ffc535029627fc53792570d5a1b34419880d0b86319c97790f5009a1db635686cd10661f2c41883611402212c3b689c893ff27fc55e476d891e0ef425d876d0d1127fe29a86ad02961b34419835d25de082463383b9101a170c1aa833b16c62f7a29ac14b0a6a28244ff85130d5a1b3441987df026215dc26883b922da0d7456c8ad3158514d629a8a0d02961b245f48131161114d6506856f0a6a1ab40a58c6707721344098917c941b052c5068a6f16ea2d7c92286ad0d9a20cc3ef8ad294df0d740a54a0da2fa1ab49ac8c669413218c8be49ff86ba225e1b08c650a322722328c89706ca194459a43dda4d22ba41ee9402935b3aa420a48c987b627fa0a5c14b0269225e4d68a0d268a2822328ca3f268a2cc20a5c14b0d5a1b3441987cb0ca2225c2b986c90a7e2a2c08e84bb1225225e9ce81418ae604c40a04651829615cc35686cd10661fe43ef8651112e23240da91470d9214fc3d748c98d5a1b34419880d0f961fe408e8a9f0976170c4d18e3d077e30844648adc912f052c35686cd10661fe43ef8651185a1ab436688330ff238f43e58a71164d19462b98651026214d444b848d036a256c0bd83b9134630f49b5854a8297052c612939d1226123c3118a6f091e2cc4441921e94df188c1798357243e2f4226fc62b186229bc3119345185d052e612814b0d5a04443658833185630d4620848f0b86137c5e6414b8d5a30940a5811106761b2c419880d174e02ac3248c2d186e123c94a414b984a044455e86ad0d9620cc3e587f91c7a052c1828357178e1b2c41987cb063212ec6104c258d5a4a0498383b90cc21fe43ef89a3267e24846128c41186e227c61e4b29a3c60cea56ecb2906c62b72639c5230772268c5f44c6586c24b22502d2c71409220e179888298af15e446d4c4797b227a623e8bea826b27a48aa412d826a04b43804c27a4963a2c33d4bf984662cc2329c2510ca52fd62e384de97d30d7492b4bdf96260c645884a6d86ca4afa0c4c9a30772170c35682e914da1c845968b2503122c9a536ca6f063229b25ead2d90aa60844556414b96522c940a58b2694e3084c1828a6f097629c25e9cf3125692eee60c831917c52ed64d38b3091070be458745a38b46220a5d9d279165d2e9e97785c318ce232610483b916c5196607a930a87cf171c32c83e70bf90dc6464837113790d4628d835091df03dc477473b8a321cea2c5c45b0b152dbe07a8b6e87e303b41f84b8f83aa06423b8c6bf0ee11d7e194875e971b0a5c7e48294970f01ac8374b8188ae330241ac2a110692de60798eba80c30714030458b838a162a31ac24f0c69206614d881891174f0c4454b6f88b242125b1c1eb201a432a507d17302792436486851b0a32283a5aac05d07c1215e3358856968b028490e4b3396ae0d5c5f84b1f86b20d8c5904b098a7e15cc5454a2d945a4c52575d0c90b421812571cae315cb2ac41ac8b1295c70d8c26d4ad996be0d7461b4ad3a67e19845a0889f16d52b465688bd516692b461aa9194958731041ae8b74957b24045e78357165d2ae624784df10652a7e61b84bb18592a2e3d7914703690bbe14382ee936b05dc50392269323264454589b495272c0c28d8afc95170d644e049b78a36145c5ae498786ca261c4db4a558a5e4b72526d09f21fa3eb2513cb7b0a362d5a50cc6ab0d5a2eca508d28b06ca4b12503c179021205da459c8b325be281a4ebc5252225194e14e8e80899714e426585390ca61b0a4dcc4a90a2126be9568b30934f0d5c1ae8bd091c331cc47049a58d5a4b8a4d0c6e70b012616354898493370d8c1ac8b1a93334b845a9496797c22fe473a8c048dab1b541ac835715511b56561836315ed11a64b38b1b06b22ae219dc33b0daa4ef455641d188d207424cac05b007126461b3835b1555263e29c9122930f0d8c97549858d561ab45da490992120a424bdc92f126524ae495897492ef2c2c1ab8ba092eb2afc1ac8b2092df163c85749699fa22dc24b3c35706c62b424b2c16b0725255e0ed86ec92ab164c0704943a4ee42943744247a322091a49bc05700b606ea49ac1db06791f4634d85cf0fa124ce55d8359163924be1b1835715a524b65a3813d08322dc2495c36315ad246e36788330f961e04941830683e748147ac81f291e3036c06482ea87e70fcc52742479236091a46ec8f111b924861ea93068e0f14bc383491d96520d5458a491b85620a4248bcbe90a322faa489d37b165104460888c350a2e)) (q (ReplayFast.packedGroup 6 0x4d12438ca6914c211f452c486d891e145496b486ba57a31b242ec57f0d6d202e20c857f1015006e464801a909723745518a950a2a2a42421ca23142e145450e482f90f60e523f2c0db01ba0e04438452d837614b40da478b894a4ad23b6c159244e255a37bc4a917a519460c881d527dd01f6020807c8c6f1694901458d8b8217fa2b4c9ad089114f648b85170a362fda296c0590a5914d60da852d837602c40648f5e8957008c01b8095095610a2288cc39052114264b68979132e14544c445058b421442147c843051d0ebe1d7850c89bf14440af850682eb05d48b58e72896720bc1ca449b893628dc2e38a34893728ec5188a2b145228bc4c28ab90d950f0614e83c087db13841f843cfa44e3eea13acead1c9209d476543c181de09441dec2d70ef201da1ddc9b5072501b67438ef71ca23bcc0368ef083b326d40ec838e8763392c72a86331cad07660bb81d924d50dc648f8e3c801f00fc01e800e85fb03b40f442718dca0e52114c36912764d0a105c4010895006e00d8f3a8313128c435401ba4d20f6c2ba8645079e114c02b801b15d202b40669200823f1fe440689a326624dba00cc019023e2be41ab8b92826b2e5c5ce8b9f06a22e5208fc35d06aa2bda04cc16b02ba01ce25286bf00e5006646b833b0132047c09a80190d5a1b3441c880306c20d7453889d48133006404c811f026a0d741aa8b2106e205f63118b1c8297188c5bb41358132006409a8c5722f904ee049808f052904d619d811f813200648be86ad02762af200cc33b026a02642bc8c5b0132052c0be818912de1ab45028bb30b863c0c32484d30d921b348b68f0b106620e41dc804d0ff21f2c40681e521ea193c50882631402146c1de852f07f649bc1a38c6b14da08a477988bf147e1f4c1f6820b023e0062131c529093a14120c4c14b01321ab40c486ad0d9a20cc4068883157a170c8b68ba7096620aa0c4cf4304e230b20bec33b02fa026462b813482fb052c04c896f0312052c04c817d0d5a281417e8bb31402146c9778a6d161d06260a59087013105f63568f4312de05f432086cd106606246208c3d255e30b20c4c7f9019e268a0bec53d11a2433c2c6823d04121ab436688330ff238f455e40998132098c4dd409987621ab40c486cd106620340a5817d0a5a0eec1e0836106ba1e2c4ea809913961064311891914210f060be8a0d07610eee31583b18d5a0624366883302fa052c1dd826307610eee3fc8f4318e50ec6500878b0d5a1b3441987f914362fa2178d3a50a11062613181890f160bc45d986230c561ab4366883910061942178ca010d5a2282131c17d029614b42b983b0831305f40a5852307723d0c9b68bb30c8e42d20bec17d137605f40c4814b1e862b6c28d8ade82fb098c136818902961ab43c5817d06c20d741aa8c650d9a146c41c8a0110060bc44e78623142218ac4d4934513a90bc635686cd106620343fc884b0bae170c8b68e3d0dee0f041dd82f082fb098c3c5818902961ab43648a050a362804352849d0cba05f45d985c507aa188c2b4811d025628441a385c70d9a20cc3c0880d0eda106431b89190c9a1afc374898d26663b74119862b14f105f61318189140a146c50085130d5a1b3441982fd22da0ee4891817c85fb0d5c92c417d8f160eec3fc8e3d009a09b4536880d0fbe270c45f8b2b083214d424d817d18d1098e356818902963d0c13186cd106620341ae835509be0bf43da862313321f9428d8b188fcb2d3420c89190c56289a26fcb390a362cfa17ec6ad0d9a20cc3fc82fd0a36286c56142fd86aa0d7458942638312052c7a186ad04c61b343da862310620bf428d8b2d10ba310a17ec83910063d0c26f42638d5a1f9436685c310661fe4138851b04c6308a138d2f7164d062619d827103120bf41ae8c650f1611f431589d485fb09c4136818905fa052a37bc5290d5a448c1dc835d22da495a17ecf0510662034356836106ba0d543c588b31096170c37b8c6725de14bc1dc804d0776448c178c9cb08324d3c29a427185fa0624782883910060d7444f8271168e188c54f4271913e225c0c4835d05fa1a8c7828839100620cc3e5814b0d5a1b2429786230f6a0d1c46d84911fa210644368ef5171209c4215921f05e24cd246dcb6d148e4d145b8489f8c560bf244bc189112e052a17ec1890296225c1aa835d05fa2c4244bc35506ba3d0c58942fd8d5a0c64480418986760bf435686cb1072200c0c486230c5619422b4c56924b921762e392e5092230ea344ce09257248e217ec6ad0d9620c40c4814b05fa220c3da885d09221a242e38623176921769508b2a8f6b191c9d0476d9656257c94e87010f690bf67a1939c83130cec0a586ad05fa06245d986f794020c643c54189957a1ab436588330ff2062217ec26d02963d0c356878b1166319c1dc898f0d5a319c1dd92ef009a1b2c419880d0b8620c437b836506b622fc59584190a6a126c17e86888def1ab463383bb25de01343658833101a170c42e89c314060d5c97a8419093614d687a936f21da0a9c37b414b94de1db429a814b112e227c50483611402145c4e44897936e248444b476d8a6a27fc78389ff0a6a1ab40a586cd106620343b68a6f0c560d844ea878b11b6159c4e584190c4624644e8476d93fe1db45378a8b0d5a1b24584811d0d9a20cc3e593190976) (ReplayFast.packedGroup 6 0x16062c086ee91db2aa45558abb15662ac417c85c111a3145c4b948c1918223441ab8be091a311f47ed489f996e35f41298d4c90b30444429c35706ca27d232fc2e125a61ff2310c5610ee611f44f9459796f60d445ab4561938a0d6c58844db85c23e2a18cc3bf27220c6225ec1111e9a04444cd439184262afa15ec16709a1091e12582bd0721062636c896c829b40448d24123812202542b041118c46044208dcf4313750446310885302220f547d0812282231884429864709b6046c315824702361b0431088530c8e18ac26d824107b20f2c3c884f7022200cc0a6411182361b0442986470c56136c1ec83cb0f2213dc0c488590d461c042cb869f091a04441dc851302aa05c408e8ad1097a1b3435489a7133112f641987cb097a311c32f835506ae11f4596414d829a0cf41c19055052a0a4404f82ec831318ac31088530c8e136c08d8189048f1e441208c5b0396173c349869b0d32191c1238701029a40dc19e81af20aa0a520c4c8530c4218ac42c83b90f6a0624368411182220d5429e48598c4215cc62d8852848f0294097927c84830904123485389b60cea135c05504d51ee624e852910a5197e6268c4b272e2ce2310c4db2351165e20885f089b73b0c08d44bf91ea410225cc573128d12ce9c588ec88ff11fc495447986fa1fba21cc59913390ea609884b2860b14f41ac8596831320cc23c87cb06ae12e20bec64d0cea1dca0a0c6950311046e08d81410c5625dc4d68357113d05060be86a30ae6474c36a811b860a05041d4811b0c8e1ab435184db14ce10e40e586230d321a4c2dc88c9259a26f221cc6cd10661ee433883b9097e025c43883570872290225fc647052e0b0c311863b0b72193c25f44db8c560fca25fcaa108fa2a0a21cc47d08722a8420c8a968973281c4fb447f8cbe276a23cc8330f964f044b489ce875305f435181410c8e4dda182c4db0283046c471412d96e22d1c5ab86210279048e2bb81cb025a4f9a08dc11b02fa048c31588fb13ce265a091c17d0282046e31588fb02fa1a8c1d486470236048c9bb8357122d048e31589e10236144c0be88fb05e644b431183050a36324c6438859191d046e1d4862b11f6048c0e585cb02360d5c468411b8d5a1b2c41988fb05e60ea409181cb0b7e20ac2e586a30c8e27840be811b26ee124423c847d18aa21ec6294479990a21ec641412391f618ac091830586ae188c468412382fa00641dc811b13c20ea432392670d5a1b2c41987cb1e563f440918c4f18aa258435f887b18a622fc12bc2371201048e47d83b90d5a1b2c41987cb097e12e408d83050246124c7958411081a100c6f48ec708fe11e4869411b82fa00641d486470d4623ec4f086ad0d9620c43c388330f9618ac17986df14060ee40e586990d361a4c2e785cb04ae4f2c42d8291035e06c44f282d9023626243f74a0790661f2c503847d17ba3f445ec4a0798063f445f54a0386ae27de6048fd117e1245e31189170a3623424f2c6470b9e1c0405293ca93c3136c1d449df86ae14f226dc7b502f90ea647d83a909b6197e1b189de89b718ac49543a9875205f447d83630ae61dd435686cb10661f2c3ef8fcb09b6197c310897586ae2b321d4c8fb06c60ea447d862b12e9277e32f847d159d0ea61d4817c932f0d8c4bac65f06c62b3c23e8ad691f705f447d85770d46474c315813d13be18ac47d8975027a24ac311847d132d25d60a0817c91f704f4315817d0d5a23ec50687b512ea1b2c41989df0c46265c23e8b5716e22c845c4849117e9277e5a3887b140525d631189970a362d5c43d8b5292d311f44b48b5691f718ac47d897513b702ec23e898691f704f40be86ad0eea1b2c41987df0f9605f42b983a911f6261e5578359162123ee47d862115c923ee55a8359162d188698f86211e811dd6289912c817702ec55b436788fa2da20bec62b0ee605f44f0898706ca2bec09e836506ce1a8c32388fb160210643118775160d261e4f289bf13b6261c351864711f6277c20c86230eea278a4f0c9e102fa0d944d6c9ad160527860be89db08fa27820bec17d06ca25e48ab817d0d5a1b341b2883910064d141ab862313ed28161ab89f69407188c5a1417d827a275443d817d0c4627420bec35b02f92806208840d02f2281c6d9436786ce2aa24ecc36506ae27624ffc9bf06b62bda4eac9a906b628f24e7cb391fa22cf24d6c47d15f5265e5bd887b16ed264629c885293130da4748497986ae26aa21ed3d90879211e423899090cf12a435f9381256909068c8824110cd09ae28882d1019609aa4b7c2b305d918f63fc87cb0fbe18f247fc6ab11fd25b60638f5a8f23024c04780c501a21e42283c0c926250bc6178850692af2a043f18a7c8c7318e471e4681917e1af44ab866b12be2d14340495f8b3e156479780e092af1ba4375859d0ab23cbc439493b83f642da28acc1517e61454600491f94b6298c530835114b1245e1778c0e9203168c340434d8fbe20341a6931e85df21ec608405780ae0bba46dcbc3177211f45d4463d91b618f454d8a7f14362a621a6c34d1e19236e5438a8f14f639d454448d197da2fbc5f8887b172d23261038256917f0dfc33648b38d5a0be474b48a198262f9460d835117e1227e5ce847d1729225e5e08bb1177a0d445d5488397762fba114c5c7045217d243dce6325d2))) (q (q (ReplayFast.packedGroup 6 0x283a13fc02704123c2420f835717c609fc3688833083e0d5c3e5836d063227a41a944b9806e49d220fc02704120f9e36888330ff20f5e71e813c86db25fc0ce43538bae0d5c4504351897212fc7af427f833a175c013828f1d3e0b841ca838104fe1b8c87c427f8c860b84426827f26e90a3e110802684d72c6428d8b1283cb0434181419da35209ac0ce81a58aea1a9478c8846833b455c0ce828f06ca1ab42e183570e4226aa0cec353108e09ac3249157051e1ab41b689f323760d6c366883310721f2c3ef83510ee60794326864f163a391c2be8fb9033a06948b89133162e16643ae436da2ae0a3c35685c304d627044e3836d05f21b34419882b0922272c2b5852f0f090db698d89c1137e271c4e482f911a10d9e1ad8b1686a7126413543518c92197a153c79720150a564e5835713e10a3e4ec89fe85170d5c4f5428386d21e82135c26b06ca09ac114820906b6283c3568af684d709ac1148209125d09ae4df86ad04520824507424587ae1342117c26b171908a601391a88403434474e841483a31aa435689e281772b3c05d41c78d5e0f9a06bc25101ad01be250806e835f0ab40e8418981ea41b2096c39d1701035e22c8df6817328cc05c40279d86136c25e8351004e035c16f841f0cd60d4a06bc351004e12f426d8e5d083e19ac30280d7013e192c8e18167105d009e1a8837f070212f4114811109b60a3c325812d05860e34145841f0be6391c1a980d3045e0db423881890b2e009c9478ee5048a008401980370402031c1f093b902b2221c68e8d691a0a34b46c28d870112071c15380f51249009e08884db097a0d44147812d050608a4145841f0c96391c1a9836d045e062436688330fbe034c2be86bd06fe0da42df852b035e04e4013836706ae247a013c13d0ffa22cc01342838dba0a0a0d7c68d0d360a5436f80a5035e06c43c940279602236c57d802715f90d4e1c086050122023c8cc8d6a851715dc8598283851609de2ea81b6845f1afc9a8412d89b60d441c087b70222136c25e8e5d06a20a3c3258605083e08dc1b68189025a0e5a0c4c6ad26360d5c09a412d86a2044426d84bd083e0dfc72e828f0c96181435e8e4708e20db411b8189251e14ac14886dd0afa1b34096883311ba18f20c4cee5048a0624148412d822208a426d84bd1cba0d44147864b0c0a107c11b836d0d9a20cc3ef87cb0c4202947238471266615f41bf86bd08aa4a3c2df852b0ba20a4409486dd04ee06d40bd8195025a0d9c09e8283045e2c0420c8afa845f044436688330fbe0d9c4188787045e05b41a9436786ae14f440543538f1a1fe40888369027a1ff417c831106a60a0c319863b049a38f44708ec885071f7c2a68367167908be08886cd10621e1c41987df0f1a0da426d81970712373c14181710a26202c09e88030ffa18ec11788b3059e07047c0480b86ae1c844b3888290070da409e87fd05f20c441a9863310f11ff658b8b131636009c588412d914231841ab812c8f6f15dc7a285391115188631082968c97499c04f86218dba46642eac1bb02164ee2147c351097a08a408884db0d9215b414782df0c62391c2ce860501224072147c4db0ada0d441bf84bd1cba107c35e8e470b3a1814933937f013e1b64379828e86a312f4114811109b60e5416182df05b20d44326897f0c42192c35e83310baa165c3568135112e1edc2d1835726351ede488890b122a009c483464b8222136c11484bd072a0b641a8897f0c9a0b0c9d885d50d4e165a310c621066219ac2cf884906920e4a310c66f276211bc23a8695270d1756859828b0a61165e31d88a106ae165c5c145818b2a267a2b0d12d12ca435a25ec2290222136c32590b3097a188423444bd92fe136a20fc6c9045221621a8c6c9022225b4114cec309b608a432182e1107a499c1ca8381109908a62b084db083e193433284bd0452261436a88e30d9a245c41c813d1266200c3db42298cca216c333837701923d0c2ea83510dce238c4d28228883f158408884db0b0212f43fe880b06c60d5c5678ad527d2107a405d31b027a170c36a89870176238c9788aab15662ad417c880a8ffb3d0c310c62106a30d8c1ab8acf158e0d445644621827a23ec36a935d11c5160608884db0ac22a74234858111c6174e109836306ae2b3c56a841f883e2b2a2c0c13d11c64c6c978866111f508a609e86d512661b34978883910622aac40187870451158626d85611e7226844cf45619e7216041c0899f0b2623d42e944db9d861ff426d89d910a6136c10986ad12c1136e26d85610c4125ce326896da4e21baa4b4c1bd0b49165e2cb8b468ac31ff44298561042624be49789618d9a20cc3fc89479c7a455a497c6ad13b1158626d8853128e1934423813d125e3bb498d86cd22da20cc406936f08621582497c92f0d5a27fa497c6cd106620e43b987f92376079449786dd20261d724a3cfad2636214c36688330ff204f43ae892f0f7646ea497c5c31436234457d82f916212166088863090a70444331c8532359136e42384db0cc61ff649789d48cc7211c331825b0ffa216410990f90c9a18e48ab485990b21ff6088884705c246b432189470c9a199409e87fd10721b3496a932a928f43e4423492f86ca25e248bc21325ce24ba480cab715661f8c55a48fb956e2abc1a88ab091eb0e3481886dd0cf5) (ReplayFast.packedGroup 6 0x3e46f584031db2010c2188187073a1c141e382530c71202e07184830862200a3fecee108b61ff472480f901f637ac767880b0f163b7420184651db1202e6f58ea701c6201a3c5c0e3090610bc3c5480780ca1f0c3df870d00c2000c03c478b8a1e355c4778ee30c1a3bec3c58ea88ffb1ff4753480388063b623fec0871dc2116c40187fd00c1200e07187090f7e120c21b8ed9080a3fe46f547fd80ca02146f547b79cde1e863798edc8f27068c7c193e08f1f1b9c76b478d82c639fa3c2c0cd085e10cc9848edc8ee322340b48e6e8ebb0b240f446f788063b6a379c19703363a6408592148d0b223c74c4681a0563b5a32fc6c51bd5192e2ad81948c87207c86645d98f7e1d2407785af03d20b3486e40cf819e1762052c0a5052d19061dc88bc847b08f427289048c7b29441b289b28c6730741ab8b8a8c4303b483445fb81da285200bc55b100d001e23385fb1fae46f400b8007284a0faa2f8c08b2121176e2ed92f8843f24dc10f45db8bb6490497e8ac08bb72a949208af48bab1a8c98245d38676174610e821b007116fe48688428b2f29ac528455d81da01fa2a9c46f0ddd1536035808d08be3eaa126c29d049a47f229ec4370a5b1c7c3e487190f3a3e9c1cd832d090a0f1c2f9867127c514ae08483ab084506760ce8553165e083c57044ed80be01645c644eb8aee44749b1895b094614b226fc35d042629da26dd339203d13462478fb0897f191492f44bd961a0d745d244a588ca4da4457449b886e3c54196446588ae10c44204447811638da210c7330f46138423292a72415031e06381fa81b7036c06482ec883f2e3414880fb12dd037e06f900687cf0ecc26643dfa12605ba1c8c6470042087405493ca86db191c2e7821b0be10d4e34c83df07650c9e32d83f50d850c1663a93c285b70b6c1c88a3885b7084410a8a4e857346942154289915a2c8c1b289fc84ff09fc5608359164509fe1b184ea84d72df48c28b588477081c28842178aea1122105c1991fa507fe0aa925106fa3d7419981ff26924fe20cec5d717a905aea1180288127024c047829282a700ac00c4135934e26ba094c129025f146c95292a904d504a6932926104d50466203861c81833d045ad40a78b3a4f5a04cc579243a06dc09493b88057067409a802b18ba067401586a5026a029c1ca8579211e23c404c90b2814f0674015813521660e0404cc579026214c40da84472786486a015c19d026a09fc01585790c9203048c98f1901560ae416f9141036e026408581190c0a107a04cd141023a0db411d407388e211cc377402b833a04d424d838110a2029c039802b109a02847f2402b833a04d42bc80730dbe029c1cb85d70442126c428838106fe09fc097802b023221cc050921d025202647af41198b42433c3b88195243100ae0ce813504fe126c1bf838110a2175c11080a70d9215e403986df025e065c182914700564874050811910e500ae1cb816b005504662eb811902e20a2420882168233175c20680cd06a6112421081191ffa391c318412f872e15e40cb81b51e5e15744a59341023a00ac1b685a30ee24862015c39702ce0e24097802a80e706740538397093621441c0827f026a15e40a9921d036e0574094816702d63d7c039830507ce20bc0ecc59d0cd6391a0a9c1350db2067424d885107020dfc2bc85d70142111c221887302a612f425f81b482a7126c0ce8135014221cc22184470c82029c1cb885104fe15e40a981ab060a07642ce83e70d024e1a0ecc27f093604d4320819d0142029c1cb8579088e21cc0a9914703561b64221820b02e205ec9dc803322b20c1436485d70c62102c335928f0b7e1b4441987f903b1082e0a985130da220cc3fc86c902f6175c31884070d7a19ac9a9859d0de60c9c2df81d98bb6238c10882131201054e364819d0bae06d44a581670c620fe420a40a78bae088424d885107020dfc13f819d026a15e41c680a70dbe3c440608d2d1a86054c10580cd01423cbc07e8ccd1eae113c2068cad032e1a1408588d528363d7c2ad84df03b1082e2bc80c10dbe0e341bf887305d642ac23682db0b5e10346c540a78936067409a85790db243147978381014248740858f5f0c824c4405386bf0b32129454e84df0c1a055a053c19d026a029c24d85790db243147978381014248740858f5f023a03f43209311071a0b0c428837f04fe07641b683e70da21af42e8883912561c0c33a864d1c8e257c2ad820b064d12fe35f85a30ee2137c34c869d249e056c2768414897b382411b886f22a21bda24dc27f033a04d42bc8395097a028425f864105d622fc15a90c907ce23742e989b687cf126c1b184d107cd126e4c286c90936174c47644d18422238a25fc0c11ffe1baa25ec19d026a1b241c985d704fe0e541618579243a06dc08e8129083e19044788f5f01320db436888390e0624ac4b98674883f030437681d71ebe156c22743a98972108a1b6c8dd24da26da11dc0ab04da065c11d83a906da318a1d4c40d104d0db665b882919a90d4e98e80e0825f0e5c0b5889e8057343c65b8d4d005634da053c12f014d0c664ef89b68513088469b8d4d1b5e16b40a9427f893204d60ce85d7004e0a3c92381350d4a15dc859905b05120ea209ac02704120db413f831906ae1e3c2eb81350d5a3c2c8b785c3077e2fba18cca930d5a)) (q (ReplayFast.packedGroup 6 0x3a9c2d780bf1db202cc197811500fa50e476b870f0716070c835432f9aae117422c84571dc63b6c76e84f909fe10fc88f407d893639242728edf054e37ac75385af01f63b3c03d8115273219cc03e41158166134c05f8ed91d4e0a9c6f5807b018a355c01f80411cde3ab43a18edb07e239fc28184fb0a5502ce05f8ed909ca3b7c1538deb0936392475385af01f63b3c032807b01c603240628d570e863b6c22c81151dc60a8433988ef069e4e643df8e7f000600fc0208b790fea48ec7378ead1dae06fc084832f1d320eac2118559016504563a18edb08b2126c72484e51dbe0a9c6f58ea701f63b3c03d811528721574001878f0bb301940e18b790bb1045624d8e4909ca3b7c75385af01f63b3c03d80e30e1e1d3c37381151dad1d0e40180bf89ca3b7c1538deb0936392475385af01f63b3c03d8083282e1c3c389874f0f9223bc2328ee31dba1e2c05f82fd0e4f0e2c3c7472588ae3b7224dc49b1d4d184e6ab86de89370a9c6f5803d09ca3b7c03d85af28721c2c38787130e2e1d3c3e483411d32184c76c8725085e10cc24d472581c60324446809b090639bc22b87a08c270a9c6f584e51dbe00f4a1c87130f921c2c38b85af00f6032421b893f08ca22343db460b8de639ba153c4e51dbe01ec07180c901f2392475385af0c163b6421b8613032e068c0cd8e6f1d321bcc1698edd0a8a115c15388ae8c2703e4724860b1db210dc2728edf1d4e16bc071893f0e361c7c3a787c9090602fc77c460b8c16101476d460b81f239240438ea701fa3b3c2728edf00f6038c3058ed90e4a10bc2198edd074e476c00b85451d32066c0df87270c26060c73781070cbd1c9e22c806b0b5e1d1c3a2873f0f921c9c3a484e90592079a392c4591d4e03e472484e51dbe01ec5b787c30f823e9c3d88717111a39bc191800907d21c1626c865f82b639fa191c0f91c923a9c4468e6f01c6032404d8323032e066c2a2863985a63a62305cea701f2392421b8b6f0f863e9c3ce896b121e39fc0ad8e6e89cb01ec2038edb017a392427286391db210dc75380fd1d9e197c771860b0e51197e0358459086e1e3c75380fd1d9e021c5bc87150ee118e620784e48c171f0438b877089cb01ec2038edb017a3a9c0c2ce491bd600f422c80e30a8e08fc38c87430e9a1ecc3e181a71db206142418341085e10cc255ce990937479c76e418581c6169c2838545064610cc76e855b1d32066c0df81e106aa0612191c0e30192223404d87250f6d069e0d388d4847f134c27883f11cfd02f603d8407010602762068ed8810703ec76780f91bd63b6c22c80e3019a032c02190d500f217cc38487130e1a1f2404186710ce619bc77140838f461bf42698ea701f63b3c22c806b01c629942448edd0b4e080c74c8089037e2de40418ed700fb1b9c771407b80f63b842d68ea680f73b8405e8edb00f63924753808700d6116c07180cd00fa01843df8483085e10cc21b8edd26123b6203ec07d08b6126c6f580fd1d9e0a6c76584ab0f861f047d387b10e2e027476e839f0866254c191841b09c23a642a281951cfd027611f809d09ca3ab211fc42f086e08fa255c0e3019a355c2418489085e10cc33884ab1db9126e03e845b01c6151c3e18483085e10cc21b8edd047f3b641d3889280fb116c0718ee300fa3b3c07e8deb047e3b74219860b090508fe771807d1d9e03f46f58ea700d608fc24d883f0c17151c3e1449b80fa3b3c75381c501fa37ac22d80e3019a195c24d8ed90a8e1f0c3f484830b1210bc2a291b28a8f1c34362423f9bd63a9c04380610e121b1203ec08700d60a8433981891d4d01ee05e8edb00d63b8407d8ecf1d4e08fc76e808d00f63b8c1508673031101ee76e839f1d4e03ec76780f91bd601ac770864d00fa01ec76c407d88b6010c232843121de1f0c3e0887d04a61e743d8829b078e18e4382407b9dba023475381c501f63b3c07c8deb00d60334065807b1d960a6c4c981890be619c4337407b80b23b7475380fb1d9e03e403d807d050a48b203ecdeb17ae01f4756407b838a01ac22d80e30e121c3c389807b0e9e1f243ae8488847f03ec767845b01c608fc38487130f461f242a3848311de0e6421788931dc508fe75381c501f63b3c035845b01c603346ab823f09061224477842f0ce23b8c2558ecb102a197c7d3854689573bec44990e30c1612aa32fcea701f237ac00494388a8f03ec76788ef1dc6116c0718483085e3bec24486711d4e071407c8deb019a03246ab83e91036134c27085f31cfe438c765872b0f3616242a293a7084a1a7c01a86c102b108fe75380f91bd6038c40380fb1d9e0334150829b1dc63b2c11f8427006e4e3211fc0fb1d9e0a6c76582a11dc603e411f8dea817b3b8422d87fd0a8e3b741d680bd1c9203e407d8deb1d9e0a8414d878b1dc63b2c3e188930e1a08fe051843f047e3b645eb8186817b3b843fe85471dba116c05e87190e3e1c343e4878b1d9e03f432f40bd9dc21ff42a38edd075a031405e8deb01fa3b3c75382a105363b8c7658893085e3c9c04e888d0ad63ab473793f503f2265205ec5471dba02f422d80e30d8a1c2438987e70f92120c217850f0a8a16222a3c45b10161f0c3e0870d0f3a1ec438b85471d9e03ec07e865f1c91151e14f82a105363b5c4178e49100622bc49f85450a8e065c5c78e98905f) (q (ReplayFast.packedGroup 6 0x5da0afc15f080e3b6a0d3c19703cd02ce238820303ae3b7405985a482bf10340af8e7f1d4e05a46f583f109c23b8422c80f50a5e000c76c8043282e0e6c86a87090e161c3439981a71c9208fc74c81ab03fa080c981904705a108fe1f884dd09c6070403280f50112041c7c886f505f617244158f1b0f1239c41884205905a1bf20f4c0f50b5a10843a483b483cf000c217843703130b44724416b85320b241768ece828f153480d82990cae3b8c37393b0822b056c6f541138a723b7c08981151db2448c0b58edb082a1c140a3416b881637aca0b87130f92045c2328edd1d52143c306842f1dc6117442041478a72045476c8edf096205ac76d840b1bd6505c0a3870e82d7045476c85391dbe12c437e81470f51045629c8edf0962000c1e884c3079210442018deb1db60454724888905a10456362870f0e261d3c3e4816b09aa3b8475385af06822dbc74c8433002e3b72089c49d111214e40898edb210e134c76f84b100060b4472481151db210446f5816b9f3a051e3aa851d022f16bc75341158dfa012421b816a8227421c25880030816100c6f58ed922460ba402194170a1e0b443858edd10ee1d4c1ce83c4821b3a7c1d440bf81d63f0c04d4083886e118a03dc4330905000e05f8e4901f237ac03280fb1d9e000c7708ea7038a16b4041845b00f6038c06481131d9604341428bd70aba1c2438787130e9e1f248a881e9107e3a641648880822701940e285ad08b6022c14d872b102a06243a7870d03d20b342ae410d80f6032c08640bf80063b8475381c50b5a116c071811309061f143a781e3017e39bc75380830192065c0cd8638822710dc3c28ed8817f000c7708ea70b5a116c0718045034602fc76c878526aa026a086c20504c9020e2a2808302263a640868e4903363a9a086c00300f6151408988a31d32020c0cb8ea7033239bc0868cc88227020c0cb807b019229d2041c0831d4d02fe21b9355127d020e0018ee1038a16b407181e300063b840e285ad08b61d24023c7e70b1100b60358eda800701ec07180031d4e051c0168ed9008e37aca0b80430e121c2c387873f0e2e1d3c05f8e99010624fc9f881e31c92169c07d85071d9e15141c581831dae041c08a4083805a3b640238deb282e1c4c3e4870f0e9e01ec0018ea7028e038c0898e4901f63b3c04185070b4e23bc0f487271dc5020e0898e491d4e02fc74c81991cde01ec086802d0106263c66440bf805a3b640238deb282e1c243cb808300f6032408b818f111e02fa089c02d1db2011c6f594170e121e5c0418ea700f603240cd81131d323b7408b818f016715144574047810600b4753807b019203e472480470336068c74c8e6f022e063c028813702d2448a041c02d1db201ec0018ea7028e038c0cb80831d3202cc07e80f91d9e39248cc8049086e24fc7ab871b0e3e1d3c3e487291dc61b9c76b838f07160a7c4ae81e7108a16bc22c8edf030b102476d40b381063a640cb802d1db201ec0018ea7028e038c6f5941700862354384870f27e2392439f874f01f6078c76785a70716141c76b85450ebe060c0838e7e8107065c0168ed900f6000c75381470d2e1a7407180cb1aae02cc6f58065282e23543868e4901f6020c04f80a11d9e47e48cf8ecb1dba115c40a40b3832e011e0168ed900f6000c753814701c603f407c8ecf1c9210dc49f871b0e3e1d3c3e487291dc61b9c340402d805a37ac023840f1dbd011e0168deb01f2392403d8ea70192011c0cb819b14ea3a62023c02d1bd603e4724807b00063a9c0a38ef90ea21f240598047074a0e9c76d8edd08662dba059cea700f6000c0a385af005a37ac07c8e4901fa3b3c05990c2828f070c0e08ed7022b1d7c73f404781f2392403d86970d3a03146ab8047008a3ab4737810d0ac900b603a802d081a05da089c1a30c1500b603a80651d4e000c03d80e301921d7c08981591dae0bfc08a8e6f02f200fc20080791db61c2422c818501f600b47678edd011a2de208ac07b00060324089815905fe1d7c76b8ea7018a01740af91a309ee3b7c76e808d08ae04540cb83c91b6504560e1907b1df217643a68ecf0a8e03ec72440bf8a8a08fa059c07b0d2e1a740658d5704da09cc059400380f6134c0018ed9022a37aca0b87090e1e1c4c3d187330e9e1f2437e8edb09de140476f8e7f017e0aac76b8e99039a045c0a38ea6847f22bc76e41478b5e40842328197111e3b7208ac0031db2134c07180f9022a39247538edb09de140476f8e7f0b5e07043c98e6f00a2051c38c871b0e6e1f643a782ab0a3a0ed474c84b1032e48820a3c93f032e066c9148e98822b000c76c80f91c92012421b84d30dfa1e943d887170645000e00184590ded02ce8fc8eca8007000c76f840f1bd602cc7534003810a000c269807b019237ac75385af022a39fc19481130a0242f476d805d1f3a1d3c3aa851d0962051c0df8e99236245420a3d0651df1045675385af01c607042c880bf89a601ec1558fd51d31000e7538ed7017e37ac07e80031fc902fe0e180031c92021c26980e300ca00f40598edf0b5e01f4a1c87090e1e1ccc3fa874f06de0d0481081471d32065c8668e7e8007038c07c80fb1bd63b3c753838b038602cc76f8f9700fa000c2ec40b389de08fc76d407d8b5e1b4a03dc0e300f6139476f82a71bd6126c72480fb1d9e) (ReplayFast.packedGroup 6 0x25c00180e726e209d2041c411002b3b6449f87190e5e23546f580011cde011404e8edf002a12d40418125030a24fc38c879d1f4e1c5421b808700d60e6c37e832d078e1bc4357820d05ee3ec2041c0011cde040c3c64015927e1c6439780eb008a020c00a8126813b24fc38c872f01d612dc83380150105005e07580011cde011404e8edf002e3b6425b893f01061c6400a814e802f005c04e8edf1d4e16bc059816a802f027476f8671000239bc0228edb08b202fc2198edd074e3a9c22c80011cde011405f84331dba10bc07585af09d21f143a781e30682071474c80171dc1027604e81850ce20004737804508b2042c76c8437017d042e207809d9bd6235404e40e79bd63ab47678bd704f10396079902a8137187c997906680fb1354270878d1dbd01460008e6f03b6075c73f8ea71d3206641da40098a7e0022014d4171fee1192004c001081605e2000c0010136057c0048ed9005239fc08481e72272056c6f580e500f900a60738deb00a2042c74c80291db6002476c8d57022e505c22e87091dc61ccc30c84d30555039e014818080a304e404d800101ce37ac02887bb026d039e0af823e80fb33247244055808650e2014c00902be3b7c04d80010b4e0154258856f0992043c0148e7f09b240b43ea87a30e6610844a982ab1dc21a1476e402980020154004815f224612c476c809b0b4e000c9438ea71d32056c6f5804301da01e4385870f0ea61d3c0148341085e062202ac09b00aa3924073807d1cfd039e07380030136015472493030c9200042b8815f1dbe002476c84d90892081474c810b111e431a073c00301360b44724805582be3b7c0048ed9013600042d3845903ce03ac08b84831bd61f0c0ad8fa712d639fa004c15f0002050c2018edb00123b7421d85ba8013026c001814311d63924000856702be3b7c2d3845f073e01546f5815b1cfe136475383e90382039c00487a9089a066c308874f1d32335c8f982d306de075476b405588be026c001814311d6392436287130f9201520a1c15f0b7a000202ac0010b4e03c40b480550905039636287130f921c3c3a780e5013600042d3848308b6115c7708edd111e050c74c41698136000c16880010b4e03c408a415f8a7e000208bc09b0002169c0f394171fee210204dc0010b4e065c04d8e4903563a9c74c81bf022e3b6407a81e30e9a1c34a0b8deb02be05a476f415f8eea000208bc09b1c923a9c0d58e99037e02240cb80010b4e03d40f1874d0ea21c343e4815f1db601ac22c9069022e37ac2ae922b022a12241638ead00ae3b3a08bc15f1db6116475380010b4e065c07a8169022e3b7a0afc15f02d710146f5415f8136392475381ab1d3206fc00085a7032e03d40f1874d0e1a000c6ab922b1d5a3fd49bb4115885e10fc3928482813700040cb85a701363b6408a8deb1d4e02ce07286c501661c3c770874f13150456753800101363b6408a81691dbe065c2d384051db6116408bc65f001307041da84d900121d2204dc09b022b039c753409b81363b7c0b4819711aa37aa04dc09b1cfe045c08a8e990002169c362870f0e9e050e1a08ea6822f026c73f8109032e074c7538117086a3b740ad8deb0656337477041178092044c08a409b800201240cb85a7086e026c38d874f076a3a9a089c6c501ca426a083c9b704d501f60848cc880f70a64070400182be3b7c08b800080ab10cc724400180aa3b64208800080131e8c39983e9002a050a000cea701ea000477080551db2057c76f8deb00fa002472486c5016605dc38981db0f921bcc76e845700f5002607a8003011e4c0c168842f087e3b74046845709061f0c3e0870d0f6250e403f922b00123ab420e8faf050a22dc76784c70bb23b5a03ecdeb1d4e03d40008ee100aa3b640af8edf032e02cc72481ab1d3206fc77c874f0e1e48ac756807d02ed02ce07a803d0d8a1c2c38787170e9e026c8b28341085e12aa03ec109032e37ac0008ee100aa3b640af8edf0226000c6ab81ab1fea3a640df8ef90e9a1d2c3a8874f0e1a1d043e49439000a060c2a288111e4a3b6c7ce8b6f0bda134c21786d70442031c02b88d28003015476c815f1dbe01f40cb80011cfe056c6f58ea70166135437b40b392921d3c7ce86f68003057c76f80551db202cc0008dea816701f40cb80551db2101476d81e91d4d01f603e8ea680031bdc07881cf0002108491f407d82be015476c807d082205da03ec1c501ea116c0af8edf0b52015476c800302b637ac03280b3107e120c338842f1d3a3924043803d0d8a01f4384838902d60182059c1c501ea1f0c3e288070e1a1d3c362807f24560bf472482c51d5a3ebc767405582be3b7c02a8ee10b52116c75380b31cfe056c6f5941706561c4c0cb87c903ce2102059c45b0b52135c2c580f50f361fac3e287510906069c1da40559d4e0ee40af8edf0226355c2d781071cfe076c0ad8deb082a505c79285010e121c3c2a2879721021d3c2528f1701663b742848e99075a3aa42ab83410c0e392402a84f6820f057c76f810703ce09946f582730f862dbc0c0427382be3b7c1328deb1f4e25ac0c0c40b1db5041e0e0815f1dbe16bc08981971df21d343a58fa70e6e1d0438b896b127e3b6c724847103563a6408382ab1f2206048ff8f1709a615142d281dd1dae0e4c1b58c3284cb04e40af823f80ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2027c453015a4acc10b40478d561ef420b8f2c805b08cc0004013a622004a014c60321f1007e5228211156500562b885730451004e175860521510036575905680170d44423400990ee2a141198bac80070a2c4e240019d4e002c2d680f500123b7423080011cde000c76d800d1db2012c1ce84310052120c6f587c308121e744748ede801b1bdc001c09d1c92002c2d680f5038a002476e8003073e003476c840d1dbe1354a0f87a91f4e1d3c3e1802d1df100360048edd073e002c2d680f508c210c401484831bd61f0c0068fa7283d003603e800b80123b7422b80131dc6003476b81c3002a3b7c77080091dba02340008e6f0006002c6f5803f01da50e4023870f054a1d3c42f85af00a1002e0098ee3001a3b5c00a8ee10002000c07a800b009e0a9402a885e8017005476f80091dba00047378067001601ac73f8edb080a3b6425b801e80ab076c0b9404f9dc2004c7718475001a3b5c0e180151dbe002476e808d000239bc00187f50e920274724808f009e066474c81d701c20ad4767838b2089013e0e180091dba0234800401380260274724404780ca011a009c00d1dae0ab40e180091dba02340008e6f002637ac032803f01da011e7b294388027004c76c800d1dae0ab400a8edf080a3b6c03581c300123b74046800301ea16bc9e290690f9200b60cb81151d39004e00a8edf00123b740008e6f096e004c033800b1cfe007e21880091dba0e740008e6f00960f143cc879f0f2e1cc420d81270a8a065c0cc92871d31004e00a8edf001a3b5c07a80091dba02340e182ad003e37ac1ce80011cde12dc0258fab0e4643a4397879d0ed61d241e2842f086a392402790d12792065c13680e520ce3b3c00991771ae23b2a00fc06501da3d9402a400d802a3b7c77080091dba00047378003013a03d42d78e49011e131c771800d1bd600fc014943927323b6438487130ce601643b487c91d9e0454058917700ae09b47658ead03e235c2006c09d1c92005476f80f51dc2002476e80011cde003476d84111db210c40168431121d0036001808f098e3b8c0ee80091dba11c4070859b05663b2c7678673025a003200acee1080e3b6c0048edd000239bc206853f002a134c2788953016639fa00aced900123b742038edb073e117c07a8431082637aca0b90d50e121c4c38685f30f461e5c3e488af083a12142a286710c9e3b8c370847512d2051a004c0011cde3a9c00480871c9100260418ea7002a3b640008e6f000603d400480dd08aa11b47708061038a16b40f18197033243440578e991bd6007ca0b818f0e12151402340099d4e005476c8009000239bc03d809b09a613bc2788edb1cfe116484180b39e464f8204dc07b1d4e00240008e6f01363b6c287919f0a8a102474c87351bd5026e03d80090002026c6f590d1016616cc0da855b266502ce04d8deb21a201ec0008203036a15b4214409b88b2005476c839b00d601ec2be8ea701ea0004737804b082e505c86a87090f461cfc37e86af0136169c1018e99011204140df81990e5a060c82786f11dfa125c17a85c91e6d026e00a8ed9282e1c3c3a7845900d601ec75380f5012a0004737800300a2038414c809b1d32156c214409b811206fc0cc862080f73a9c07a80011cde3b840e285ad207e018600a8ed900121d3438694171bd6061400a8ed90e9a1c34a0b8deb1f4e3b8403e86fc802f116490584e10e7a1eb48414015881a002600b809b001200362028ed88013018404d80151c92005c027807b1dc2003474c8edf000239bc00180af087e38fc76c85a9096e02dc28e852109a61b2400480b30b7d02de0008e6f020a1f5c7b8906701670664753409b802a392400b804f00f63b8476f80011cde000c76d84d5013602bc217843f1db21bf4a11890e813701ec7708edf1db6005c0008e6f001a3a6408281970136104476c401780f63b8420b801680f701ec00a8e490107110c220861280f70004737846d001a3a6400a8e4900f6008c02784251bd6151439a8ea680f73a6c76c80151c92000c0578061832e3a9c0008e6f1dbe003474c8105037e0c92006c00d1dc2156c0eb8061032e0642030cedf002a39240068ee108da156c8da8ed9000239bc25b804b00c239fc75385af0cb10186006864b1dc100b63ce87c316dd003600a8e491dbe105c0008e6f0b5202dc75381c5016603d40f1874d0e921d4439b87d90f92260473f81d3001a3b6421f883f084e11ac0168082801b03d42d481c503c61d443e4874d0fb21cbc3a48095082e0004737800320ce20fc005800d010601ec03040b7802a39240cb8417002e434422087590c92184a00bcdeb01e2005a059c5ab000239bc1cc83a7075a3b6476d84b709aa02da00ac0011cde06a400a409d800239bc043c1a30029005e76f8edd000239bc6f5803f00ca16a422d807927321c2438787130f461d543e48483085e020c00b8ed90c3e4ae476d40838fce1e8c22d85a91dba11ac2378edb1dc613541f785f9283e147c32b86cd0b0a0e84440854e802f3b7c2d48deb08b60004737803f00f21c4c3e48483085e46cc2a28deb1dbe0004737803f00f21c243f385a908b6100c76d84d50b0900560008e6f002a040c73f81051d32025c3214015802a005c0008e6f008a020c6f581130d8a20a4217870b04da3dc409384b1010e17b4113408784da) (ReplayFast.packedGroup 6 0x22c49c894f24a22674326857d02671f842a840d5818a04cc06a86ad116a0d5c4814133818a034c06884390257013c36840d581a61b3406240d3825620cc06a80d2825720cc099818f06ae04aa0c7c8a506c622ea099c84f0c8e1f7c044808d21661ed40998357126243ac49c41338112023446790eb11b1035640690f501a904ae1ac889c821b11f402540c5818a043206ac0d5129d043640988c301cf0d5445d40d3928a0d5c47240d1924e0d5c46140c5815a23f41ab895881532c9404dc3551621023e1ab835d1789017619f81fe805b0de41bd40239fce0a5a004c525210e12743528f4300ba148c92989d7131e1b74095808f0012024c01687b906da1b7401186bf0219008e35f8022805b1b741fa818909720a5c0c882008013026c1fd83f5093a19748438f4315e2149402e89d7131e023c09592530dba00741b9800923a20b84062802d015221dc4308365119502a611481530ba2198a016c01d0c6602a444c802d1245031600482e10a4a474404d83fb07ea017400e8349015318c41b687b88013127432e90871e862bc402e92530dba00741b9809b07f614944eb898f011e04ac352801900121ae4316810d004500261a3800881371274292805d13ae10540ad86bf0a19023e2879333082a056c927405d9e861494843805d0452023c8e88288811f3d0c8d4405d87aa127432e86a520e61ae47a1801d07aa016e14481530cc5007632d815500b6034c00e86c7093a1a9415b83f51275016e32d8403210e14a47a18155003a1b1c24e86a52226132409986dd0276144407382070d85008e011822e80b3026c0584023804208ea00ec01d05fe17143158059064d00767a1801d06020bfc363849d0d4a14a413189d70992043436e822e803b0c0417f801d0046023c02d4023803a0bfc180802300b7068c01c40238046016606880c50d8e12740aa82b71cba11e4176402381a60bfc2aa8225003b0bfc011805d00be0164276801d0dba149c0dd818e8047127432480a904ba016c5c6401d8046007424e88c70dba13b43dc41a7a3a246a20d1c3a50cb5063e1148288831317341db40d381a60624462892881a7062406980d124a2188c315866e83131b04315862303120df492887ef057e0cfc19941898312063c315862303460cec0e586470d36090490241a382aa14bc99e8189031e188c3158383070a03843378085082a42c436086a309f2232419d864706da107a0c7c18f06fa06240d1836d0675026e1ab809a8347068c0c7838507060554297933d01c202140b841a38d821a8c02d82e30a5e4fe41fa84f70bc61a7a0c7c18f0b961f420c7c18f00a6016c0d1833f2799068e10e833a831f063c1fa84a7033314bc9fc4191813e03e42bd85250829063e3518f5909ee00e40fb920483131b0435183cb07b213dc0c781890bce07ca0c4c62d07a606241ec83cb09ee44340c7c6a30bc23d641e5837d0c5a174c1e9818982222cda0c2c05f00a610520c1cce90dbd060629e90ba82f307dc458417386ca27c20b5c0692075015602a8b88828f0d5c5fd401f828e007c5af41478426051a052c647094e12a42e880a5007105a617986b10f0e1fb497283150c02123409c848a82bf08cc17986b10b82084c13e87f710021e1c3f6876706220c542ff873904aa07341568655059e00420a7c3651409052e2638394809f013c3dd814b0eb6052c28b89ec82971dd4027c04f063102be4ef8106809f02bc28c80b2803715d4037801b07b619140999123009d02be0578921029502be05781530a2631ec50c8b5f0d9a0d8c1b2883315da47043ef857707ca04c43308c5d091a31c40da882318a1051e1078aec822f128c25085d1022d02be2898147067e053c0a58577015e0f920a7c131029727cc28c875a828f051c09891a8828f0cec289814b03be051c088864707aa18ac10d821d12e20f9a0a5c14b123a0d5c1ae8bc88297144c28c86ab01620d7492d8c4525a2256a0a3cac30a322b620a1c60301c21bac159867a81d703c40758db6824f390c2188e44824b082c73e41178fe2044208ac6ad2649044e01e8112821f01a4223410982120f3a022c03f0089029e2b580a6821701445c840e7894e0eba072c04113f6093205fcc91177d02ce0588357009502c60588b7d255602cc5bd862b013a2dd2059c0b3027902de1b485f4816702cc76192aa8167292405b8b7d01662dd4581887b029502de059862d16e902ce955802b16fa02c695580ad868a150c78b409d9d8600aa025c04b01362c64056809d181902be18281b4813b0274530404b80963052056c0ad01372c64761809a813b1b2404e8623181d027604d80af013a304a057cc15173a08cc05d92d505c220c41418394813b30541778b9c8097012c04e40ad963200ac04d409d9632026e1ae8bcc8097150c1a28a611e9e186c5ce8c0f046600049258246808b01140258dba810f11c487040838c2e44c48eb407d9dca3d8c14840098c660024000407b8bb6350a030cce1004a353202acb0b0466293a028c13d164201445ab806116e2124402a86a3163e1dcc55f85d50c8e2d1c496937716f6289c36888330fbe0d342a48eff0c9a15f482b8b6480c3015449586470d4624f43b940578ad6413202acad11706054c19f8b8309ea054a028c77300a22e0c2bb8c5b125501460288f4316c901469ac86ab22da)) (q (ReplayFast.packedGroup 6 0xd2c8f640c19d8600a4005862b014e1b8c35f86bd13e61dcc02b86e5013a191c149885b18b603541ab914b0882181423b83e30e760d944f740a7805218ac34986bd011a015c2738f888143105c05982af0eb5023636481410221002e014800b0baa211a005c11b10a2034c014811101421a8c02b800b0ade211c49b808d03f6029a005c0d300ae030406680dd0015030601480d30c56044405086a300ae030452680c7108e15cc10f412389fa250a060c0d30182163c4cf8846818300a42e5811b0222028435180570181046e014862b11720df4928862302ae0e52060d0e70181034e014862b08fd0306063811b128102ee40f816e814f1a8c8598577076617bc2f284cf27162502050c8470052029c08880a10c561af435180570ae64ddc49b87e50132450c138899e814f00a478380a1908e1afc01480a102521b0435e80570712065c2ea86d512f602ec57180a7027a261c0608359162a217458b40c1956a2acc20c82ae814f06a41ab82f306c6124490f8ad4814300a442385d508fd027e25d891b018100a60538ec3005600a41c0809f08d2226c63181d70d161bb204fc0a700520e04761802b280228641ca82c30142015c14790fb013e14c447086cf106620e43ef870302261af419886eb0afa193433a894c8197053421540299d8600ac0148468813306dc7a881ba805300a405386c902e60e5487d867d24e2020698686ec80530284761802b014e05cc04080cd013202ac01488c10162014423e8b40813f0a1c0134099814e0dfc761802b00ae09dc2bc8577013206cc04f838d004e12e45aa842b10ee2f841ab8b40813f1b748d08f89052d0266053805704ee15e49dc9247004d0206053867d0c0a027c07f80a7072e015c04c81670102009c24081ba8143029c02b8f39014216044cf85930cfa17a41ca40a1814e3ce402b828f01a6032c1bf9041133e02844aa40cb8d92029c14780d3019615cc79c8395087a25b2069c5731e720e041ca843d11e1032e0c58f39133e164c37380e101421582053cec30195015e76180570056029c33140cb8056198a053c0a70b3e167402b8ec30056032c23481730cf9032e05380571d8600ac2b6859d072a0e5c1a4860508d2237c04f816701fd029e06580d300ae267401580a70d2a1a2c35386bf0d7a013c36588330cc620342b6938723ea105c1ab8216814f032c06980a7133a00ac02b86ed0dd2198c0ec8e41024507669e786671181048e2b6802b00ae4f3c302809f11be04741ab804b173e2f8435682f30d9a20cc3c0830708fa08242c38c1a814f15ac78c8123014d032e069899d0056015c47380cb0ad63c64053c68f0d16029c2af86ed0dd2181416f914b047a4892065c99d0056015c58d8b0505f21ab409e93cf0162198c0658b510a361b2c0ec8b5f0a5e1a220ecc83316a22d04247882b0b8e2dfc313847d00a1032e09e80d3133a00ac02b86a505ba160c0048051082e013c8798b7f0d7a076406540d380ae2674015846880af18ac11286a301a6015c1114225a79e1ed402b89f30ee611f4001835b06ca2c42111c5eb0221085e60d8c1712323062108d2a5016104ae360812a841b381c6df889512a2377205bc20b0afe02da105c147162a29142fa8afe828f051c5b0420797f22be209ac979135104ae1c28935258104a631f90b3108d046e7b090e7095d017619f833a803b04ac02e8129003a046a094c6d1026a01740944135846a017436686a902690176368851300b905ae35184b2811302240b542058112205a100c089264d07fe044892483e7022447941af811206ba0f8c089170d07a60448e7083cf022441a41e381124f120eec0890df10756044921283a7022437d40c38112030a0dac0890fe906ae04487768347068c6c541739d3e396a0afc36d20a9044e0568630819f00f42fd847d022502de5808b6d148e17d458b409d813a057c04e80b70c5e4ed205bc15f019e18ac761802b15322edc7318b6b10621e1c1b18aef0c4e43ec64480b71809057e5b883571811033e951929e813b06ac0af809d019e06d41ae8bca813b033c0b98357013a30120b9c173019e06d40258365039727c494d847d17b905ce0678c070396316c2b9835702e5072e1118357180a170c3908a5e82bf057c60581b586ae033a0d5c0cf03530d8c4ba40cf82be06ac59580cf167a11f4058897f0351033e0d58b73246a272c0da80cf0da20ffc28d8b5b210e2d32067cb73267e2d3497688330ff21924055929b220a2dac34180ce836b06ac24c92aa83572dcc0da81ab1d8617540158b6a836b2cf40da847d016106d64bf81ab86ce272a0afc15f256202b459541a986c2272a0afc35d015a06a45398c290a8618b478b8629187a0d0c61f821317460bcc35884d102bd06a629b91d1253e14dc8e892a28347009467441a18ef201fa0c7c6c10d7a06840c741918c6217b420a418f8d821af49258394828312fc318413386ae1452073c3650b7d03561ab887113b227e443d814e81a724f442340d1897e0442065c14d084d0316133826901964c3a046c5730d2a1a7415c808d02820c6a046c4a30ae644b42608534811302241ae80e70111022e10983f28113031406986cd018a03540688089011a022c33f86ad031e22d446c9251133a19342be81330279063e06286ad06ae240c1ab80d1018a19fc06a8089011a) (q (ReplayFast.packedGroup 6 0x3b0c31183d510b60d4c29c89910b9a011201cc04b0052002c1048111072210bc323813b0072000c0078ec30c561a8c2eb862301a20f4c34c87010826102c4c688c902021e9c82582d90fde0e340008ef31de201a41cd804d0401012e0288039000601d47618029001618ac02b83890da220cc41c87810f961d941ab804b00c64a741b2807300da072c6044073809600a4315875b17fe175423e8bda80db0dd484587e280c72e845cc8b9714a62e6c35583750fc6125c2bf88ff013e09640df80f3020a11ec16381d280a300a431580391d864c6c367883b0fe620cc3ef87cb0162014402b847d00c601b44e08b1516262c5c092809e80db015c01480b10c56014423e8063071227b41ad875b10ba272a031c02900ae0e240cb85d516762ce498b86b6808b1a8c08b83d50d3e079426640398a2600a40278623001b00a4005803902220e44323813b001e3b0c31586a3011a1a642e788c920960b6400687ee8073000c761802900161a8c10d821d0c46102c42d85e310ce0c0c99a80388007003c76180290016018c039838d00da086c10e80030a26013c9e3800d85be0e041bf867d0b46021c1784003800600a4351806300e6002c315806d0c8e02e41c6800f1d86015c36888330f960034028877306ae17544fb80cb17ca0ee443b400d80e6018c014800b0c8e01b405c838d001a011408e80ba808b00a400685d50da220cc3e5800300ae02cc23e809d0fa62f641ab8b38801b000c014806300e6002c036864701720e3400780570ca2003427985e302d50036022807300c60e04761800b001a1ab40e88855046e19f2006c057052a00a40058c5b00e60b7c03686d11066000c4f6804500ae15ec3e5864701720b0c7e883b90c76193422580950019011600180290016316c02b857b00e601b432380b907a6011404e40038052018c039800b0c5601b432380b9071a003c7618c5b00ae27344f380090ca21dcc4f9847d000613cc26283ba80db00a40058073001e015c08885d500da018c1c08647027619f404384150a2602744e686d110661f2c049811d014a02ca049c0290016018c0078ec300e60e04323813b0cfa021c02b81110baa01b420a85130da220c43c387c7071a024c04e836907be04e4050857d0146082c24b88fe814704544ec40a18052002c323862b00e6003c08885d500da018c1c0813b0cfa021c20a85130da220e438182c302fa1ba2049c063001e01cc00583810052191c09d867d010e01b4297841480db01b4014407380c600a40058c5b0c8e01cc088904b052e11140af40738142002c014821b0c8e024c031838106fe003c62d862b00ae415414980730c0a028c2bd80090c4618da039c00b0052191c031821b20aa0a4c0508ec3072e087403e8093001e316c315805707120334043890911d601cc4e68441014e16840c482f10ba205944dc40a7809e1b44419883b0fbe1fcc3b989f3013a27b43ad91570d7615fc35b8135029e21ec4ec40a58fa627b2050c6c91d8600a400583970436018c323807d01260e041bf8369001e316c3158057071217544f3905505264dd40d880e1010e01cc0508165032102860cb8171014a141428986d110621e1c41987df013a02841ab80b701610286418878710661f7c02588710142125c06940a58a261b44418878710661f7c0cb864701261234052809d0166028602780b706ae21c406983750fc615fc07a81bf11fe07847ee915e80e719ac949406380c60e52036c3d30221018e007802901021bac315862302ad003e35f804f001d00c628986c902ce1334057400f80163b0c0538057005218ac35e869301aa0274046864701721afc34a8c5b001e00c40ca810903661334022857a806300a400586bd014e0b7c3158693011a098432380b901aa003c02b809d18b60e24031838d0da220e43b2806d02e202cc01886ef082a01cc0ab40318da220cc3e5811d0fa620ec3f9880d0d921af4349808d0d7e09b42be86e103fa16c40c883e31d5200c439d81470eb61dbc4f3820d18be2ccc62480cf280e0ec2036c6930d7a0234161820900ea09641f985b9137a299a031cec30052002c35e80a70c561a4c04686470172035400786bf04da0e4c1dd86e5081601b2007c029001618ac35e869301aa015c04e808d014e191c05c86bf001e1754022c0a10895003e014800b0c561af4349853900ae027404680a70c8e02e416f8ec310b61afc62d83890af6065c00781b312ca0da437286e30c0a1b4441988310fbe1e1c063400f8052002c31586bd0d26035429c8c5b00ae15ec0cb8413013a0234053864701720b7c13082c30412063c35f826d0bae0e240bd8195035a05bc1c686d110721d9400784292666154a007c04500c6255c12c8dff001e473c9f881c31c59018e07580631052376c6e58dd71b82375412c8ebe80c7390c6db91d91c89011619b817500c6011441491cf024d0356014862b0d261af42f6808c81830e344da40a7872a015c04e80a70052002c31586bd1d86216c35f864707120da437286e3009e1b4441988310fbe1e1c06081970baa279c9ba8605018f02cc05b835710e2031c069c14717fa2e6443d8bfe818f0abc39d841707c611da05bc13d041602dc73a86b71671030635f804f0da220ec3f980571d861af4418878710661f7c1b4809d13e6030409e820b0d76125c3f189d11382) (ReplayFast.packedGroup 6 0x1b64347802b0c1e32ec339810b195a0164022840d194a0a4465b802f1dca32641908e3b009d016633982a1196603dc658832d0f561dec1ae82d480570134351806500b2183c6d4867307e6094c6c38d49008a05e47c9802b1b3633446c98d0b086e07340f340598c1e09b402685f30d46016402e8da300860cb43d287ad0e2e1c4c85d803919b205e46a8405d88b203c402685f300ba43546c2405d800e1a8436c805d068e01f41ca405d88b20c74190805d21aa342202ec459011a19cc1508065039a06bc0f381f303fe264c6d0842f07324cb46ce4059800e1b6402282970522292c02c8d511b5a010401c90232005016677282a10ce60fcc1298d4b1a86264c03883211a8a073467e404d8be6001c36c8cab0c2a183c0788d791b02016402e8ccb00e60a447728d7300e20c846ba8d03055a07340ff8993009a35da039c007195618546bc80f100b23504031c6a30d421a94025405d800e03c402c8d410d461a8436c8097052e0cec2ed8027085e09ec6ff4059800e1a8c35080450e3a05e41108d770076332c1368180809b292c6bd404580be1c7201cc253110900c600383fd1a81004e0098cb1009a3292015c0070d461b640fb83211dca234c1104013808601046a340079012017476180070456017400982c30d461a843528ee5104a22a401580510062189401c8b5916ce04f4083848f0f9a25f402285db03d61a8414440458492095201cc68b042600e46a140318d421a8c00380730496189c02886db193240c435186d90d422e14646836306ca2bd45128373015611f462c402b800e004c36d86a10d4a40c4425800f0d4a004c35186a10db22a445288aa5152a2a9c31e848f06c64b5c51d8a8501560dca003c05d006200ac36d86a3022640c40228407028a088433b8059195a00046c38d8f1a86093c00340458d46044c0a282210cee004c345804501821baa015c03100ba004c36d86a3082640c408981450442011401580598d46017401881130cee1a2c01cc38d0dd500ae35186a50072362c01588e0808b0cfc6c580611a8500c602e868d0d1600c402280fd0816215c30e4045806217cc02e80130db61a8c36c80590192033407180fb05be011403183bb081a114c147803880c70c240008cad0c6a350a02cc013006201cc312805d072617cc03190a108aa0fe403a83bb1a5a362c2d7805880eb10346968cad1b0a361c07a90d480c70e4c346868b02ee101c08c86e71a5a32b46c38d0507da3632018c6db206201741c6833f00261a8c35086a50062102c201860d080e018c083807506ae00ac28a4063996e367c6cb806501e2505c3868062806301ec0de805d071a17cc346868b0c3a19340188087011610544b281650112328c6988d3301e20362044cdcf011232cc6778d0b1aba364c186887e811303d422c808d0112356c86a8ca6811b32bc86a8d908113116407a82a90112078c38487ad065a0fac7fd8cb08117103465b8d371ac2365c6d2806501e20aa422c81e3036a1eb47e240878c4e004c16186a30d421a942898061114e01d43208414806301741c681610822104c0b380310103343c69b8d611b2e3694679830d01ea0aa422c82048063004c35086a50d1e041c018813280f71a94007805d071a1a2c35080810cfa09fa03ac8e110d501ce34582b3215101b66cb80711b15018e69b8db1038607a202ec6a5001e0172030c6a30d421a94083884b0626084c4708c7e80bb1a8459b40579a6e35846cb8d4d01da0aa485340458d463a7c33e822080731a8c350822100f500a60228d42802700e4404801300520b6416f868b04ad0116269868f056e14bc0ae8060802700e402286a30d42088402885db1a860e3435182210d42176c69288f10072202436d868b1122004c07d8cc50132194441b819b1a2d0146352800e808b00e4172880906ed00e601c86a10d4a0144022800f0979014601c8051028a1b64014868d0d1e0acc432837328121b9c52a4045807201440a280df0db225c413680450d420d1c0148d83066222443368d2d1f4a21940e18a1f06e633340328001007a0aa418683fb0f2a34146c484f103261052028c6a1068e1a8c35282211a86012e00785da808b233406d403980521a3c1fd819880531a8c35080290c6100be350808b021500a601484d30d161a3c209840b0a1a056c0b081a2805b1c4c3e4883e80531a8c0a2802f044200b401486db0d4214bc81880390bb634f46a68ae7017d00e60a2802b0d4611a2017c02d0052051435186a104420d1c50f80011a86093c516402d8052051433886db0d461a4435086a50d1e37ec9028221067e0acc8ae8fe101c619dc29793f908060fd49ab800f1c16176c1338d4b1a8e35440968d3e80530514016852f005100b6158868b0d1e3e1407e802f04960b9c0aa8f5d0e0e00b2014c2b1028a092c02e8e84802b070c061400f8016003c3158028801f00a4006929b0006003c1088ad108fa0052014c00d001e000c931812f24c62af405a813f0772209c00ac08f0151003e4bf800a801b000c19d400ba352000e08d800f0052002c62d8003002a18ac35186c9001a164c2ca85b300720d2433e83950dca181404286230246064201cc003001a16542c9802900160e5c33e862310b5003e1188002801b431c001c0290006003c31184130019003e01c802900162734088821b001e)))) (q (q (ReplayFast.packedGroup 6 0x505c38987c9107e33ea016c041005219c4026840d02ca36146c68d2d005a505a026c04101e200a400886711b1636bc22d815d22f633cc2448ff71d71010600f8011193e121c65b402b805219c40038cab029235ea00fc1390d161a3c434801f00a21a843ab401f800e00a436c867b0d46007c25c8045044209b481e80110ce21a84352802b197235fc6d38d63053a116412880d70efa01442fb80410c122a42015c067039e1384015404588e641d2015c0290ce2001c6bc8cb31aba00ec22d829d04a206aa00fc0110052001c36c867b0d461a84352801f005600bc307919106720a440258d4f09c23522015c0070db219ec32686710db61a84352802b008201445488a510c661abc2e08609150a2a9c08f88050b1a17f40e384e11afe353c14e82150ef9010635186a10d4a003c552402b800e1b64332867a803f00a400386d90cf6199435086a5003e003c54a401f800e00a403380110db219ec017919106720a44015840d003e32946a78d411a7e35246a380f1039e116c40a8fa70df9007e351801e8057001c44f40118052001c36c867b0db61a2c35086a50d1e144c2da802b0272142c313884b00c201046a18d4f1a8200bc0e784d7184e464418e833902a2116c07b80111a910106289868b0d1e00ac09c850b0d4a1b6c2da86a10052001c31381070d461b6433d8221097249dc20a81851d260fdc05580e68077001c01d402b800e00ac01dc0f101ee32aa015c6db0a2616d40228cb90056327c01d87c50e9e0104027804d1939013e01284b709aa32c42018cb2809b001c7b54045808a00a402685a900761f0c3e2870d0e9e505c91586c51d72013c02c8cdf02ba33ea02cc1c505f9013e35186a51b0a350c6668a01044212e40558e92809b344431386db0a2616d40268d8d000e35fc33886d902ba0cfc67a8c27007e0f046b1404d8a261a4435086a51b1a0d1c18f8321240a45ec6194045800e1a841c480451afe34446c68347063e34e41c58d98808b0e2436d85130b6a16a41ae92aa80831a942d4939b2556327c656815d194632740e281211df100ee2d4845b005219c42444039903a3412015ccb70d4a32e4a1685a9273500a60148007175e17cc0158039007632ac6b38d5501e239dc7d1403b807200ac5d78029008a00ec07886d9000e1a8c11088d303da008414984b9248e17cc03f87091f1a509c020403b80561b6400386a3008a088446981ed052600e41f98baf0be600a46538673284e32ec3b0860d0f5a016201cc02b175e17cc01480070d461b640178221052600ec0268ca7195a32a4034804f00ba32cc30683fb080e32ec65b8673007101761dc80f707c6116419684151f4e059440a8c9f0382328a027c6a309721a94658941d081a292c7498cb3196e32d4217901b1f4e1f0c5b78ca2809b1b6400386a30442234c0f68021052612e492380f104a201066a9829b04da17cc35186a10d4a01046ad94170e121c4c3b487a30f92097c1968d5d0c1a0fec2038d651ac219cc39488ef009e31bc64c886d1901010635186a50806292c7498d5d1abe02ac80181370f5a0104671403b80561b6400386a3005200bc11088d300420a4c25c9247175e17cc3528cab1ace3554078803b1aee28845258e931af602ac80181370f5a339c020c7131d7100ee2f98007008600ec06c8d7880771a8c92385f3000e18341fd8d8108ba01e43848f8d021e46740de830902b2340c0e08d2a8057001c351802b044207e47f1826d21b6017c01d8cab199601346bb403b808200ac0fc90db00be1a8c110826d1fc600a401d8251198e356c026c4371bfd00ee0158fe301ee07e486d805f00761a8c110826d175e1a8464d8cb1217610dc38f852d0f9232cc394860d197501060158fe303f2436c02f803b0d4608841368baf00521a841f9804101ee013464d8cb10ce642ec21b8cbb0a5a1834659404d8be619cc0268d5b1b46035c3068d9a809b17cc0c387090e161e8c38b832d217633643068cd08083001c6558ccb1aee284c0c3402b800e01146a080291aaa07bc655804101e21a8401783f3175e17cc352802b04da42e431a82190e121c2c3d18f8d0dfe08e48df89632856260c179860d152235e418b832d10361acc24783a31edd0116014802f07e62ebc2f980070db201140268ca70ce650a465d8761005618343d6829700b332cc80d832d033d01365d78029005e0fcc02285f3000e1b64078804d0ce63594015860d052e357485c87090f46400c1968d5f1496356a026cbaf005200bc1f98045008217cc4fd9428808b17cc0148ca51a7a035c3398d490c1a3542017c02f008a32941288d3c808b094c116402f800e32ac6a0824f1aa900ae5d785f30d461a84014800707e600ac6558d411aaa03c431a90b90bb61ab4384863b1f1a46fa015c5f30ce6018c6528d3d1aa2035c3068d4880531a8c3508631009a1a8c3508615005608840148ca50c1e32ec339810b07e60b6c1078af280531854015804d005e183c35086a3044217cc20680290ce635446d882530082176c0228da90a2e0c5a022c6a5151a290a014c3f304a6353401480398db61a843529031114d00be351861500560cec1c48221009a183c00980f10be600bc6d48da31aa20cb48118038805f1a84150867302160fcc1298d491a8e0cb43d5877b06c60b52015c26d009a17cc00386a30d42) (ReplayFast.packedGroup 6 0x132434e86990d2a090c26d8448800f0f7400d400598c6000600280150a26004c00080070db61a8c346868b0d421b64347801102ce19ec2de840b0c62143430e8061095a0a02002c0150a26000436d81610b7a001200ac001002a058c000801502c2362a00ac013000e1b6433d8013002a36c40038d7d0542343c00086a30d1a1a2c35086d9081610446d28d9f0ce603dc085863107e617cc30e81ff095a07346a6806d041e084c1488af2802b104c0004013800200440b0816d02ce0054205841113ba00640098d0f1b3e36bc081801680330044000816d02ce058400a840b13ba1a3c34588690db616dc02886a1240e4ecc63b40158002004436c80190d46088402990db02ce001c011816101f23a7c256868b0d22131c19e801480330044000816d0002102c00c801f004a047400880010db605848bc8280803f014400c81b9023a004400080070d461a8436c8d4d081610446d28d9f0bb60a5c14880f902c20aec69b8d0f0382040c00b8daf098e020430788f68033004400c8013800205b4009401980220004345868f0a26102c0b081670c4a14340308ce0802b0004042801102c205b400386a10f5e26c40a5401382ce33ca008c625000b00042088d850826362c2058d87000e35cc36d868b0d421a9436c868f1a5a0e5c2d7939b096e060c0ad850d1a0a212c1a784d9058a30d2000c029000e1b6433d80110dce000400c80210d221a8400292050061001600380011aea00846ac829d195e03bc00f80290ce20e240d082d68003001c1ca80110032166400a84d30026008400280070d221a849028a1f068e03c46b98d1d0002361c6c48457053e07240164019802200a400386d90cf61b9c36d868f002600642b180110052001c36c867b08ea008434886a1072a40c42d281db0256287c1a38d731b06000401c8d2c8033001c01486d90cf60044373809508ea00542cf866901c2008400286710d161a4435080ff072a292c20a8335143e0d1c6c28d731b0602f4696804307160f0200ac417002200a400386d90cf611d432680210d461a84352800f085a12e4946802f05222a9455385db06e1004e00880290d161b6404881d7002611b42ad80151496050c9998f57101d005600a80110026156c23680291d12080a00ac0110026156c34580050d1e14bc0ca850c802700440eb8029000e1b6400a867b10be03fc00c8015006a008401b802f002603c403b87130f9200ac13686d90db611240624037802a00440eb8fe3002200a400386d90cf603fc42f4035802a1b6c35186a50db200dc010802f0772005412d8029000e1a9436c867b0c9a003c01a4019802a008412d8029000e1b6c35186a50db200641dc867b0c9a003c01a802f006f12e47f1844f1d2500d635186a1154e1fec55240198d42008465a86db0d4a1b646588019005e11240078431150900660028cb3000e32ac35186a11fc6088464d826d01d2012486c84350a59005600881d7005200140108671000e00d43738019195632cc6538cb5195e01ac14e845f007a00dc658803b08620054651403d800e1b64652829100c5006600c80290022075c01b8021005e001c36c829111c500de00386db0d461a94347805f0972088492383f71d2602ac0c68f5e8033019401480050042004401a86e703ae19c401b80f1082a00f400c8d5d1ab635646af8459053e10c40618001039a059467f4019804200a4338868b0d221a84128829d158a1c443bd82d70712165c19a8018807b001420a80290042004401a86e70ce2001c6bc8d771aea359c6bd8d5508b20a8c21880c31ae607340b28d02806f00fc021803d19da465c66740358052001c36c867a804300140148671000e1a8c35286d90cf6189c81e9393184e46441488021006e018c6528d411a9203c469f8d4300ca116414d8321063a33f46a281cd102a030c386842f07c24bea002c029000e1a8c35086a50db20014313867b006a40f48c88ca50522012a01ac005080e32dc00386db0d221a843528ca30b7a16bc01a8395070e287c9028c32806b001c01486d90cf61b9c0084031868e360a002c005008a0fd401480070db219ec00886e711223c7a002c04509a600a400386d90cf6100c31380f1006a1a8c35086a5000a40f48c8804d00260a443e1870d001e176c018400581e201043e1870d000a01e2026c0070052100c31386d90cf619c435186a10d4a40f48c88291001e176c6698d46808300a407886710d460104110826d000a013c02680290ce2001c5328d7a809f00a43388007009d00160038005008635dc6ad8d9d1a12115c14e81d51a6100ae0148671000e00ac027cd770ca6356a015c0f1005219c4015804d8ca629946af404181e2004c01780410056013c01780770e221dec3848f8d0e6600a43388d0d1a96357c15580e5103229741e08d21061235b46ca8389228901060038013005e00a43388d771ab60a74329835f0081011600380290806101c31380f10db219ec35186a10d4a011419c8ea90972004c01780770e261f24026940d1095013e078802f00ee1c4c3e480290ce22992026c0290ce2367c5328daa806b004401480070d461a8435286d903b6140433d8407008a0ce425c8035005e056418486250dce212c02b404181de0ef2016c25103e1007e0038d5904a235d2008c01f002200a43388041005a3444687840d1a12)) (q (ReplayFast.packedGroup 5 0x240018036801300d401c8009005e0094018924d10021d9c02482cb04aa002c0284009800e02c4001802d000a00ec1ad802a8003009400580030082002400f800f00a60004009800d00661db400e8170802b0d7400a400b8046002a016c02d0079014e005801f001e104415e4001908e0004098801f09d5002e013800a805b11f401b401586ae00b2009c0150025014600a8206809f00544d3404d802a2af2025c0150675012600a819c80173c5c0054047a5b6002a022cf3d0015010e35c800a80831ad4005403f802a244a01ec015164900ee00a89c2807300545984037802a2cd201ac015147d00c600a8b2e805f0054556402d802a2e4a015c015161d00a600a8bce804f150c005401d82620072012c62d0015008e1a1800a8043005452b401f8a76002a003c0070015003600684ca803b00548d44017a4c60056056800a802318a4005400f8aee069c005400d8a7212841d986c30489002e00a800b000a005a005c00b06ae00342d38003001d0036006801d016100361ab800b803a0034001810d001500267a180150a4e474424e80090021003e058800f021500764bf801480371ac479f400f88fa003a001c62f000500662cc809c8007000c00b90f921f60b0441e80190192033433c8014803343ec41e86670c09000e0018b36802f000c13f401580060a22007c003169100360018be68017307c001c00b001a003c0018863042100360078003001a000400a835506ba44ec568400d8c56003200ac00f000600045688003227a0d5c89f400d80062af40a9801d10661fe400a800d003208a2006c153003a20cc3fc800f001a15dc00f801707ae09bc08e801b051a06ea00bc209002e235c0a9801d10661fe400793591345007e859800e8037006c007849d0aee054c00e88330fbe1fe424f809d091a38f42ef83d7077209bc1ae811d0a66005c4898c450afe05fa00dc153002a0084114800f0262007c0078015004208a400d801d10661fe49f983b91346137c09e40218036007441987f9001e08242ef83b910ea46a200fc01d10661fe42ef83b9001e38f400d83d704de22ac505401b803a20cc3fc800f002a009c10485df0772006c9f983d7023a09ba00dc01d10661fe400a8027003308244a34017804e0056000800e80273a7c3c84011a3d626ea003c541226e069a000c00107a24c040d24001a10e1f6c04e933f09320044003800080234cfc1444001a67e000402d40078166011c3ad400187a24c1c423853907a24c1c003857509921a54037898f0c920004224842d1e3e42ac0ef90870c920f4429c85750ad2059c78b8630800300041e88539131e15d43248451079a) (q (ReplayFast.packedGroup 3 0x60008017000600140058014800b000c01380210b820c2c119848f000a17743fb835d007e010c0b440058616123c24984950466084c35882f30b820f0c25a929d0f0609bc3bf80650ec61e2440282550036399c18a81dd0c2e1ce40778737039a07d423385f080070084012804d009600240088355163a0024001800d001d000e000800906c20d5400180070162002c006801116ae0154585877317121ac4041800523ae19345a387f70ffe011402387dd0f0e1f3c1b4857d269a0c3c1888b6511f21a1c2a58018801f475c3fc882113a63d2a006c00d22fa0022006c009000a00341df809a801b000400b40098022) (ReplayFast.packedGroup 0 0x1000600440274001800a0094000800306ae00a2002c35d0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33730 : (runProg 6 (evenMask 217) (s33730,get4 s33730 0) p33730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h80 h84 h90 h93 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z4981,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),(R Z5557 u93 93),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2637 u52 52),Z6835,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4136 u84 84) u93 93),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1105,(R Z5141 u84 84),Z1105,Z1105⟩,⟨(R u40 Z2050 40),Z5814,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u57 Z2941 57),Z7220,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4314 u93 93),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5319 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6186,Z2233,Z2233⟩,Z3328⟩,⟨⟨Z620,Z4598,Z620,Z620⟩,⟨(R u127 Z1589 127),(R (R Z5404 u90 90) u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2406,Z6530,Z2406,Z2406⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5037,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1898,Z5599,Z1898,Z1898⟩,⟨(R u116 Z2694 116),Z6894,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z288,Z4194,Z288,Z288⟩,⟨(R u7 Z1139 7),(R (R Z5174 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z5966,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7398 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨Z1375,(R (R Z5337 u90 90) u93 93),Z1375,Z1375⟩,⟨(R (R Z2268 u12 12) u36 36),Z6270,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3382⟩,⟨⟨(R u30 Z658 30),(R Z4710 u117 117),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1674 1),(R Z5428 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2444 127),Z6618,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,(R (R Z5077 u84 84) u90 90),Z954,Z954⟩,⟨Z1959,Z5632,Z1959,Z1959⟩,⟨(R u126 Z2812 126),(R Z6937 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4262 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z5206 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,Z6038,Z2166,Z2166⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7518,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4396 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,(R Z5367 u90 90),Z1427,Z1427⟩,⟨(R u76 Z2287 76),Z6358,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3443⟩,⟨⟨(R u7 Z710 7),(R (R Z4938 u90 90) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1731,(R Z5495 u117 117),Z1731,Z1731⟩,⟨(R u57 Z2509 57),(R Z6733 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩,⟨⟨⟨Z87,Z4080,Z87,Z87⟩,⟨Z1049,(R (R Z5108 u84 84) u93 93),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5758,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u63 63),Z7059,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4288 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1223,Z5241,Z1223,Z1223⟩,⟨Z2207,Z6114,Z2207,Z2207⟩,⟨(R u127 Z3254 127),(R Z7594 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4524,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2345 u125 125),Z6434,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506⟩,⟨⟨(R Z779 u12 12),Z4959,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1763,(R Z5536 u93 93),Z1763,Z1763⟩,⟨(R u116 Z2589 116),(R Z6796 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z4986,Z864,Z864⟩,⟨(R u100 Z1853 100),(R Z5563 u93 93),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2643 116),Z6866,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R Z5149 u84 84),Z1115,Z1115⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5823,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7262,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R (R Z5323 u90 90) u117 117),Z1341,Z1341⟩,⟨Z2237,Z6202,Z2237,Z2237⟩,Z3351⟩,⟨⟨Z629,Z4616,Z629,Z629⟩,⟨Z1606,(R Z5409 u90 90),Z1606,Z1606⟩,⟨(R Z2425 u63 63),(R Z6546 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5058 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5609,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6900,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z292,Z4211,Z292,Z292⟩,⟨(R u7 Z1146 7),(R Z5193 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z5982,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R Z7416 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4372 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1379,(R Z5343 u90 90),Z1379,Z1379⟩,⟨(R u76 Z2272 76),(R Z6302 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3388⟩,⟨⟨(R u30 Z669 30),(R (R Z4905 u84 84) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1694 65),Z5458,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u40 Z2459 40),Z6650,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3911 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z5081 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1971 u104 104),Z5708,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2818 126),(R Z6961 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4271 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,(R Z5225 u93 93),Z1191,Z1191⟩,⟨Z2183,Z6054,Z2183,Z2183⟩,⟨Z3071,Z7563,Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4402 u93 93),Z519,Z519⟩,⟨(R u30 Z1450 30),(R Z5371 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6374,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R u7 Z719 7),(R Z4943 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1740 100),(R Z5512 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2522 57),Z6748,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4100,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5112 u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z5771,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2860 127),Z7082,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4294 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1230 u84 84),Z5272,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2213,(R Z6130 u28 28),Z2213,Z2213⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7629,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4546,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,(R Z5390 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R Z6454 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3517⟩,⟨⟨(R Z783 u12 12),(R Z4966 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1787 u36 36),(R Z5542 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2598 116),Z6802,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,Z5014,Z877,Z877⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5568 u93 93) u117 117),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2647 116),(R Z6886 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4166 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5155 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),(R Z7294 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R (R Z5329 u90 90) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,Z6222,Z2241,Z2241⟩,Z3357⟩,⟨⟨(R Z649 u93 93),Z4642,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5415 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2434,Z6570,Z2434,Z2434⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R Z5064 u84 84),Z924,Z924⟩,⟨(R u40 Z1925 40),Z5614,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6910,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z296,(R Z4239 u117 117),Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5198 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7495,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4383 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1387,(R Z5347 u90 90),Z1387,Z1387⟩,⟨(R u76 Z2278 76),(R Z6318 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3417⟩,⟨⟨Z696,(R Z4914 u84 84),Z696,Z696⟩,⟨(R u65 Z1701 65),(R Z5469 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6698,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4060 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R (R Z5086 u84 84) u90 90),Z976,Z976⟩,⟨Z1975,Z5719,Z1975,Z1975⟩,⟨Z2828,(R Z6997 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),(R Z4276 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R Z5229 u93 93),Z1203,Z1203⟩,⟨Z2188,Z6074,Z2188,Z2188⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7581,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4408 u93 93) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1461,(R Z5376 u90 90),Z1461,Z1461⟩,⟨(R Z2321 u61 61),Z6398,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3475⟩,⟨⟨(R u7 Z725 7),(R Z4947 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1749 100),(R Z5516 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2547 121),(R Z6764 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5118 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2021 71),Z5790,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z7100,Z2878,Z2878⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4298 u90 90) u117 117),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2222,Z6146,Z2222,Z2222⟩,⟨Z3317,(R Z7744 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4564,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1564,(R Z5394 u90 90),Z1564,Z1564⟩,⟨(R u126 Z2388 126),Z6490,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨(R u1 Z817 1),(R Z4971 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5548 u93 93),Z1791,Z1791⟩,⟨Z2611,Z6812,Z2611,Z2611⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5022,Z887,Z887⟩,⟨Z1879,(R (R Z5573 u93 93) u117 117),Z1879,Z1879⟩,⟨Z2656,Z6890,Z2656,Z2656⟩⟩,⟨⟨Z268,(R Z4184 u84 84),Z268,Z268⟩,⟨Z1129,(R Z5166 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2099 57),Z5860,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z7322 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R (R Z5333 u90 90) u93 93),Z1369,Z1369⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,Z3375⟩,⟨⟨Z653,Z4682,Z653,Z653⟩,⟨Z1659,(R Z5422 u93 93),Z1659,Z1659⟩,⟨(R u127 Z2439 127),Z6590,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R Z5070 u84 84),Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),Z5623,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6922 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4258 u90 90) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z5202 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6018,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z7512 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z493,(R Z4391 u93 93),Z493,Z493⟩,⟨Z1391,(R Z5363 u90 90),Z1391,Z1391⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6338 u80 80),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3427⟩,⟨⟨(R Z703 u94 94),(R Z4923 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6718,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4067 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5104 u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5741,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2837,Z7037,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z329 71),(R Z4283 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5233 u93 93),Z1210,Z1210⟩,⟨Z2198,Z6098,Z2198,Z2198⟩,⟨(R u126 Z3204 126),(R Z7589 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z545,(R Z4415 u93 93),Z545,Z545⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5380 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2334,Z6414,Z2334,Z2334⟩,Z3498⟩,⟨⟨(R u71 Z748 71),(R Z4952 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1754 100),(R Z5532 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6782 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4127 u84 84) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1088,(R Z5124 u84 84),Z1088,Z1088⟩,⟨(R u40 Z2033 40),Z5802,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u116 Z2917 116),Z7185,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4303 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z5314 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6170,Z2226,Z2226⟩,⟨Z3323,Z7791,Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4584,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1584,(R (R Z5399 u90 90) u117 117),Z1584,Z1584⟩,⟨(R u126 Z2394 126),Z6506,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩,⟨⟨(R u65 Z843 65),(R (R Z4975 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1797 100),(R Z5553 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2630,Z6818,Z2630,Z2630⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4983,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5559 u93 93),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2638 u52 52),Z6852,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4147 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1106,(R (R Z5144 u84 84) u117 117),Z1106,Z1106⟩,⟨(R u40 (R Z2052 u36 36) 40),Z5818,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u57 Z2945 57),Z7223,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4315 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5320 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2234,Z6190,Z2234,Z2234⟩,Z3335⟩,⟨⟨Z621,Z4602,Z621,Z621⟩,⟨(R u127 Z1597 127),(R Z5405 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2408,(R Z6534 u28 28),Z2408,Z2408⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5040,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,Z5601,Z1899,Z1899⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6895,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z289,(R Z4198 u93 93),Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5176 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z5970 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7400 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z460,Z4364,Z460,Z460⟩,⟨Z1376,(R (R Z5338 u90 90) u93 93),Z1376,Z1376⟩,⟨Z2269,Z6278,Z2269,Z2269⟩,Z3384⟩,⟨⟨Z663,(R Z4712 u117 117),Z663,Z663⟩,⟨(R u1 Z1675 1),Z5435,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2446 127),Z6626,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R (R Z5078 u84 84) u90 90),Z958,Z958⟩,⟨Z1960,Z5633,Z1960,Z1960⟩,⟨(R u126 Z2813 126),(R Z6938 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4263 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5208 u93 93),Z1182,Z1182⟩,⟨Z2171,(R Z6042 u80 80),Z2171,Z2171⟩,⟨(R u121 Z3058 121),(R Z7525 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4398 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5368 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6362 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3445⟩,⟨⟨(R u7 Z713 7),(R Z4939 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,Z5496,Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z6734,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,⟨(R Z1070 u93 93),(R (R Z5109 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),Z5759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u63 63),(R Z7070 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z334,(R Z4290 u90 90),Z334,Z334⟩,⟨Z1224,Z5268,Z1224,Z1224⟩,⟨Z2209,Z6118,Z2209,Z2209⟩,⟨(R u127 Z3255 127),(R Z7596 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4531,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5386 u90 90) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2346 u125 125),Z6438,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3509⟩,⟨⟨(R Z780 u12 12),Z4961,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R (R Z5538 u93 93) u117 117),Z1765,Z1765⟩,⟨(R u116 Z2590 116),Z6798,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,(R Z4987 u117 117),Z868,Z868⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5564 u93 93),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2644 116),Z6882,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5150 u84 84),Z1118,Z1118⟩,⟨(R u40 (R Z2056 u36 36) 40),Z5825,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u121 Z2949 121),Z7265,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4332,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,(R Z5324 u90 90),Z1353,Z1353⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,Z3352⟩,⟨⟨Z632,Z4627,Z632,Z632⟩,⟨Z1614,(R Z5410 u90 90),Z1614,Z1614⟩,⟨(R Z2426 u63 63),(R Z6554 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5059 u84 84) u93 93),Z917,Z917⟩,⟨(R Z1922 u117 117),Z5610,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6901,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z293,Z4222,Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R Z5194 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z7419 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4378 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1381,(R Z5344 u90 90),Z1381,Z1381⟩,⟨(R u100 Z2273 100),(R Z6306 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3390⟩,⟨⟨Z683,(R (R Z4907 u84 84) u93 93),Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z5460 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,Z6658,Z2461,Z2461⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4057 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R (R Z5083 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1972 u104 104),Z5712,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2821 u117 117),Z6974,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4272 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1195,(R Z5226 u93 93),Z1195,Z1195⟩,⟨Z2185,Z6058,Z2185,Z2185⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4403 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u30 Z1453 30),(R Z5373 u90 90),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6378,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u7 Z720 7),(R Z4944 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1741 100),(R Z5513 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2535 121),(R Z6749 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5113 u84 84) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z5772,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2868 127),Z7084,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4295 u90 90),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1231 u84 84),Z5278,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2217,Z6134,Z2217,Z2217⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7672,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4554,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1554,(R Z5391 u90 90),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6462,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519⟩,⟨⟨(R Z784 u12 12),(R Z4968 u93 93),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1788 u36 36),(R Z5544 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2599 116),(R Z6808 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,Z5015,Z879,Z879⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5569 u93 93),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2648 116),Z6887,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5158 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5847 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),(R Z7295 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4346,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R (R Z5330 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6230,Z2242,Z2242⟩,Z3359⟩,⟨⟨(R Z650 u93 93),Z4651,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5418 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2435 127),Z6574,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R Z5066 u84 84),Z926,Z926⟩,⟨(R u40 Z1928 40),Z5615,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2735,Z6911,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),(R Z4254 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z5199 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2138,Z6002,Z2138,Z2138⟩,⟨(R u57 Z3034 57),Z7497,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4384 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1388,(R (R Z5348 u90 90) u117 117),Z1388,Z1388⟩,⟨(R u100 Z2279 100),(R Z6322 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3422⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4919 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),Z5475,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,Z6706,Z2481,Z2481⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R (R Z5088 u84 84) u93 93),Z982,Z982⟩,⟨(R Z1976 u104 104),Z5727,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2829,Z7003,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z326 71),(R Z4278 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1205,(R Z5230 u93 93),Z1205,Z1205⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R u116 Z3105 116),Z7582,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4410 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1473 u61 61),(R Z5377 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2323,Z6402,Z2323,Z2323⟩,Z3477⟩,⟨⟨(R u71 Z742 71),(R (R Z4948 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1750 100),(R (R Z5517 u93 93) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2548 121),(R Z6779 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5119 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5796,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u40 Z2888 40),Z7146,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4299 u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5300,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z6154,Z2223,Z2223⟩,⟨Z3318,(R Z7750 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4570,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1574,(R Z5395 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2390 126),(R Z6494 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3525⟩,⟨⟨(R u1 Z823 1),(R Z4972 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1792 100),(R Z5549 u93 93),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2613,Z6814,Z2613,Z2613⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z5023,Z897,Z897⟩,⟨Z1893,(R Z5574 u93 93),Z1893,Z1893⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z269,(R Z4190 u90 90),Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z5954,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),Z7329,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R Z4354 u117 117),Z436,Z436⟩,⟨Z1370,(R (R Z5334 u90 90) u93 93),Z1370,Z1370⟩,⟨Z2254,Z6246,Z2254,Z2254⟩,Z3376⟩,⟨⟨Z654,Z4686,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5423 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z6602,Z2440,Z2440⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨Z941,(R Z5071 u84 84),Z941,Z941⟩,⟨Z1955,Z5625,Z1955,Z1955⟩,⟨(R (R Z2743 u54 54) u61 61),Z6923,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4259 u90 90) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5203 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6026,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7513,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z506,(R Z4392 u93 93),Z506,Z506⟩,⟨Z1392,(R Z5364 u90 90),Z1392,Z1392⟩,⟨(R u76 Z2284 76),(R Z6346 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3428⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4924,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1718,Z5489,Z1718,Z1718⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6723,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4068 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5105 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5754,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2838,Z7055,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z330 71),(R Z4284 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z5237,Z1212,Z1212⟩,⟨Z2200,Z6102,Z2200,Z2200⟩,⟨(R u126 Z3205 126),(R Z7590 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4416 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5382 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,Z3501⟩,⟨⟨(R u71 Z749 71),Z4955,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,(R Z5533 u93 93),Z1755,Z1755⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6784 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4128 u84 84) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 Z1093 30),(R Z5138 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u40 Z2038 40),(R Z5803 u117 117),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7207,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4306 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R Z5316 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,(R Z6174 u80 80),Z2228,Z2228⟩,Z3324⟩,⟨⟨Z599,Z4590,Z599,Z599⟩,⟨Z1585,(R Z5400 u90 90),Z1585,Z1585⟩,⟨Z2396,Z6510,Z2396,Z2396⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R Z4976 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1799 100),(R Z5554 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2632,(R Z6829 u28 28),Z2632,Z2632⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4984,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),(R Z5560 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2640 116),Z6857,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4150 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1108,(R Z5146 u84 84),Z1108,Z1108⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5819 u117 117),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u57 Z2946 57),Z7231,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4316 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),(R Z5321 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2235,(R Z6194 u28 28),Z2235,Z2235⟩,Z3337⟩,⟨⟨Z623,Z4610,Z623,Z623⟩,⟨(R u127 Z1598 127),(R Z5406 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2422 u63 63),(R Z6538 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5045,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,Z5602,Z1919,Z1919⟩,⟨(R u116 Z2697 116),Z6897,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z290,(R Z4199 u93 93),Z290,Z290⟩,⟨(R u7 Z1143 7),(R Z5181 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z5974,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7412 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4370 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1377,(R Z5341 u90 90),Z1377,Z1377⟩,⟨(R u100 Z2270 100),(R Z6294 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3385⟩,⟨⟨(R u30 Z664 30),(R Z4714 u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1689 65),Z5441,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2449,Z6638,Z2449,Z2449⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z5079 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,(R Z5634 u117 117),Z1968,Z1968⟩,⟨(R u126 Z2815 126),(R Z6940 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4264 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,(R Z5222 u93 93),Z1187,Z1187⟩,⟨Z2175,Z6046,Z2175,Z2175⟩,⟨(R u121 Z3059 121),Z7535,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4399 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5369 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u7 Z714 7),(R Z4941 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),(R Z5510 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2516 57),Z6735,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5110 u84 84) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z5768,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2856 127),(R (R Z7072 u28 28) u80 80),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4291 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,Z5270,Z1228,Z1228⟩,⟨Z2210,Z6122,Z2210,Z2210⟩,⟨(R u127 Z3256 127),Z7614,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4539 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2347 u125 125),Z6446,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3512⟩,⟨⟨(R Z781 u12 12),(R Z4962 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1779,(R Z5539 u93 93),Z1779,Z1779⟩,⟨Z2593,Z6799,Z2593,Z2593⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,Z4988,Z873,Z873⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5566 u93 93),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2645 116),Z6884,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R Z5151 u84 84),Z1121,Z1121⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,⟨(R u121 Z2951 121),Z7266,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4334,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5325 u90 90),Z1358,Z1358⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,Z3353⟩,⟨⟨(R Z646 u93 93),Z4630,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1637,(R (R Z5412 u90 90) u117 117),Z1637,Z1637⟩,⟨(R u127 Z2430 127),(R Z6558 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z919,(R Z5060 u84 84),Z919,Z919⟩,⟨(R Z1923 u117 117),Z5611,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6908,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z294,Z4230,Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5195 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z5990 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z7491 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,(R Z4380 u93 93),Z473,Z473⟩,⟨Z1384,(R Z5345 u90 90),Z1384,Z1384⟩,⟨(R u76 Z2275 76),(R (R Z6310 u28 28) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3413⟩,⟨⟨Z685,(R Z4908 u84 84),Z685,Z685⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u40 Z2463 40),Z6670,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4058 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R (R (R Z5084 u84 84) u90 90) u117 117),Z971,Z971⟩,⟨(R Z1973 u104 104),(R Z5713 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2825,(R Z6993 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4274 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1200,(R Z5227 u93 93),Z1200,Z1200⟩,⟨Z2186,(R Z6062 u28 28),Z2186,Z2186⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7574,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4406 u93 93) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u30 Z1455 30),(R Z5374 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6386,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u7 Z722 7),(R Z4945 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z5514 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4108 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5116 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5777,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2869 127),Z7096,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4296 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),Z5279,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2219,Z6138,Z2219,Z2219⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7674,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4556,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1556,(R Z5392 u90 90),Z1556,Z1556⟩,⟨(R u126 Z2384 126),Z6470,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3521⟩,⟨⟨Z811,(R Z4969 u93 93),Z811,Z811⟩,⟨(R Z1789 u36 36),(R Z5546 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2602 116),Z6809,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z5018,Z882,Z882⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5570 u93 93),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u116 Z2649 116),Z6888,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5163 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),Z5850,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4348,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R (R Z5331 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2243,(R Z6234 u80 80),Z2243,Z2243⟩,Z3372⟩,⟨⟨(R Z651 u93 93),Z4666,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5420 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2437 127),Z6578,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5068 u84 84),Z935,Z935⟩,⟨Z1931,Z5618,Z1931,Z1931⟩,⟨Z2738,Z6919,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),(R Z4255 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5200 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6006,Z2145,Z2145⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7501,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z484,(R Z4386 u93 93),Z484,Z484⟩,⟨Z1389,(R Z5349 u90 90),Z1389,Z1389⟩,⟨(R u76 Z2281 76),(R Z6326 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3424⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4921 u90 90),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z5476,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6713,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5095 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,(R Z5728 u117 117),Z1977,Z1977⟩,⟨Z2831,Z7010,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z327 71),(R Z4279 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1206,(R (R Z5231 u93 93) u117 117),Z1206,Z1206⟩,⟨Z2194,Z6086,Z2194,Z2194⟩,⟨(R u116 Z3117 116),Z7584,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4411 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5378 u90 90) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2325,Z6406,Z2325,Z2325⟩,Z3489⟩,⟨⟨(R u71 Z745 71),(R Z4949 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1752 100),(R Z5518 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2556 u117 117),(R Z6780 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R Z4123 u84 84),Z141,Z141⟩,⟨Z1082,(R Z5121 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5799,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7173 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4300 u90 90) u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨Z3319,(R Z7755 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z596 76),Z4578,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1577 u63 63),(R Z5397 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2391 126),Z6498,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩,⟨⟨Z833,(R Z4973 u93 93),Z833,Z833⟩,⟨(R u100 Z1793 100),(R Z5551 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2625,Z6815,Z2625,Z2625⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,Z5027,Z909,Z909⟩,⟨Z1894,(R Z5579 u93 93),Z1894,Z1894⟩,⟨Z2665,Z6892,Z2665,Z2665⟩⟩,⟨⟨Z270,(R Z4191 u90 90),Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z5958,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z7367,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4358,Z440,Z440⟩,⟨Z1372,(R (R Z5335 u90 90) u93 93),Z1372,Z1372⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6254 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3378⟩,⟨⟨(R u30 Z655 30),Z4700,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2441 127),Z6606,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,(R (R (R Z5074 u84 84) u90 90) u93 93),Z942,Z942⟩,⟨Z1956,Z5626,Z1956,Z1956⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6934 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4260 u90 90) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6030,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7515,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z509,(R Z4394 u93 93),Z509,Z509⟩,⟨Z1393,(R Z5365 u90 90),Z1393,Z1393⟩,⟨(R u100 Z2285 100),Z6350,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3430⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨Z1720,(R Z5490 u117 117),Z1720,Z1720⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6725,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4069,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R Z5106 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5755,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2848,Z7056,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R Z4286 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,Z5238,Z1217,Z1217⟩,⟨Z2204,Z6106,Z2204,Z2204⟩,⟨(R u126 Z3207 126),(R Z7591 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4425,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2342 u125 125),Z6422,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503⟩,⟨⟨(R u71 Z751 71),Z4957,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z5534 u93 93),Z1756,Z1756⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6789 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4131 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1099 u54 54),(R Z5139 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u40 Z2044 40),Z5804,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2939 57),Z7208,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4307 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1251 57),(R Z5317 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2230,Z6178,Z2230,Z2230⟩,Z3326⟩,⟨⟨Z606,Z4594,Z606,Z606⟩,⟨(R u127 Z1586 127),(R Z5401 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2401,Z6518,Z2401,Z2401⟩,Z3551⟩,⟨⟨(R u65 Z847 65),(R Z4977 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R (R Z5555 u93 93) u117 117),Z1808,Z1808⟩,⟨(R Z2634 u52 52),Z6832,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4985,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5562 u93 93) u117 117),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2642 116),Z6859,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5148 u84 84),Z1114,Z1114⟩,⟨(R u40 Z2054 40),Z5820,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2947 57),(R Z7253 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4328,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5322 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2236,Z6198,Z2236,Z2236⟩,Z3339⟩,⟨⟨Z625,Z4614,Z625,Z625⟩,⟨(R Z1600 u93 93),(R (R Z5408 u90 90) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2423,(R Z6542 u28 28),Z2423,Z2423⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R (R Z5057 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u117 117),Z5608,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6898,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z291,(R Z4200 u93 93),Z291,Z291⟩,⟨(R u7 Z1145 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R (R Z7413 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z462 u12 12),(R Z4371 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,(R Z5342 u90 90),Z1378,Z1378⟩,⟨Z2271,(R Z6298 u80 80),Z2271,Z2271⟩,Z3386⟩,⟨⟨(R u30 Z666 30),(R Z4716 u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1692 65),Z5457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6642,Z2454,Z2454⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3903 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5080 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,Z5636,Z1969,Z1969⟩,⟨(R u126 Z2816 126),(R Z6949 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4270 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1189,(R Z5224 u93 93),Z1189,Z1189⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨(R u121 Z3060 121),Z7548,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4400 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5370 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,Z3449⟩,⟨⟨(R u7 Z716 7),(R Z4942 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),(R Z5511 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2518 57),Z6737,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4098,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5769,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2859 127),(R Z7073 u80 80),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4292 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5271,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z6126,Z2212,Z2212⟩,⟨(R u127 Z3257 127),Z7627,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z586 76),Z4542,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5388 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2377 126),Z6450,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3515⟩,⟨⟨Z782,Z4964,Z782,Z782⟩,⟨Z1782,(R Z5540 u93 93),Z1782,Z1782⟩,⟨Z2596,Z6800,Z2596,Z2596⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,Z5012,Z875,Z875⟩,⟨(R u100 Z1859 100),(R Z5567 u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2646 116),Z6885,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5153 u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z5844,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z7287,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4338,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R (R Z5327 u90 90) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2240,Z6218,Z2240,Z2240⟩,Z3355⟩,⟨⟨Z647,Z4638,Z647,Z647⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5413 u90 90) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u127 Z2433 127),(R Z6566 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z5063 u84 84),Z922,Z922⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6909,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z295,Z4231,Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z5197 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z5994,Z2131,Z2131⟩,⟨(R u57 Z3032 57),Z7494,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4382 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1386,(R Z5346 u90 90),Z1386,Z1386⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6314 u80 80),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3415⟩,⟨⟨Z687,(R Z4912 u84 84),Z687,Z687⟩,⟨(R u65 Z1700 65),Z5466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u40 Z2472 40),Z6690,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4059 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R (R Z5085 u84 84) u90 90),Z973,Z973⟩,⟨(R Z1974 u104 104),Z5717,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2826,(R Z6995 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),(R Z4275 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1201,(R Z5228 u93 93),Z1201,Z1201⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4407 u93 93) u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1458,(R Z5375 u90 90),Z1458,Z1458⟩,⟨(R (R Z2320 u46 46) u61 61),Z6390,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R u7 Z723 7),(R Z4946 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5515 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4110,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5117 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5786,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2874 u117 117),(R Z7097 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4297 u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),Z5286,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2220,Z6142,Z2220,Z2220⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7742 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4562,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1558,(R (R Z5393 u90 90) u117 117),Z1558,Z1558⟩,⟨(R u126 Z2386 126),Z6478,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3522⟩,⟨⟨(R u1 Z814 1),(R Z4970 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),(R (R Z5547 u93 93) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2605,Z6811,Z2605,Z2605⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,Z5019,Z885,Z885⟩,⟨Z1871,(R Z5572 u93 93),Z1871,Z1871⟩,⟨Z2651,Z6889,Z2651,Z2651⟩⟩,⟨⟨Z247,(R Z4180 u84 84),Z247,Z247⟩,⟨(R Z1128 u94 94),(R Z5165 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5857 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z7298 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4350,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R (R Z5332 u90 90) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2245,Z6238,Z2245,Z2245⟩,Z3373⟩,⟨⟨Z652,Z4668,Z652,Z652⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5421 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2438,Z6586,Z2438,Z2438⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R (R Z5069 u84 84) u117 117),Z938,Z938⟩,⟨(R u40 Z1937 40),Z5619,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6920,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4256 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5201 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6014,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z7503,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4390 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,(R Z5350 u90 90),Z1390,Z1390⟩,⟨(R u100 Z2282 100),(R Z6334 u80 80),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3425⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4922,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1706,Z5482,Z1706,Z1706⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6716 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4066 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5102 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5740,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2832,Z7015,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z328 71),(R Z4282 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1207,(R Z5232 u93 93),Z1207,Z1207⟩,⟨Z2196,Z6090,Z2196,Z2196⟩,⟨(R Z3120 u128 128),(R Z7588 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z531,(R Z4414 u93 93),Z531,Z531⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,Z3495⟩,⟨⟨(R u71 Z746 71),(R Z4950 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1753 100),(R Z5519 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2560,(R Z6781 u80 80),Z2560,Z2560⟩,Z3726⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4126 u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u30 Z1087 30),(R (R Z5123 u84 84) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2024 u104 104),Z5800,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u116 Z2911 116),Z7179,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4302 u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1244 57),(R (R Z5313 u90 90) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2225,Z6166,Z2225,Z2225⟩,⟨Z3321,(R Z7763 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4582,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1579 u63 63),(R Z5398 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2393 126),Z6502,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨(R u65 Z840 65),(R Z4974 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1796 100),(R Z5552 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2629,Z6817,Z2629,Z2629⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5036,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R Z5584 u93 93),Z1897,Z1897⟩,⟨(R u116 Z2693 116),Z6893,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z287,(R Z4192 u90 90),Z287,Z287⟩,⟨(R u7 Z1137 7),(R Z5173 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z5962,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7384,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z447,Z4360,Z447,Z447⟩,⟨Z1373,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1373,Z1373⟩,⟨(R (R Z2267 u12 12) u36 36),Z6258,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3380⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5425 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2443 127),Z6614,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R (R Z5075 u84 84) u90 90),Z943,Z943⟩,⟨Z1957,Z5627,Z1957,Z1957⟩,⟨(R u126 Z2809 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4261 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z5205 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6034,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7516,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z512,(R Z4395 u93 93),Z512,Z512⟩,⟨(R u76 Z1426 76),(R Z5366 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6354,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3441⟩,⟨⟨(R u7 Z707 7),(R Z4937 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z5492,Z1729,Z1729⟩,⟨Z2507,Z6727,Z2507,Z2507⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R (R Z5107 u84 84) u93 93),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5757 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2849 u63 63),(R Z7058 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4287 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z5240,Z1222,Z1222⟩,⟨Z2206,(R Z6110 u80 80),Z2206,Z2206⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7593 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4440,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2344 u125 125),Z6426,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩,⟨⟨Z774,Z4958,Z774,Z774⟩,⟨Z1758,(R Z5535 u93 93),Z1758,Z1758⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6795,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4134 u84 84) u93 93),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1103,(R Z5140 u84 84),Z1103,Z1103⟩,⟨(R u40 Z2046 40),Z5805,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 Z2940 57),(R Z7217 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4308 u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1276 121),(R Z5318 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z6182,Z2232,Z2232⟩,Z3327⟩,⟨⟨Z615,Z4596,Z615,Z615⟩,⟨(R u127 Z1588 127),(R Z5403 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2402,Z6522,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R u65 Z849 65),Z4980,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5556 u93 93),Z1817,Z1817⟩,⟨(R Z2635 u52 52),Z6833,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33730 ok33730)
