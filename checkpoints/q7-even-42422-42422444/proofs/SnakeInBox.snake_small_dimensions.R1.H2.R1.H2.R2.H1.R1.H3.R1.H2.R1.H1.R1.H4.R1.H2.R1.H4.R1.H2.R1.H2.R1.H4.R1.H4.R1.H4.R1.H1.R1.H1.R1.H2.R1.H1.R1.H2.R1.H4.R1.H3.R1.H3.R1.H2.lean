import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s35817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (node (lf 10773096719422698307588) (lf 1053952273028038728) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111478853827) (lf 9150539918246993887276) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212065) (lf 8191120057635816423436) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 106507) (lf 3178841) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 116560447045686) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 999900282681540634) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 123154362793995) (lf 3422740499) (lf 3422740499)) (node (lf 1466533) (lf 7379472334386467536924) (lf 1466533) (lf 1466533)) (node (lf 1728707) (lf 8634103163766457532500) (lf 1728707) (lf 1728707)) (node (lf 17248936113) (lf 7305793449980110340134) (lf 17248936113) (lf 17248936113))) (node (node (lf 1302559) (lf 864785690750451723) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 1008906378532012072) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930391) (lf 7305703361494888349704) (lf 136904298930391) (lf 136904298930391)) (node (lf 7449862207) (lf 7969930293024530235454) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1597573) (lf 3522861) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1026943869671735392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 7896044233139708969014) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445746397716005126304) (lf 8781505939988143390732) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 774704907479523466) (lf 3457381) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468971) (lf 109964048269376) (lf 7449468971) (lf 7449468971)) (node (lf 12249124504285802479628) (lf 8486403099391829803072) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 61030211084331) (lf 7969849211738563002400) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1745053) (lf 13422362631) (lf 1745053) (lf 1745053)) (node (lf 135802505339063) (lf 8264979100320919928860) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832804037) (lf 9150639029324633423974) (lf 14832804037) (lf 14832804037)) (node (lf 679987) (lf 7969876238833885413418) (lf 679987) (lf 679987))) (node (node (lf 12819095707) (lf 1116987274648551468) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299262110) (lf 1117002666804314152) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967005387) (lf 7453367386077380771848) (lf 14967005387) (lf 14967005387)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 4630814725) (lf 4630814725)) (node (lf 58827831861283) (lf 116558702215196) (lf 58827831861283) (lf 58827831861283)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 7010510428015306260502) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695883) (lf 3342703) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 123159530176596) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966989007) (lf 9150593972437638709312) (lf 14966989007) (lf 14966989007)) (node (lf 1062978719843958954) (lf 7969759141945038684196) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85231410240267290920763402) (lf 15704580202) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 8633977032190565351452) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804250415303) (lf 7674476113383164837896) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 7969885249331675054128) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863954589) (lf 954865384912748602) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 7822239236948668891180) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843421) (lf 6051207673089068548108) (lf 1843421) (lf 1843421)) (lf 3293453))) (node (node (node (lf 1122439) (lf 3490121) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 15704342568) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013063) (lf 9150620988537844842550) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 7969876227838769135638) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 8412724213885960978504) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449960551) (lf 8781623046772594769956) (lf 7449960551) (lf 7449960551))) (node (node (lf 33537319477261) (lf 1008892084880637963) (lf 33537319477261) (lf 33537319477261)) (node (lf 104466155389082) (lf 8634112140179386712092) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287348821) (lf 828752500516749320) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161204) (lf 972886383511928902) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3422871587) (lf 954868679756480523) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 7896071249239915102252) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162911) (lf 8781343810401557757964) (lf 123710025162911) (lf 123710025162911)) (lf 3277083)))) (node (node (node (node (lf 548869) (lf 3424553) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 1008922873824018516) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853765) (lf 8412724198492798189612) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490641) (lf 7453277316283856453644) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155211) (lf 3244383) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 126456051843126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772246211) (lf 8265105217603160948794) (lf 15772246211) (lf 15772246211)) (node (lf 9076870067985174806694) (lf 828753601639006240) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269907) (lf 327691) (lf 1269907) (lf 1269907)) (node (lf 30239992635415) (lf 8486276978811053899804) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076869) (lf 9150639019429028773972) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105553) (lf 7969885243834116915238) (lf 2105553) (lf 2105553))) (node (node (lf 6375612447) (lf 954857684640038923) (lf 6375612447) (lf 6375612447)) (node (lf 4228309023) (lf 864793387331960872) (lf 4228309023) (lf 4228309023)) (node (lf 136903762026697) (lf 855785093397463048) (lf 136903762026697) (lf 136903762026697)) (node (lf 210014103650366) (lf 7674737355146901635140) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 1117015861950873696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 8633913996089433210934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 7674737324360576057356) (lf 6913040483) (lf 6913040483))) (node (node (lf 385035) (lf 3424615) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 125357211287616) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 8265096213702441074752) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164705535279146) (lf 7969876233336327274528) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10256632915856606773254) (lf 14228185172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 9150422815860589019164) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775720983) (lf 101166210785318) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 855785096081817648) (lf 2023603) (lf 2023603))) (node (node (lf 14966841503) (lf 864791188308672523) (lf 14966841503) (lf 14966841503)) (node (lf 35738356260897) (lf 1117009263874179112) (lf 35738356260897) (lf 35738356260897)) (node (lf 122060556353738) (lf 8781532959386884407304) (lf 122060556353738) (lf 122060556353738)) (node (lf 3547567) (lf 8191327257303536304202) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 126454307012636) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852103) (lf 8265096208204882935862) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382426148) (lf 828759098526138390) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 136353669906516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972615) (lf 9150639008433912496192) (lf 14966972615) (lf 14966972615)) (node (lf 893035) (lf 7969786163542802956324) (lf 893035) (lf 893035))) (node (node (lf 102815008792731) (lf 16644137080) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 8486457122796149047324) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 7231799291609604079624) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 8781623053369664536624) (lf 7986798679) (lf 7986798679))) (node (node (lf 123708011454621) (lf 1008908580441292858) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119024) (lf 8633895976193365557292) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101304989) (lf 5903651734897633214476) (lf 15101304989) (lf 15101304989)) (lf 3260687))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 33538124898317) (lf 105564659515436) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502125705) (lf 8265006138411358617658) (lf 119310502125705) (lf 119310502125705)) (node (lf 13208400242012121219142) (lf 7969930271034297679894) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 819740897712603164) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 16040943847) (lf 7969786164642314584102) (lf 16040943847) (lf 16040943847))) (node (node (lf 10478164998020038606860) (lf 94567328481320) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094124077) (lf 900814488306286632) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769431) (lf 7969732104954111623176) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130745) (lf 972888582535184458) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013838499) (lf 1008911876090232843) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 8633941012189639344172) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297)) (lf 3391773)))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 1053958868151468043) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954873085387358340) (lf 8634103141776224976940) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123709890896033) (lf 882806691430170636) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 109963645616186) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241738821) (lf 8634085135074296856634) (lf 6241738821) (lf 6241738821)) (node (lf 2040039) (lf 7969786161343779700768) (lf 2040039) (lf 2040039))) (node (node (lf 12013723795) (lf 11543863340) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 7084369465202851627036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879364) (lf 8634112172065223917654) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153052362329948336) (lf 8191327237512327004198) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 4228112407) (lf 1008900883859898412) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405471) (lf 1026922976333217832) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117012018962530504) (lf 936849886690279432) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2105569) (lf 7969903274725300846660) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 1117019160485757030) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393151171) (lf 7896071254737473241142) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504023779) (lf 7969903243938975268876) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 3391851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 116561655005256) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 9150539929242110165056) (lf 5302214727) (lf 5302214727)) (node (lf 130307900137643) (lf 7969885240535582031904) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 118209782145171) (lf 15033171979) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 8265006121918684200988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 5682227753418909384712) (lf 52232641372183) (lf 52232641372183)) (node (lf 135255098540210) (lf 7231979457584931782704) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 35736342732817) (lf 963870384875814966) (lf 35736342732817) (lf 35736342732817)) (node (lf 11806208975238779502624) (lf 1035951066443415592) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122059885199514) (lf 7674755336560062316552) (lf 122059885199514) (lf 122059885199514)) (lf 3227913))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 102816082649251) (lf 12482723880) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120437257) (lf 8412679167994082541622) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676963) (lf 8191147084731138834454) (lf 15906676963) (lf 15906676963))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 128657222615126) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 8486457146985404858440) (lf 1712209) (lf 1712209)) (node (lf 892973) (lf 7305793448880598712356) (lf 892973) (lf 892973))) (node (node (lf 12550643867) (lf 837755296490422283) (lf 12550643867) (lf 12550643867)) (node (lf 11584825526706189451290) (lf 8486466129995403804700) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 135804653068439) (lf 8191029983444245594120) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 972881985465417790) (lf 16712130775) (lf 16712130775))) (node (node (lf 1008911880453079196) (lf 1035930177937129530) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1597507) (lf 7896044227642150830124) (lf 1597507) (lf 1597507)) (node (lf 6510338127) (lf 828747003226963980) (lf 6510338127) (lf 6510338127)) (lf 3211543))) (node (node (node (lf 79791760605864921497911300) (lf 3260753) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651620) (lf 123156845821996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 9150449853951027707962) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911075) (lf 6272640667264605274138) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879456905) (lf 3408255) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 954848888546983964) (lf 1466515) (lf 1466515)) (node (lf 12470386349580669698066) (lf 8265105231896812109908) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 131407411994831) (lf 909828290939273254) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537361549) (lf 117656804573224) (lf 10537361549) (lf 10537361549)) (node (lf 4094009373) (lf 1026915279751708712) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865737) (lf 7305658325498614562824) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 1071978769453793374) (lf 893021) (lf 893021))) (node (node (lf 15235080355) (lf 954873077803057159) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 828753600296828940) (lf 53332555735073) (lf 53332555735073)) (lf 3178785)))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 1117010364392734806) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276696404100) (lf 9150638997438796218412) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 141302345375905) (lf 972878683977744396) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 95118293049477) (lf 3514795) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (node (lf 6241787917) (lf 7822320312737077985344) (lf 6241787917) (lf 6241787917)) (node (lf 1876169) (lf 909828290536620064) (lf 1876169) (lf 1876169))) (node (node (lf 14295474323) (lf 12483387450) (lf 14295474323) (lf 14295474323)) (node (lf 101717107957927) (lf 8412535038512355262492) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804051) (lf 9150612004428334268512) (lf 14832804051) (lf 14832804051)) (node (lf 974931) (lf 855785095679164458) (lf 974931) (lf 974931))) (node (node (lf 10805829783) (lf 1035922481355735084) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 954873077803057192) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967087259) (lf 7305766411889671651336) (lf 14967087259) (lf 14967087259)) (node (lf 3195139) (lf 8191327254005001420868) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (node (lf 1333088032240467976) (lf 100066027552796) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8486430125394151096454) (lf 8633941017687197483062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772475619) (lf 828750302432985110) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 3539307) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 9150548936441364922432) (lf 7449731143) (lf 7449731143)) (node (lf 129207851638955) (lf 828753601907441700) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 963870385950048390) (lf 15436144742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 7822320292945868685340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 828739306377019400) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 7305793455477668479024) (lf 2023543) (lf 2023543))) (node (node (lf 10625756950164884652048) (lf 864793387331960843) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 1117021358502264872) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321693) (lf 8781587002582412951560) (lf 6510321693) (lf 6510321693)) (lf 3178765))) (node (node (node (lf 73735) (lf 3260743) (lf 73735) (lf 73735)) (node (lf 8633913991695816810634) (lf 14362001448) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455614661) (lf 8486511180285328752694) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 7305766419586253045782) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957261) (lf 3539321) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 128657893703776) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 8412679177889687191624) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941733) (lf 7969885242734605287460) (lf 1941733) (lf 1941733))) (node (node (lf 1286173) (lf 954848888546885643) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 8634085118581622439964) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 7305631303900850290696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 972885284000301124) (lf 16577650871) (lf 16577650871))) (node (node (lf 1335331) (lf 1116994970222805003) (lf 1335331) (lf 1335331)) (node (lf 5570617411) (lf 8633913990591875072044) (lf 5570617411) (lf 5570617411)) (node (lf 15101321431) (lf 7453178237092054122508) (lf 15101321431) (lf 15101321431)) (lf 3326231))) (node (node (node (lf 109960357789828) (lf 3424597) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 8412616119798322495546) (lf 14564335817) (lf 14564335817)) (node (lf 16040911047) (lf 7674611231267590848538) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1053928081825529884) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 8486511196778003169364) (lf 14295916691) (lf 14295916691)) (node (lf 16040960177) (lf 1071957877524906022) (lf 16040960177) (lf 16040960177))) (node (node (lf 14832378013) (lf 136347495235595) (lf 14832378013) (lf 14832378013)) (node (lf 4362592315) (lf 837769590141796392) (lf 4362592315) (lf 4362592315)) (node (lf 123709622509781) (lf 7674611221371986198536) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105581) (lf 8781532989073698357310) (lf 2105581) (lf 2105581))) (node (node (lf 1351717) (lf 1008916274136809479) (lf 1351717) (lf 1351717)) (node (lf 6778593349) (lf 7896161321232462676012) (lf 6778593349) (lf 6778593349)) (node (lf 12986944728738332016672) (lf 828755799320117260) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3326241))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 1053952271081603083) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 8412679162496524402732) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179345) (lf 7010555458514021908492) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 221195) (lf 3277145) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 117659958689846) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175328513094792527882) (lf 8412670162993851039802) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407143526599) (lf 7453340374375221149722) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570224147) (lf 10470088732) (lf 5570224147) (lf 5570224147)) (node (lf 1515685) (lf 7822194192156302082076) (lf 1515685) (lf 1515685)) (node (lf 1728659) (lf 9150611997831264501844) (lf 1728659) (lf 1728659)) (node (lf 1941713) (lf 7674728331454972461094) (lf 1941713) (lf 1941713))) (node (node (lf 2214846491) (lf 900814492534374444) (lf 2214846491) (lf 2214846491)) (node (lf 4228341815) (lf 1026920777309929512) (lf 4228341815) (lf 4228341815)) (node (lf 136903762043081) (lf 7674638242969750470664) (lf 136903762043081) (lf 136903762043081)) (node (lf 210014640652382) (lf 8191291221909447508030) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 127005875298467) (lf 1035951068658057312) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 8264979114614571089974) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445746397715736690848) (lf 7305793435686459179020) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 774704907278172292) (lf 3506533) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243495) (lf 116561118134336) (lf 4228243495) (lf 4228243495)) (node (lf 12249124504285399777292) (lf 8633977051981774651456) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 61030076604459) (lf 8191210140623480274976) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1745029) (lf 13422878792) (lf 1745029) (lf 1745029)) (node (lf 135802102669479) (lf 8412553052910864777244) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 936823497136144392) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13651122103079349665842) (lf 7674737340853250474026) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14966579355) (lf 1116987273641295883) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 1008922871206674472) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967005339) (lf 7674728314962298044424) (lf 14967005339) (lf 14967005339)) (node (lf 3326211) (lf 8191291226307494019142) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 117658213859356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 8412616117599299239990) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 7969741119849947774998) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 125358553464916) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893198023) (lf 8486529200181396406336) (lf 13893198023) (lf 13893198023)) (node (lf 1071985919098699946) (lf 828759099465662500) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10404098780955983101962) (lf 15704342539) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 9150485866255372320796) (lf 16711688377) (lf 16711688377)) (node (lf 119311441649815) (lf 7969624018563054534664) (lf 119311441649815) (lf 119311441649815)) (node (lf 974951) (lf 8191246178216592326704) (lf 974951) (lf 974951))) (node (node (lf 123708011454623) (lf 963872580610506763) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695665) (lf 8264961094718503436332) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810645) (lf 6272568601973985820684) (lf 1810645) (lf 1810645)) (lf 3162383))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 16643981352) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 7379562422871689527354) (lf 14027399367) (lf 14027399367)) (node (lf 56631493189671) (lf 7674737329858134196246) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 136354877866086) (lf 3691405347) (lf 3691405347)) (node (lf 14027399313) (lf 8486511190180933402696) (lf 14027399313) (lf 14027399313)) (node (lf 7449927759) (lf 828755801064947750) (lf 7449927759) (lf 7449927759))) (node (node (lf 51129505521677) (lf 1026906483658555403) (lf 51129505521677) (lf 51129505521677)) (node (lf 102816283967642) (lf 819749693805658152) (lf 102816283967642) (lf 102816283967642)) (node (lf 48934106603593) (lf 7231862342004387381256) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 999907981276201030) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6644097059) (lf 954868683447631936) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 8265006130714777223212) (lf 15235326147) (lf 15235326147)) (node (lf 14967038159) (lf 828750301761896460) (lf 14967038159) (lf 14967038159)) (lf 3293467)))) (node (node (node (node (lf 155659) (lf 3457321) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1008922874092453972) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 8486511174787770613804) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025113761) (lf 7674638245168773726220) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3277151) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 128655075131446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1053955576127045770) (lf 9150548933142830039098) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892581) (lf 7674593220167616217120) (lf 1892581) (lf 1892581))) (node (node (lf 1466515) (lf 1138728) (lf 1466515) (lf 1466515)) (node (lf 34638307581975) (lf 8633850931400998748188) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 8412724221582542372950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105521) (lf 8191246172719034187814) (lf 2105521) (lf 2105521))) (node (node (lf 2080595991) (lf 963864887317676076) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 900822184887795752) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930377) (lf 882806691161735176) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105593) (lf 7969885260326791331908) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 1117015860944044043) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118210990497987) (lf 9150422830154240180278) (lf 118210990497987) (lf 118210990497987)) (node (lf 7181475939) (lf 7969885229540465754124) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 3457383) (lf 647179) (lf 647179)) (node (lf 11879702695) (lf 126456722931776) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 8412670166292385923136) (lf 5436465223) (lf 5436465223)) (node (lf 13355929156955920744490) (lf 8191237162221244547104) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10256777031044682629126) (lf 14228217940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 7379562406379015110684) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 909831586185822270) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 882806693846089776) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 900819990092513334) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1026938369496236072) (lf 35738356162593) (lf 35738356162593)) (node (lf 122060556353690) (lf 7674737322161552801800) (lf 122060556353690) (lf 122060556353690)) (node (lf 3383707) (lf 8781623067663315697738) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3473729) (lf 1155205) (lf 1155205)) (node (lf 102815948431523) (lf 128653330300956) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453641) (lf 8412670160794827784246) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604253569890156580) (lf 7010555464011580047382) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 11215841098488869093392) (lf 123159664394326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714439) (lf 7896161336625625464904) (lf 16040714439) (lf 16040714439)) (node (lf 7315742765) (lf 855785095276511268) (lf 7315742765) (lf 7315742765))) (node (node (lf 10671595675) (lf 774704900767711243) (lf 10671595675) (lf 10671595675)) (node (lf 11584834534455804051498) (lf 8634031075386093895708) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 118211661586583) (lf 7305586267904576503816) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 882809992917844030) (lf 7986798647) (lf 7986798647))) (node (node (lf 123708011454609) (lf 1026922978682372154) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620231119008) (lf 7084387488397454164012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832803997) (lf 6125012663782550487052) (lf 14832803997) (lf 14832803997)) (lf 3293455))) (node (node (node (lf 40134926016521) (lf 3490125) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055082509) (lf 109962706092076) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 8412580091001303466042) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219110) (lf 8191291199919214952470) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 1499315) (lf 837755296490520604) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 8634103157169387765832) (lf 5839167571) (lf 5839167571)) (node (lf 16040943823) (lf 855785095410728998) (lf 16040943823) (lf 16040943823))) (node (node (lf 10478164998020239958028) (lf 102258474024971) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094124061) (lf 954857684640038952) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882121) (lf 828753600028393480) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018073) (lf 972891881070067792) (lf 17249018073) (lf 17249018073))) (node (node (lf 15235063971) (lf 1026926274868150283) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 9150449846254446313516) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 7010501415318493364236) (lf 53332690018385) (lf 53332690018385)) (lf 3473693)))) (node (node (node (node (lf 548883) (lf 3260715) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1117009264881107028) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 9150611975841031946284) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345441489) (lf 891813890684928012) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3020136461) (lf 3408225) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (node (lf 5033730061) (lf 8486529196882861523002) (lf 5033730061) (lf 5033730061)) (node (lf 1892553) (lf 855785095008075808) (lf 1892553) (lf 1892553))) (node (node (lf 14161207443) (lf 12214919222) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 7379517370382741323804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308438262711230532) (lf 9150621006130030886998) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 974965) (lf 8781623047872106397734) (lf 974965) (lf 974965))) (node (node (lf 6375596055) (lf 1026915282100977708) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 954868679756480552) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117015867454570696) (lf 972878683709308936) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105537) (lf 7969930296323065118788) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1117021358502264843) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044291) (lf 8265006136212335362102) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 8781623033578455236620) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187979) (lf 3441003) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 8265105220901695832128) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962059) (lf 7969903254934091546656) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 118209782210711) (lf 15033524320) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 8412580074508629049372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 5903588682303826657288) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991349) (lf 7305766433879904206896) (lf 991349) (lf 991349))) (node (node (lf 53330676293661) (lf 1008906381149601846) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 1053965465221333032) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810525) (lf 7969903241739952013320) (lf 1810525) (lf 1810525)) (lf 3260681))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 12885426216) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166948361) (lf 8634040096878999814198) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789637) (lf 855785094336987158) (lf 15369789637) (lf 15369789637))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 136353804124246) (lf 12953460911) (lf 12953460911)) (node (lf 6510223433) (lf 8634031099575349706824) (lf 6510223433) (lf 6510223433)) (node (lf 1941739) (lf 7674728330355460833316) (lf 1941739) (lf 1941739))) (node (node (lf 12550660251) (lf 837755301926486044) (lf 12550660251) (lf 12550660251)) (node (lf 11584834533905444192282) (lf 8634040082585348653084) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798002144061571270) (lf 7674539163777948139528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 891820490707484740) (lf 16712130743) (lf 16712130743))) (node (node (lf 8265006124671624773776) (lf 1053944576446644282) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 8264979109117012951084) (lf 4765294659) (lf 4765294659)) (node (lf 6376054863) (lf 7010456379322219577356) (lf 6376054863) (lf 6376054863)) (lf 3227927))) (node (node (node (lf 79174032212100) (lf 3342673) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238059478307651596) (lf 125355869110316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270277) (lf 7822320309438543102010) (lf 14564270277) (lf 14564270277)) (node (lf 15504007367) (lf 828753601236353050) (lf 15504007367) (lf 15504007367))) (node (node (lf 14026940553) (lf 3441023) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 1008892084880736284) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 8412679184486756958292) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 936849888703545382) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14832345243) (lf 123154362794024) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 1035922479140667432) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 7674593206973476683784) (lf 66526963769417) (lf 66526963769417)) (node (lf 892989) (lf 7305793463174249873470) (lf 892989) (lf 892989))) (node (node (lf 12013887651) (lf 954873077803057163) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715075) (lf 8412616112101741101100) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332287299617) (lf 7010510422517748121612) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1026943867054456839) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191888) (lf 7305766414088694906892) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (node (lf 7315529741) (lf 7896107289032050409536) (lf 7315529741) (lf 7315529741)) (node (lf 2040009) (lf 936849888300892192) (lf 2040009) (lf 2040009))) (node (node (lf 1745043) (lf 12885426183) (lf 1745043) (lf 1745043)) (node (lf 101717107957911) (lf 7084387479601361141788) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916741) (lf 8634112179761805312100) (lf 14295916741) (lf 14295916741)) (node (lf 974899) (lf 972878685991010346) (lf 974899) (lf 974899))) (node (node (lf 12819112095) (lf 1053936879865249836) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 963880277192015912) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832787659) (lf 7674701293364533772296) (lf 14832787659) (lf 14832787659)) (node (lf 3219847) (lf 8781623064364780814404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508168) (lf 102265050841116) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8486466154191170060422) (lf 9150449851752004452406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007363) (lf 6272631657866327261206) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 3162479) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 8412724209487914467392) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458690250) (lf 7305658340891777351716) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 963870386419851398) (lf 15435874315) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 8265042150715703230492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 7231754255613330292744) (lf 122610110881991) (lf 122610110881991)) (node (lf 991351) (lf 7674728336952530599984) (lf 991351) (lf 991351))) (node (node (lf 87046201075363972919820304) (lf 864793392365174842) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197744825) (lf 6863008545114027376684) (lf 141300197744825) (lf 141300197744825)) (node (lf 761941) (lf 8191327221019652587528) (lf 761941) (lf 761941)) (lf 3195149))) (node (node (node (lf 188423) (lf 3293511) (lf 188423) (lf 188423)) (node (lf 8633913990596238000266) (lf 15033172008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502125765) (lf 9150593966940080570422) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 7969849206241004863510) (lf 15906676901) (lf 15906676901))) (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 136354475212896) (lf 12953460881) (lf 12953460881)) (node (lf 14027448521) (lf 8486466154184659615816) (lf 14027448521) (lf 14027448521)) (node (lf 1941677) (lf 8191246171619522560036) (lf 1941677) (lf 1941677))) (node (node (lf 18143888236557) (lf 963856091224653852) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 9150593952646429409308) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002144061472918) (lf 7674566185375712411656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117028512710705334) (lf 1071964475802632260) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2617548835) (lf 900825487650652224) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 9150422824656682041388) (lf 6644359235) (lf 6644359235)) (node (lf 15101321423) (lf 7674539165976971395084) (lf 15101321423) (lf 15101321423)) (lf 3162395))) (node (node (node (lf 109960827576454) (lf 3473749) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399305) (lf 8633977048683239768122) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 8191120065332397817882) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252833928) (lf 1105931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 6715389547731715719196) (lf 12550824083) (lf 12550824083)) (node (lf 1761491) (lf 8634085149367948017748) (lf 1761491) (lf 1761491)) (node (lf 2105583) (lf 7231979452087373643814) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 819749699241558060) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356211759) (lf 864791188308672552) (lf 35738356211759) (lf 35738356211759)) (node (lf 119311441764553) (lf 7969759126551875895304) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105565) (lf 7674737351848366751806) (lf 2105565) (lf 2105565))) (node (node (lf 55528088969251) (lf 1008916276754251848) (lf 55528088969251) (lf 55528088969251)) (node (lf 55531042054213) (lf 8412670155297269645356) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 7010528436916257636364) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 1117002667811340360) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 8486466138791496826924) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490649) (lf 7231916387398939181068) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 352267) (lf 3342681) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 123157516910646) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 8486457139288823463994) (lf 13893198019) (lf 13893198019)) (node (lf 127008828350631) (lf 7305793443383040573466) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570256915) (lf 10469212171) (lf 5570256915) (lf 5570256915)) (node (lf 12349489316) (lf 8264916049926136627228) (lf 12349489316) (lf 12349489316)) (node (lf 1744981) (lf 8634112170965712289876) (lf 1744981) (lf 1744981)) (node (lf 1941681) (lf 7969876236634862157862) (lf 1941681) (lf 1941681))) (node (node (lf 2214846487) (lf 900814488306286603) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 1053942375476805672) (lf 4228341791) (lf 4228341791)) (node (lf 123709622493385) (lf 7969786148149640167432) (lf 123709622493385) (lf 123709622493385)) (node (lf 210014640652350) (lf 8781623061066245931070) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 1053965467167572064) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 8412553067204515938358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445746396616225063072) (lf 7674728317161321299980) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 139275) (lf 3539301) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 117660629778496) (lf 7449468967) (lf 7449468967)) (node (lf 12249124504285802430476) (lf 9150485886046581620800) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13355938164705535475786) (lf 7305793446681575456800) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 116558702723204) (lf 13422362635) (lf 116558702723204) (lf 116558702723204)) (node (lf 135802102669463) (lf 8486340029205837201436) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 693631316280950796) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8191327239711350259754) (lf 2023651) (lf 2023651))) (node (node (lf 12819095703) (lf 837769590141796363) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 1026937269984591912) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14966939803) (lf 7969876220142187741192) (lf 14966939803) (lf 14966939803)) (node (lf 3449251) (lf 8781587036667273412678) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 90068884532267570048622602) (lf 123155772080156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964805) (lf 8633977046484216512566) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 8191102048734865047574) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (node (lf 26941055115281) (lf 126458065109076) (lf 26941055115281) (lf 26941055115281)) (node (lf 14966972619) (lf 8634103152771341254720) (lf 14966972619) (lf 14966972619)) (node (lf 1941613) (lf 7010555471708161441828) (lf 1941613) (lf 1941613))) (node (node (lf 10404224882845128286218) (lf 16644104312) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 136352328261814) (lf 8265096193911231774748) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804250415255) (lf 6493929528659879837704) (lf 135804250415255) (lf 135804250415255)) (node (lf 974935) (lf 7969930285327948841008) (lf 974935) (lf 974935))) (node (node (lf 106113677893777) (lf 963872584167505978) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197630113) (lf 8412535047308448284716) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810589) (lf 6493929530858903093260) (lf 1810589) (lf 1810589)) (lf 3211535))) (node (node (node (lf 1368199) (lf 3375437) (lf 1368199) (lf 1368199)) (node (lf 33538124898341) (lf 100067101294636) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 7822284280641524072506) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029808136231) (lf 7969885235038023893014) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 136355146301546) (lf 3691405331) (lf 3691405331)) (node (lf 15101206673) (lf 8634085142770878251080) (lf 15101206673) (lf 15101206673)) (node (lf 7449927727) (lf 828759099599880230) (lf 7449927727) (lf 7449927727))) (node (node (lf 10478164998020239958042) (lf 1053928081825431563) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 855786745484361882) (lf 837764092583575592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882133) (lf 7305649318299359805448) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307144792) (lf 1071965575314260038) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11208532131) (lf 963875879145439243) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 8412580083304722071596) (lf 13624729795) (lf 13624729795)) (node (lf 14967038111) (lf 7453205258689818394636) (lf 14967038111) (lf 14967038111)) (lf 3326235)))) (node (node (node (node (lf 286731) (lf 3162411) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1026937272333533268) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 9150593961442522431532) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890961617) (lf 7969786150348663422988) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1400971) (lf 3318163) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 136351656640566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436432453) (lf 8412724206189379584058) (lf 5436432453) (lf 5436432453)) (node (lf 16711999717) (lf 7969741125347505913888) (lf 16711999717) (lf 16711999717))) (node (node (lf 1728659) (lf 11543830572) (lf 1728659) (lf 1728659)) (node (lf 65424633159703) (lf 9150359765465805717532) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 9150593984532266614870) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1712305) (lf 7969930279830390702118) (lf 1712305) (lf 1712305))) (node (node (lf 4228112411) (lf 1008900883591462956) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405495) (lf 954865381221548072) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008925627905638600) (lf 891813890416492552) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249018081) (lf 8191246189211708604484) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1053967664244621323) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393167559) (lf 7379562420672666271798) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778806339) (lf 8191246158425383026700) (lf 6778806339) (lf 6778806339))) (node (node (lf 385055) (lf 3539303) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 128655746220096) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 8486457142587358347328) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164155175485482) (lf 8781532972581023940640) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10256777044239291965446) (lf 14362402902) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322647) (lf 7822284264148849655836) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470535) (lf 936853183950094398) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 891813893100847152) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749213) (lf 954863185621057590) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047702576) (lf 1035945568885194792) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122060556288154) (lf 7969885227341442498568) (lf 122060556288154) (lf 122060556288154)) (node (lf 3178761) (lf 8191327260602071187536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 136349911810076) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964745) (lf 8486457137089800208438) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076771388835266596) (lf 7305703369191469744150) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 125358687682646) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16040845519) (lf 8265096218100487585864) (lf 16040845519) (lf 16040845519)) (node (lf 893029) (lf 7674701308757696561188) (lf 893029) (lf 893029))) (node (node (lf 102814874558611) (lf 774704907143184412) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455804051482) (lf 9150539909450900865052) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804653068487) (lf 7674521149379438624776) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 891817192172601406) (lf 7986667575) (lf 7986667575))) (node (node (lf 864779649745649808) (lf 1026922976333217803) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1153027620231053472) (lf 7379535393577343860780) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (lf 3326223))) (node (node (node (lf 9740061023700435124228) (lf 3178833) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538393350157) (lf 116559775957036) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311039013061) (lf 8486367067296275890234) (lf 119311039013061) (lf 119311039013061)) (node (lf 13208400238163494748198) (lf 8781623039076013375510) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 864776894657396764) (lf 1532083) (lf 1532083)) (node (lf 5704933395) (lf 9150611991234194735176) (lf 5704933395) (lf 5704933395)) (node (lf 16040943791) (lf 882806693175001126) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805813403) (lf 109960223064104) (lf 10805813403) (lf 10805813403)) (node (lf 4362575917) (lf 963864884028997672) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332425) (lf 7010510420318724866056) (lf 53332287332425) (lf 53332287332425)) (node (lf 16711884985) (lf 999913478834339920) (lf 16711884985) (lf 16711884985))) (node (node (lf 11476983971) (lf 1053947873035026443) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 7822320301741961707564) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 7969732107153134878732) (lf 53332690018337) (lf 53332690018337)) (lf 3490077)))) (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 1008923973335646294) (lf 30239321546787) (lf 30239321546787)) (node (lf 8412670170696942895236) (lf 8634112148975479734316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709622460577) (lf 909828289194442764) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 117660227125306) (lf 3288719403) (lf 3288719403)) (node (lf 7315529797) (lf 8634103149472806371386) (lf 7315529797) (lf 7315529797)) (node (lf 16711999689) (lf 882806692772347936) (lf 16711999689) (lf 16711999689))) (node (node (lf 12013756563) (lf 12214255627) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 7822239228152575868956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510599237843) (lf 9150639020528540401750) (lf 121510599237843) (lf 121510599237843)) (node (lf 958563) (lf 7010555475006696325162) (lf 958563) (lf 958563))) (node (node (lf 6375858207) (lf 1026915279751708683) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 1008911876090232872) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117015867454554312) (lf 1071957875511640072) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17248821441) (lf 8191291225207982391364) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 10469310492) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023109831) (lf 8412580088802280210486) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789635) (lf 8781650055176219508748) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 8412679173491640680512) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 7969930276531855818784) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 819742003734659206) (lf 15301927012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 8486367050803601473564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110882003) (lf 6051162634893771505672) (lf 122610110882003) (lf 122610110882003)) (node (lf 958565) (lf 7674701315354766327856) (lf 958565) (lf 958565))) (node (node (lf 53330676293649) (lf 1026920777309929483) (lf 53330676293649) (lf 53330676293649)) (node (lf 1441187618913386528) (lf 1117015860944044072) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321749) (lf 7969930263337716285448) (lf 6510321749) (lf 6510321749)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 13422362664) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852041) (lf 9150548930943806783542) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789605) (lf 882806692101259286) (lf 15369789605) (lf 15369789605))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 125359358771296) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223377) (lf 9150539933640156676168) (lf 6510223377) (lf 6510223377)) (node (lf 15906726117) (lf 7969876235535350530084) (lf 15906726117) (lf 15906726117))) (node (node (lf 12550627475) (lf 864776894657298443) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 8412724189696705167388) (lf 105015911276715) (lf 105015911276715)) (node (lf 8191327264458147414166) (lf 828750301493461000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 909834889216999492) (lf 16577781975) (lf 16577781975))) (node (node (lf 1008911880453079184) (lf 1053944574500093963) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5570601027) (lf 8412553061706957799468) (lf 5570601027) (lf 5570601027)) (node (lf 6376054815) (lf 7231817308207136849932) (lf 6376054815) (lf 6376054815)) (lf 3277079))) (node (node (node (lf 900799099506311300) (lf 3342675) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 126455380754476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502109321) (lf 7896107285733515526202) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504007335) (lf 828755800259641370) (lf 15504007335) (lf 15504007335))) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 1026906483658653724) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 9150548947436481200212) (lf 1745107) (lf 1745107)) (node (lf 1076488969238724782) (lf 972878685722574886) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 121506572230797) (lf 125351036780555) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244535) (lf 1053936877918584872) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691792317210438565960) (lf 7969741112153366380552) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 761917) (lf 7674728344649111994430) (lf 761917) (lf 761917))) (node (node (lf 15235113123) (lf 963880277192015879) (lf 15235113123) (lf 15235113123)) (node (lf 6778560579) (lf 8633977040986658373676) (lf 6778560579) (lf 6778560579)) (node (lf 12986944728738600517712) (lf 8191102043237306908684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1026943869403299936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56629748359235) (lf 7379535399074901999670) (lf 56629748359235) (lf 56629748359235)) (node (lf 8302034753247350751392) (lf 7453340366678639755276) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 702640716170477700) (lf 3391845) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 128655343566906) (lf 3154468903) (lf 3154468903)) (node (lf 6241689613) (lf 8265042170506912530496) (lf 6241689613) (lf 6241689613)) (node (lf 136354878750920) (lf 972878685319921696) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1286277) (lf 12886007872) (lf 1286277) (lf 1286277)) (node (lf 105015777091751) (lf 7379535384781250838556) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836821) (lf 9150621013826612281444) (lf 14832836821) (lf 14832836821)) (node (lf 811091) (lf 7969849217236121141290) (lf 811091) (lf 811091))) (node (node (lf 14966595743) (lf 1053936877918584843) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327662) (lf 1008916274136809512) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832787611) (lf 7969849198544423469064) (lf 14832787611) (lf 14832787611)) (node (lf 3227907) (lf 8781650085962545086532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 7822320307239519846454) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007331) (lf 6493992586751244533782) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 3285391) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 8486511185782886891584) (lf 14027448523) (lf 14027448523)) (node (lf 1071986469458690218) (lf 7969741127546529169444) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7896026205551422750854) (lf 15436177510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 8412616103305648078876) (lf 12953526455) (lf 12953526455)) (node (lf 135804653084887) (lf 7305541231908302716936) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 7969876242132420296752) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756967207516225552) (lf 954865384644313146) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691323553) (lf 7084369473998944649260) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820701) (lf 8781623031379431981064) (lf 6241820701) (lf 6241820701)) (lf 3244301))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 15301640232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512069) (lf 8486529194683838267446) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 7305793441184017317910) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 126459138850916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206735) (lf 8634040106774604464200) (lf 15101206735) (lf 15101206735)) (node (lf 15906676909) (lf 7969930278730879074340) (lf 15906676909) (lf 15906676909))) (node (node (lf 51129505521691) (lf 963856087935844363) (lf 51129505521691) (lf 51129505521691)) (node (lf 104466155454634) (lf 8486529180390187106332) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798001593970114710) (lf 7969714090555602108424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 909835988728627270) (lf 2039929) (lf 2039929))) (node (node (lf 2885984291) (lf 900825483422728203) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 7379562415175108132908) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 7969687071156861091852) (lf 15101321375) (lf 15101321375)) (lf 3195163))) (node (node (node (lf 109960827576452) (lf 3490133) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119232770189) (lf 105565330604086) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270217) (lf 9150485882748046737466) (lf 14564270217) (lf 14564270217)) (node (lf 16577781959) (lf 8781415875692177211418) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 100064618266635) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 6862963500321660567580) (lf 12416606373) (lf 12416606373)) (node (lf 14430134467) (lf 9150593983432754987092) (lf 14430134467) (lf 14430134467)) (node (lf 1958097) (lf 7674701309857208188966) (lf 1958097) (lf 1958097))) (node (node (lf 14832345229) (lf 819749693805658123) (lf 14832345229) (lf 14832345229)) (node (lf 4362592311) (lf 900819985864507432) (lf 4362592311) (lf 4362592311)) (node (lf 136903762043093) (lf 828759097586614280) (lf 136903762043093) (lf 136903762043093)) (node (lf 1941725) (lf 7969885257028256448574) (lf 1941725) (lf 1941725))) (node (node (lf 24741763391493) (lf 1026930675263766600) (lf 24741763391493) (lf 24741763391493)) (node (lf 6778691653) (lf 8486457131592242069548) (lf 6778691653) (lf 6778691653)) (node (lf 123710025212121) (lf 7305676342096147333132) (lf 123710025212121) (lf 123710025212121)) (lf 3162407))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 963886877550231636) (lf 15369281699) (lf 15369281699)) (node (lf 125908377215173) (lf 9150548925446248644652) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025179297) (lf 7305703363693911605260) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 614411) (lf 3162463) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 125356540198966) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 8634031091878768312378) (lf 15772278987) (lf 15772278987)) (node (lf 135805726941383) (lf 7674728324857902694426) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1237139) (lf 1105960) (lf 1237139) (lf 1237139)) (node (lf 1499191) (lf 8412490002516081475612) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 9150621005030519259220) (lf 51132995625029) (lf 51132995625029)) (node (lf 15906513073) (lf 7674737338654227218470) (lf 15906513073) (lf 15906513073))) (node (node (lf 4228128799) (lf 954857688062918700) (lf 4228128799) (lf 4228128799)) (node (lf 4228309039) (lf 1116992771199516712) (lf 4228309039) (lf 4228309039)) (node (lf 136904298930389) (lf 8781442887394336833544) (lf 136904298930389) (lf 136904298930389)) (node (lf 210014640521278) (lf 7453376426261984362564) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 1053965465221333003) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 8486340043499488362550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 7969876222341210996748) (lf 1859683) (lf 1859683))) (node (node (lf 253963) (lf 3408231) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 123158187999296) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 7896161332227578953792) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535475754) (lf 7674728328156437577760) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1237015) (lf 13422911560) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 8633913981795782049820) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775721031) (lf 101165808132128) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 8781623050071129653290) (lf 2023635) (lf 2023635))) (node (node (lf 14966579351) (lf 837769595577647158) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1053958868151468072) (lf 1581121) (lf 1581121)) (node (lf 14161633435) (lf 8191237149027105013768) (lf 14161633435) (lf 14161633435)) (node (lf 3514795) (lf 8191327255104513048646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 125354795368476) (lf 102816082665643) (lf 102816082665643)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382426180) (lf 6494019608349008805910) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1695879) (lf 3391859) (lf 1695879) (lf 1695879)) (node (lf 35737416572945) (lf 128657088397396) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714443) (lf 9150611986836148224064) (lf 16040714443) (lf 16040714443)) (node (lf 7315742821) (lf 7305703376888051138596) (lf 7315742821) (lf 7315742821))) (node (node (lf 10404224882845061103626) (lf 16643981323) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 8412670146501176623132) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 828744803935240200) (lf 122609976631495) (lf 122609976631495)) (node (lf 974903) (lf 8191327243009885143088) (lf 974903) (lf 974903))) (node (node (lf 123705863938193) (lf 1008908580172857402) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194036617376) (lf 8486322023603420708908) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305045) (lf 8781325796003048243212) (lf 15101305045) (lf 15101305045)) (lf 3244303))) (node (node (node (lf 1630343) (lf 3391821) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 7896071256936496496698) (lf 14564270279) (lf 14564270279)) (node (lf 65427854647335) (lf 8191246163922941165590) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (node (lf 3959840803) (lf 774704900767809564) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 9150593976835685220424) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13503516619794991923246) (lf 7305703377987562766374) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85837127663781805736280076) (lf 1116978477548142603) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 864785690750451752) (lf 4362575931) (lf 4362575931)) (node (lf 53332287348809) (lf 7674584199774221926408) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130777) (lf 936859785516154954) (lf 16712130777) (lf 16712130777))) (node (node (lf 11476967587) (lf 1008911878707740736) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 8486367059599694495788) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926440472734) (lf 7969714092754625363980) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375389)))) (node (node (node (node (lf 548875) (lf 3195179) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 1026937269984591883) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276696404162) (lf 8486529189186280128556) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123709890961569) (lf 855785093665898508) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1663115) (lf 3342687) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 105565599039546) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436432397) (lf 8486511182484352008250) (lf 5436432397) (lf 5436432397)) (node (lf 15504023753) (lf 828759099197227040) (lf 15504023753) (lf 15504023753))) (node (node (lf 10403111059) (lf 11543085067) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 6863008536317934354460) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12544308436063486623812) (lf 9150611998930776129622) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248690353) (lf 8191291208715307974694) (lf 17248690353) (lf 17248690353))) (node (node (lf 6375596059) (lf 1008900880973791243) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405487) (lf 1008908577555300392) (lf 106115691405487) (lf 106115691405487)) (node (lf 1117015867454570708) (lf 909828288926007304) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249018049) (lf 8781541999571487998020) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 1117018059967332363) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023060679) (lf 7822284278442500816950) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181492323) (lf 8781541968785162420236) (lf 7181492323) (lf 7181492323))) (node (node (lf 647199) (lf 3359083) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 8634031095177303195712) (lf 7449747535) (lf 7449747535)) (node (lf 131407546245323) (lf 7674737335355692335136) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 7896071240443822080028) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 936856482484977732) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 972878686393663536) (lf 1728691) (lf 1728691))) (node (node (lf 53330676293663) (lf 954863182198259723) (lf 53330676293663) (lf 53330676293663)) (node (lf 1441187619047702560) (lf 1026943867054456872) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 120960373571738) (lf 8191246156226359771144) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211529) (lf 8781623070961850581072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 11543085096) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852101) (lf 9150539923744552026166) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382180388) (lf 7969786155846221561878) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7600842271574581133446) (lf 3408249) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125297862) (lf 8412670170690432434248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 7969849213937586257956) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537361555) (lf 819740903416971292) (lf 10537361555) (lf 10537361555)) (node (lf 11584834534455803985946) (lf 8412679153700431380508) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122609976533143) (lf 7969669054559328321544) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 936853188446388286) (lf 16712130791) (lf 16712130791))) (node (node (lf 1008894837821505680) (lf 1026922978950807610) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1153027619828400288) (lf 7822257251347178405932) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510338135) (lf 6493947545257412608012) (lf 6510338135) (lf 6510338135)) (lf 3162391))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90671650296583557193433100) (lf 117659287601196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399365) (lf 8633941019886220738618) (lf 14027399365) (lf 14027399365)) (node (lf 13208400242012120989734) (lf 6272613645666841002010) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (node (lf 1466531) (lf 900805692213231644) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 8634112164368642523208) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 891813892429758502) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506840682651) (lf 116553870016523) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362575901) (lf 1008900880973791272) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769429) (lf 7231871349203642138632) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315055288) (lf 999917876880851032) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013854883) (lf 1116998268757737483) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 7896107278036934131756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 6272640659568023879692) (lf 53332689952801) (lf 53332689952801)) (lf 3522845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1026938369496236043) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276495052932) (lf 9150620983040286703660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141302345441441) (lf 936849886958714892) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (node (lf 5436383245) (lf 8634112156672061128762) (lf 5436383245) (lf 5436383245)) (node (lf 2040037) (lf 891813892027105312) (lf 2040037) (lf 2040037))) (node (node (lf 1286291) (lf 12483354682) (lf 1286291) (lf 1286291)) (node (lf 11437512784544503480342) (lf 8264961085922410414108) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368595) (lf 8486529217773582450784) (lf 14564368595) (lf 14564368595)) (node (lf 974947) (lf 7969786166841337839658) (lf 974947) (lf 974947))) (node (node (lf 10805829787) (lf 1026915282369413164) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 1026926274868150312) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967087307) (lf 7231979435594699227144) (lf 14967087307) (lf 14967087307)) (node (lf 3187075) (lf 8781587035567761784900) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732508196) (lf 94568469331996) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7896134315035445444742) (lf 8486367065097252634678) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789603) (lf 6272586621870053474326) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 3506539) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 8486466149786613104704) (lf 6375989319) (lf 6375989319)) (node (lf 131407411765419) (lf 8781623044573571514400) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 963857191810515078) (lf 15301640203) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 8633941003393546321948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 6493884492663606050824) (lf 119311441748167) (lf 119311441748167)) (node (lf 958549) (lf 7969849220534656024624) (lf 958549) (lf 958549))) (node (node (lf 10625612834976808796176) (lf 1116992772206690358) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 1035953265466703912) (lf 106115691389105) (lf 106115691389105)) (node (lf 794717) (lf 8191291192222633558024) (lf 794717) (lf 794717)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 14227767336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039095364) (lf 8412724203990356328502) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 125909316706469) (lf 972878684648833046) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288473613) (lf 3506553) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 126458870415456) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502259728) (lf 8265105225299742343240) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906726061) (lf 7674737337554715590692) (lf 15906726061) (lf 15906726061))) (node (node (lf 6862900449933387776138) (lf 900805692213133323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 8486511165991677591580) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571222) (lf 7231844327605877866504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 936856486981271620) (lf 16577781943) (lf 16577781943))) (node (node (lf 1008911880453062800) (lf 1053944576715079738) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033746499) (lf 8486340038001930223660) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393488019486) (lf 7305604284502109274124) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3293463))) (node (node (node (lf 900799099506311300) (lf 3391829) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 128654404042796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490495625) (lf 8265042167208377647162) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 7010528444612839030810) (lf 16577847527) (lf 16577847527))) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 1035913683047612444) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 8412724220483030745172) (lf 14295916739) (lf 14295916739)) (node (lf 1958125) (lf 999900283486847014) (lf 1958125) (lf 1958125))) (node (node (lf 10805813389) (lf 136348502523944) (lf 10805813389) (lf 10805813389)) (node (lf 35738356244527) (lf 1116987273641295912) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691900407449987498056) (lf 7231889363602151653384) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1711431637323710524) (lf 7969876249829001691198) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8338730055520019054755) (lf 963880280480464968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704851525) (lf 9150485875051465343020) (lf 5704851525) (lf 5704851525)) (node (lf 12986944728738600517664) (lf 6494019602851450667020) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1026943867054456843) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834058006599) (lf 7822257256844736544822) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445746397716005191840) (lf 7969849200743446724620) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 774698310208405636) (lf 3424613) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (node (lf 12249124504285802479684) (lf 8412616123096857378880) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1925227) (lf 7674701306558673305632) (lf 1925227) (lf 1925227))) (node (node (lf 14295474309) (lf 12885426187) (lf 14295474309) (lf 14295474309)) (node (lf 105015777091735) (lf 7822257242551085383708) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368581) (lf 9150639028225121796196) (lf 14564368581) (lf 14564368581)) (node (lf 811059) (lf 7305793452179133595690) (lf 811059) (lf 811059))) (node (node (lf 10671579287) (lf 1053936880133685292) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 1026930672914726952) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832722075) (lf 7305793433487435923464) (lf 14832722075) (lf 14832722075)) (node (lf 3260675) (lf 7674755370644922777670) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 109961632350236) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489704943750) (lf 7896107283534492270646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442819) (lf 828753600967917590) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433739) (lf 3309935) (lf 1433739) (lf 1433739)) (node (lf 26941189365801) (lf 117661971955796) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448519) (lf 8634085138372831739968) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458493610) (lf 7010528450110397169700) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269787) (lf 15704342535) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8486403079600620503068) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881943) (lf 7453115184498247565320) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 7674737344151785357360) (lf 8121147479) (lf 8121147479))) (node (node (lf 106113677910173) (lf 954865381221548043) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 7379517379178834346028) (lf 141300197744801) (lf 141300197744801)) (node (lf 761885) (lf 5682272791614206427148) (lf 761885) (lf 761885)) (lf 3260685))) (node (node (node (lf 581639) (lf 3457353) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 8634112154473037873206) (lf 110514274869385) (lf 110514274869385)) (node (lf 1062975421309026468) (lf 7674728322658879438870) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5435957257) (lf 3375485) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 9150548940839411433544) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 8191291207615796346916) (lf 1957999) (lf 1957999))) (node (node (lf 33537051025421) (lf 1008892087498440732) (lf 33537051025421) (lf 33537051025421)) (node (lf 104466155454618) (lf 8634103132980131954716) (lf 104466155454618) (lf 104466155454618)) (node (lf 1777753) (lf 6125057697579801018376) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 936857586492899398) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2886000675) (lf 954868679756480519) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 7822284272944942678060) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 8191048000041778364428) (lf 123710025162959) (lf 123710025162959)) (lf 3244315))) (node (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 109963377180726) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 7896161328929044070458) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 909828290133966874) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812127763) (lf 117656804573195) (lf 1812127763) (lf 1812127763)) (node (lf 1515699) (lf 7084324429206577840156) (lf 1515699) (lf 1515699)) (node (lf 14430134419) (lf 8486529211176512684116) (lf 14430134419) (lf 14430134419)) (node (lf 1958065) (lf 7969849215037097885734) (lf 1958065) (lf 1958065))) (node (node (lf 990879889489084556) (lf 837764092583575563) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592303) (lf 954863182198259752) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509769) (lf 7231916385199915925512) (lf 123709622509769) (lf 123709622509769)) (node (lf 17181802716) (lf 7969903271426765963326) (lf 17181802716) (lf 17181802716))) (node (node (lf 55528357437477) (lf 1035937874518523976) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778560517) (lf 8634031084182186917932) (lf 6778560517) (lf 6778560517)) (node (lf 123710025212113) (lf 7969759128750899150860) (lf 123710025212113) (lf 123710025212113)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p35817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2615a86f481631f240585101808601840394fe3808e3f8a805c047201543fe07c84bf019d43f607c90fb8982033a87ccb0f06fa2c6a03ec04900f943de5b3837916c943d63038558a1e719ec11350f190a61eb2877c1590399439602c90e4a1db1ccc1cf47fd8ffa02c2833c29d20cd218e42a88dd10c5424e04682a9019d215e16c80ce8f8f02c4849812a8f8702c43e187c711b6232c3d6885700de002421250eba15206f2874c18d010643a2008c30b002143a607f830b214d439611990e4a1cf01642258426a1cb401483347a18f4202523e6c7cd0161438e28f8594a1c3016409550df8f8602c2834d0690439401680282cc918f238c4638722a1bb0de45bc50db86fa308283ac059046200ec03648058f62209a3ebc0db04660a5c00841298bde135a008c05902522234402821b0022001c83a412980b21ed43eb81288ffb1ff410f507b816241ec0de50d9870626e283fc017016241fc3cc50d7911a20527ecc5ef1fb1435643684d6a1a7041c835485d908621723d0c7a101611f163e280b09fb312b405884d71fb21f0a868d0bd0769433e07582dca19b42a40db50cb80b2034c04a806f0f621ef282dc06520b5432615683a0a08b1ccc82250c786da0b0c1da50c586ce0de41d650c391e220de4718836a183068415b83a09f7f01840228fbea17f03ac14082dca17b234442450bb8556089285cc761216f1ddc46788e311c1202e461880a8f4f1e9c43e505b8556416a85ad0190bed411639d876091a3234c46847cb8f9602c243bc8e310ed20d61d69045106942ce0e483cca1631d142e78786a15f06841d250ad85c20e0c1a6508b81d2422a04dc0b7017a026a835c063034a41aa401c05d0f92200c05886e30441203646d880ca013011c80450ab91962002854c7f50f63232c3d8407381ce01ca853c05b0162424c09750a591de20d2851c0cb074901d602280748f7723743dd482390460b2a848c8ed0f0d3f36399904f11db1ddc7e688eca11b3eec44d50718e4641c444d485b91ba203a3fed09110011ee60e483ce8f431f0c46d87b88f2f1ff440287970f421eb442d908ca1431f1c058508da11a01c284fc8cb10ad04a60368005025142760238fdca137025416487bb11ba209284cc04500e5425e04784bd019d425684980b0a11f423c05847d391961f4a849c7d32123232c3e3508f8f923ff409448298f4220a2846c009084d422e044817701351f3e46d87ce8f37016c3cd508980b600ec06d906380da02c483187ac8fc322f43f0508788b2104a839d0730ff942160c58128a1070adc19b508191b61ff23eec8dd0fb9214e46d8852a0ff23743e2507d8fe206e283dd0630fe141e605b82dc8f3703fc05887c50f361f740a15077820e04d23eac7d5117a200a83ac12900da1f3c839c8db0f5941c647788c4a0df1e84402506d91e222c647188b0a0d70c7c09a5069900a02c43d087ca88eb11d403c506783be086a832c2c9104702c4411906391b61f0a04dc04b0135418605b905f81720e9282ec065056e416e0f2822480f3018403c505980ca0adc0f28226a0af1cec3c28fbd0ebd11c602484709f7f03bc039439f8e763efa1cec39f01920e72419c0cb07411ea63d48832a0ab15f43b7505383de07c439847a78f4e235a828c8cd0f571eac476904f8e761e1a818d03110691e9646887a510920eb281bc1a9206e0e82825c753209541363a9878b20970cfc3b743418ea61e3c1a0876ea0931dd41d750479fda00da822c7ab1089410e2fb873709d6225443c850ca08321143d588ed207940fe0f3804d042140f63a38786a0770ebc1899039908a20ae477882aa06f03342f3503590ee238c449487991a621e2819c051042140c647788cca05f03d416e502d8392189243fc8ef10fd40ae1af836105f2095a814c2db05a6033a813c6f70efd409601880330c85408e0fa82b504ad40861598254a03f0ac412b501d8ebe406e2fa901991a2234c44a50178e8e0df418850158e6e158c275850aa02700740198410a023389c1358f3ca01f07a40f38362a01b0d7c1b1808d03ce0acc12b500b80c203c4039500980c211f403c50078ce61cc2802c7fd11b6208a801c0bb0196073a800c06708721d5421b407580c203bc03a40018012001400084ab089214ac212812b1fff21647fec8bd0fa93fee03384c31ff310e47fbc6730cfa1cc27fac2ed06093fce06080c7006d3fc639a864f1fdf1ddc44f88d311c93fb60f481eb0e6115563aa855500ce130c21c4feb80ce130c21b4fe98eda16527f3c4cd019d3f96392872b0aad3f8e0778fe180c201ca443c8db110d3f7e083812483af02d406181d283a3075c05b81d09fbb018423d80769fb7018423b80769fb3236c436455b8ab61c9c2aa46198c3218443bf46098c1217fc3bf4fd78aae15543aa8fd5897e019c22c83dd087111c603080f308e201d27e9c4fd09fe1cbc7e783049fa31ddc1d688e111c6211a7e7c20f040e00da7e6c8ef11bd3f2e15a82589f9307b412a4fc78e661d843248fc5919e2276471889c9f871ddc40f88c311cd136626c84e1019d3f06399873b0d121b7c7dfc7610f0a3ef64668fbb91de23b27dcc7330ae61d923b1c7330e821d8a27cc4f709f200da7dbc2e106ea3ed61b3834a845b07b4158822c9f63159c2698fb09f67086411b475f8e661d7a7d8c42308ad) (ReplayFast.packedGroup 6 0x17148e7486589421aac4218864a3a321dc2e788930be9473e0a885aaa347468c44a51cd90f214328e5c2b307414726467875ea38f1e4c3bf51c591a2143438c875ea38718dc31a8036a35716e48d551c189ea16a242bc2d110ad46fe85e83aea37b071c0e080cea377093c35e51b9a16e1d7a8dbc24f06b946d612791b385da0d728d8c1e704ad46be0438085234146b646888b2a357020c04091a986de469e0d98166a34b06ac1e551a391a21d7a8d0c62b0d55467e3ca877ea33b0b841c18352a15f0acc1ac90aea337021c25a8898a333022407480ce88b70f7422d8436a32f013c04e48558f762152705c0df01a603747055195884e43c403850fb833a03dc87d51938c721aea8c8d0f100dd463e8c78f4108a63ce28c7c447089a3cf28c6c0430139462e2f184fb0b5146260cf810f02ad188e311877b0c39451604a91450371461e08a82ed02ad3f6e0248fdaa30b067c09a518389f617042ec85a8a30304240cb816d02ad45fe1ee854f22691be637c877ea22b06a42f346878c824452341c0330216043421f86830d0e1cc28bec6430e6145ee2e5877e878b0fa41f38730850b422c0bb804b050a448c30c81d1078a1dfa8bcc4bf087145de2798522a2eb0a1404f517387861dfa8b8c2eb060911a62348076a2df1e4c1e5516d899210fa8b5c45d087145a62568898a2cf115403791658f6e21cc26b5163834e04d28b0c70b0efd457e81c83aca27b1b4c89e481390261f848aec0ff0285441e031910688cb119403b470f8e1e1c1c3bf515b819a139a8acc3a10746455e1798362a2ab1b6c14751538722033a87ec2ad035243f27f3c1a91fcd4546092810b0609453e31c86c0a29b0f4c212514b8dd6033a8a4c6e7117a201a8a3c137006610da8a2c7bb0fe5450e84c8414a28316ec3bb513f865a0ca43984fe785763f9a89ec6330d8144ee36986c0a273448c8955137a15206e289ac4c9086d3f760798fdca26712fc21b51318be606e2897c45d086d1e7e0958ffd0f3d44b625f84e6a2571c24894c7030efd449e05c80b707414496143877ea24703b40be809ca2430f74208511f806a104a88ec6550421446e7f68210a0fb226483e507385da0d8a3e0c0dd052a021413180390f81419e8399066a233132c1ee8438a22f011c7f050ff8dae0a2a874c3dd08ba1052873cfef0c99439632e8414a1c303b404f50df81ee073a865c7772137213c1d7509987c60f843985089809a0a1c04f5069831e22627fdc2bb07453fe60228fe091cf0a5c11780d7007e09ac47348ef81ee139a475c8e9026d2056025881491d31d64199481582ee2052198c3310e520ce23cdc18f0f35239e040909a91cb017483447fd80ba1ff2401c2a51005238e0338ff891bf0a5c872479780be1e5a46ec185211115562aa855691b70f947fd4129895a04a2469c2a321d1232e04090ca9187019c87f48c1830a43823ebc1850fad22fe25590e680e30164038406d80b201b2037c05900dd192e39a864a8c9b1cd432641418106050210dc05d0435090e04282428287020c0a141478106051a213c05f084d02560408094884b017c212442980be10a20a2c0830289088602e8220843b017410e421f80ba087a097c05b025d04ae02d812a825b016c096450f8e6e143a289c7370a25144639b85108a1b1cdc2864483810e120a3b0c7330ec11d9639987648a171cdc2854245810a0912327c7350c9d191e39a86468c931cd432448bb80c64262454c8d3115120be469882e9013234c404489f91a6227a45ac8e311bd219e47188669037238c40d47e991c61fa23cec8cb0f39226646d90de90a3236c45d484f90a2213a41fc851107d208642888208fdf21443f748979132225a43ec89910f921ae44c886a90c3226443047ed91321fb2457c8c3116922ae46188aa90d3230c434485f9186217a450c8c311411e8e47787a2908723bc45744f1908613c245ec8431181223e421888e910b210c4424873908621ca446c88d117d222e45e888a910722f444147f7917a1fda3ccc8dd0f311fee46e87fa8eef23ac3bb48e191d21dda46fc8e10eed232646f8776918b239c3bb487591ca1dda391c8c90e451e8e462872289e321d427840178f46005a3cfc79f002d1e763ce80168f331e6400b50cd81b60164866506780ba419a842c0ff00b6421285dc065217541563a89054a0470234811501f811a407a810c08d2041028e04480a2813f022404f422580ca0892245c08f091508a60328228844f0194113422b80ca08aa12ec08d04b90956046825484af023412b4259811a09627e4c08d1f91096e046825a8873019c21c413580c604d209dc063027504f6031813c80f7018403d40a18112028209cc063027104de031813680ef018403b41578116055a21dc067087510f6033843c886f019c21b4feb87ca3faa84ec0f3213908b6032822ca19b433403651158c7e00da40fc8c3103d444e025809ca1df066483bc06320ed209637d877e902b03a404ec0890139203e031819902691f06121880f102a237444688250f820b2404a83a721dd01ce021806300e5444630b877ea21f067430381ce887f019c21f510d8bce442e27d85ae90831b5c14648019002232c42047db91b61f6a884c08101ae09ac01f8094a1e7079415c806521e5441e0cc80cea20b07941085103885e15627e5c08d1f95)) (q (ReplayFast.packedGroup 6 0x4cb43b3876d0abe0194031802900323db42be892f124624a43a185b50bea22447dd878706e60ce44898697120e24d420a821907f63bb27b6c76d018e030c03285e71dee4cb406180c70bce1db40338f6d0dfa3d8c3328f70a65b1a4449c532b86fa40f4994c3ad264f213c47c5325843224e2991c27905b94c862e2877e9d8708cc1188ec2a63f1b7410591ffa3fe0c1298ec06500c60bac19b4d879b0e19946c0531b8f6621642258425001201ba472c29711c91e5e3cb821ca077062c0c6903aa6331cac39781f6a62f0bcc1af531587a6111421252ff83b60a9410e404380864bfa23ac04908e94c4e2658438a6231a04431530f819602ec0ea479d817602e437a41dd807e0a840ee82670f3a2044121530d8536035c850530ba0a60892984c05b03261f2a983c3b906b94c1627e930387da1cc2980c17124214bfe0738076a293017c33282c5810e1a8c0ef82c522920872162c2c5102f090c40b88bd0dcd0b1616292bfa57e1b9a97ed1bf0ec94bee39892f9898e1acc1f6848aa5ef04dc19d52f5827e0d32979c065044e00b406752f194ca024c51c52ef919e227432352ed89e64bae3ac8730a5c71b3497152e9808a01e2973c62b0c8d4b962e48620a5c70fe432352e18336492a90dc5b524354b7e3be92dd82fe012c04f52db8c521b34323849f25b321ac451440b8eb2154a201c403081600da96bc6cf06da07fc1618276a5ab0df492f514f809e028a7b2c08f011a453a7adcf5b1b2a111c7b252d39ad63bb42238eeea5a31b843354e499c923b941858f28a58b16d439b92c4a59f07fc32752cd8b064a52965c1cf0795493692685f6a593160494a52c1a55a4b0495752c585c24b12963c6d3011e023404586c10e5616ba962c38325094b062e292c08e471c8c961c87d0a154b0685b92b8a56b17342d652a98dbe1e12950c7a70ebd24ae43b850c922324ac4d38910933f023c046899ea37317144e7c08f011616b24cfc6cd0d92265c89e899e9393022404686dd254127162c28522934f022404682d7255124ae1a189491256269c4e790b71392440c09088cf138a270285bc08901164ad24e2c8770b6a171494b921f1389273e4e7873312a60dc48dc89c90b7242dc881c7410ec1275e3aa9102939f023c04686cb0d9e275c89e89cea373254c1b887410e66023c3ca92ad138216f42e091830efe2714362856523714afe44687ca873f1ccc1c1839ea57b17040e74e0384ce0984701492b868625244958ec4a5771e4c90552b9818202f4047808b252e179c2d64ec5a55a4aba6f5cdeb04c63b1295bc62b0c9124ae044808b12564ad62e481c902fd47162da91c4a56721d4505c8d10ec924ae50586d106d204844958933238b1ccc2b788e110ea21f48e24a0b8b7616dc0908a0aa56308fc35452ad811e022c2e192aca55f00ac00d8124a55b13d42d752ab8ce21cc2954c6db05194a9e457883aa54b23144508646a54722bc35352a184160a3a94fc31325321d8294ec8ed0f094a161b49284a5371d04189875f25331ea446c5297811e022c88547a78f4e143294ac7510edd47368e68874a3fb47f428552938e6646e2948c2b103da089a947c2ab10c54a36027809ea5172e941fc8b98a5131c5c38e8532a50f132447152858d9608fc46490a506954a0e0f981f50e614a0639881f506c5218e0f28226890712c41eb842910c6120a93fc6070bcd45ae1ee916aa4fb03fc3e34d3381ae0384699527b8bda17cc6db52798462076c1005277865204d293ac1a106b2055a939c7430f0949c60cd80cea4df03d40ce80cea4db3d642288f6aa4d7132c21e5269855209e4933c1e704a94996019923f09f20492931c62b1f8d49867e28760a4bf0db41d7525d89fa15341f48730862f018c18b525b89f6473a92cc62b0c99495e02a9142a4ab492c067808b06c527f61fe83f713f921e643c88b2a4a705441b15191a3221092442c577110a1eda38dc5c922550c5e033855a861f0c3c38d8316a4a311542288e608283062c07f8140a49f0ab416e524d912e2382925c08d0566033a924c2b70449491e1ab839ca48b1b6c04f52438f321eba3e3c05b0f8d490602a8036a47f18ec91ec7570e6148ee14a81dd04c2090a91cc543246f067c087813ca46b132421e52098986482284ac185212a04b2919c6a724630dcc917c23d06b948b62bc857f082148ae1c682f306b93ef61c187631f7a1e1a914c2ad0749489e91383cea34b3eec3c150438eea173c90d904306e64692913d0fd0c49489610c8eeaa4472c7c1b78c64a0871dd42b09042a44318a4324521f89d61584286521b89d6486a90ec5f711ef225c47b521b8ac242c4286887911e548663c7877ea42f171c3bf52158b8e148a909c4fb0b5548460848156a41f0b5c1e7520d85660e8a8f6c36723d9482e369877ea4130f9421c52078db61dfa902c4f50a4510668fe8512881f103c0108418a4071e2c3bf5201809e0f7c20851ff8e5a197a8fec87d11c147ee3c6877ea3f3233c82251af8d8e46ba8fbc15120e547d643b889d0c8e1c7428551f38b760ff425151f18b8247be36c877ea3db0de41a751eb8eb215728f4c7590669479e3ca861aa3cb1e4426f8624a3c7231445786aa9033210c40c51e1919e1d928efc24f06c547762e685aaa3b717048ecc7910efd475e31986baa3ab1e540e483caa3a7) (q (ReplayFast.packedGroup 6 0x36440f0851f1b460f4c0318d4d018e02d402b802900320484181809d1ace350404084931b6216942458d530d3e1abc35880ff1b7207746bc41e382a24c5a0f0c0610eda18142fe84410b221dfc17f853d0a6a4cc43988da30ca227f41fc8a0c8203004403380611b56157c030801100ce018c6a580651ae236341ed8daf0c0e35640c280e30eda176402b88fb128a24b439f9045119a3eec43f87870f0614cc151830b095e13bc84740118abe0f6c080806700ca018c0f083f108a2111c0f185790b0e171c297934d1f463c1c73186071d5e036c0c28945125a1cfc3af88cd1f761e1c15180110462239e1818ed68a5f184c89441e3888e11441f88a1300ce0194031802500324d347d18f071cc6181c0928eaf0606056406d818511ce3b5a0f0c3db020225dc301844100ce00a400c81e114324cd47ab41e187b604044bb86030c0e181469185fd0abe35442bc85870a3e24b43bf89450e661cfc47d80db00ce019403180571ca23e2472f8f030846107c297875f119a07840f182a50dee3e5a728c6c50e7e112c3af88cf119a227443f92890c8e1b6449a4d5181b61104033806500c6009400c8125060605643bf93311ca2112c72e8f011aa23b42728c0db00ca018c72f8f031da635460c288e69a471104033802900322864518cea508963a9a4bbc441005200644bb8a31089628647ca86151d5528c6033802900323e3450cc51f082125de033806500c6009400c80db12ee3e347b18f0b1cce147c0c28125060605644738eda92ef1104225897714271834895497781b60194031802500323e547358f0f0a3e061474281251dbe0564473d13720e923963af91a511991f2e06180b500ce073c0ea815902ee0e9c4738e2a84430c0c11086668f33019c0328f091f5e3c1a333ced908aa3b5a1edc101125d0c362ff912a844308c44b941e3830a02c43e587f720de06141108307068a0e9c0de41e183c607843d143098cca0a94850909f0852004c1ed83d9214e0c34184875f0f462332331c859213e3ff4850800b0255040633185e906723544269844100ce01840808dab26a636b2331c5e906723544033806500c2157c2b9856d0ace4d5c5098a19146239443ac89b7020235c410c897682030ce49a1866309a63544080844100c222441818d668cc70ce42698d51088201846c893531b2517e631586c70c910406269833902024d0c2fc889511a23ee44a244218e561c942ac41019aa2040422088908203134c19c806500c235cc0808db50ae615b49ab8445142628c46d185210cca36e437d9026820301842698db708820ce42af90e31b4616541e980410a3a23ec0808d8302071c148b0410180c601846a6818500ca35cc0ed8d23045e0384210829700ae1f1447287990cce198c08081030f4623343af8944884301940308d73052e018c6a6805701561084258821d1b621ffc3cc80ff0b4a354a6a8c4d308820ce40328d5121c6165428e90cd268a111c89593471e054d3e06180b500ca3a9c781934f039e0f040bb83a702b23cec4738e24a68b0ce42ca851d26894d4e2ca851d22554d16895806700ca4d1c78350cd9aa211049a284d3219a111c18183390b2a1474033912b1dad43366a884410672165428e90e309a643341819344a19b44ac7694d51a68a134c9a9844d26b61d9446b88d9112e213c2fc85f50eea16cc2dc830300ca4d648958d50a10318a43234d5181b601940318e691e1a3b740c2803b03b601b486687ad074e42046a883ad054600426a8c0651e1a018c73482970fae08741838d50a6b74d4c226934509a60ce4032830312ee4d669ac8231046a3c343868ee8a6b33af476e82330e1a3b229a9c3392686134c19c806700ca3e84784870d1e8208cc4bb806726a63e829abc5730ada159c50c8a1326ab1d5472853538eca235c44b85f526a316cc895534f818602d40ea534589a6110419c80c7016a4d144a2857309ce3daa9a2c4d308820ce42af8595128a1d9446b88970bea16e49a2534d9ebe4d2e2238f569d0b00a400c90e491a73dcc4698e84a6931cec3c153478462241a9a2c12112054d0e2b98944a6830ee40ea533f86f2413a93ec08324f94cf60638029266d49f60c5927ca12b170c3bf48fd80ae0c2c15188fd2129196601480190cb2104a99bc6d309150ce619c933726714cee99a8d8ca6731a6c4915243a48601ba81ad0350a25465600a800723294b3e36792cea66f134c4975335889611447a953338f5a214c21253318052006432c8414a65f1d4c19f931c9dcf019c03280611ae23aee75d82351dcd3ebe033806500c2112422a8d709f5b3eb42b0856d13ed3eb64fd85631429391611782311b090b2e40282ca9aa3030c03380631cd23e8418586651f023fec7d743399aa2391419c8f6c9e8724bc7a189231ca215b44944f6d818e030c03380630faa179a7a1c92f1246159c4964e5180ce018c27985589c8b031c06187510bcd354619c8e451f5a3db46a880651e22241c119870d1e8d391619c8f6d00c63d0c7358d5100c60194722890704661c34728532d9366288c10c8972a64b241c99289129e87019c7b6852b1f460ce46a8890700ca019c78582330e1a3d0a6a8c06700c601846dd8d510a5636ba7b6c06306723db27b8c0631edb019c2ad892c8fab13ec2ac412f84421f540974891816a031c27343398d36) (ReplayFast.packedGroup 6 0x185e30281df02061db422086170022173403380630612164c2ca85170aba1d543e584ed0a66019403088e7088617bc6b78da90cca288a473c06500c235cc6dc866512711f2e06380c50dea1b4c412453380ce0184277cd571ab6110c6ac44ed8206030c18480b5039e11040908fe88613077c30281030022019c030830911ce13b46cf8d590c2a36ac40a84971a7913b6277806300c213b46a48d570326185488885331b4513b63e586150c2613bc3bf85cd09d91f2e1e98443096e13bc03080570f96356c0c98531222220546a087051b0623f442e84290cca1bdc6dc48fd81020a5c06b87cc91cf00442e681ab09de13b48ec487f8b9204923e5c06300c23524297c4431a9913b63bc877d0e061882184c1df0c0a040c033806500c235c46b78443142635ca0efc1030882019c032830903be11442768eef1e0e1db43d086170a5d13b608184ed0f9621fc448c6130c1a1dfa43fc0c70f9602d422084e68f97077c228830900ce21fa3e0c30b0fad185e01280190a3a04942e4859489db077c228830900ce185c27681db0e06239a30bc1df08a218140338703269913b608181df08a20c24008844100ce1db438287031e7e185c11984ec8c2f1df43bc85cd00ce018c02b8e631e7e18840c9859311f624bc29285d10ca113b606280c3016a019c00c80270e061b4c36d86f7267a095c04f8f9f1f4a3c8c3e08e2883bf0c243028103002211040338f530f9622442768ea50c1e185c3bf806700ca3c043828f390466019c0328f01018a030c05a8019004e1c1436986db0dee4cf479c8257013e3e3c7c38f1f1c46077c3e0c6a30f8113b60338f530eda3e2425680631cba17340d584ed0a4a164428e88dd8f221882448c0671f121db425680df0882164c29288911462234e2f7892e9123019c0328f0100c6397406180b503aa073c1dc816d11a51f2e302830900ce040c2688f530abe115c3b6885f128a23543b247a18eda4d4a276c92d0326157c2f485810af225144948765119e21dc28784ed0256175c44787d88613112c223860502060044220806306121e843b685910a3a24b4298912b1cbd1e86184844b088e1814008806700ca018c9a68e551dda25dc3868f2a861300442e685250896111c25b86050206157c220806700ca018c3d08f571cbe34bc781876d03261f2c2ca85170aba1d64184934f06063b4a184c05701b623ec4a288fd06111f2e008844b088e18140318e5f032601947818f57096e040c2e68057004a00642bc812506063b4c11885c90f2218843bf816d02ee1c147438e251c163cec041826b052e208a3d0c0c7016a284c2734799910e175a333c23f1f6d187603380630e561c942ae46058206147c220860487b70f6c3bf46058052006420843db8ed6165210dc72f0e5215720eec1dd1b1a114c7a941dd889a11146c541038206009400c821b03b9088639f875e83c3009400c812483bb110444881030022173418b806707b613bc30281e103ba1e6430e8fa11d6217bc110461d8882019c0318fad08a611547c48e630a4214a450341e18b9a13bc3028317088201840f08fad089a11242938445140e14846d141e18b9a0c5c032806303c2112c7868e69060614c476e823112e1181606180b502f2073a277c0250032086e2e485c70249040e00885cd062e01940318061020644ac1ed860509de12dc30e8d851b6a353c6ba80e5052e14c447f8303261235a483781db045e086c183830b1b3a199c4fe861a8ccf030c05a934103c1187627785cd0a4e3dc2277c06700c2173418b80631b5a13bc6a5460587b6173418b806700c628343cc861d08aa398c79f85290c09187603387990b9a018c7d08f411cca037c2568233052e064c1818667007618743e58eb10bde240446e461d818602d403380570c3618743ca81cd02b205dc715808104d61e82506c5cd062e0194031844d08963c3473489771e8927f606280c30f2a0e8a4bbc4b700ae064c29888ff0ca30374119829711321f1c3d6800500d91816119897086130c2482b44ef8a5224b21edc06709de0f6c22685ff88963daa1edcf61061b11547af41e18b9a0c5c03180611aba36d46a785ef0a6228520eec5cd062e019c03180611ab236b493d8d4b0a522852008c44107b600440ee830d0896111c226860503c23e642ff8f928c0b077418683db00221e44895844d088e112c22086051f250c361ed801103ba1e44033830d0f32194422a887f9ebe0c0c9a38ed68ca3019c2208fa108a219447c5430d83ba0f6c008830d0882019c7d3845308aa3e347d181e12255077600883db0882019c03081dd12ee36b46d5844f10fe367a4bbc061088225dc6da844310fe36924bbc061088211242228da310ff1e443284659a0a24112328c1e10c0b19643bf44ef80ce01846c68d93089236420eec3db00220c34220806700c236ec6d784451b4e07740f0c0290032148420841dd80c2019c6d78dbb089244ac6db401187b6284c00841018e0a1dfa008c011088201840148019020207746db84431432369a0eec3db0022040422086070bfa18140ee844303c201940308029003228646b741e18efe12ac031806103c235246ab818509dd14ce255806109df13bc6bb829d0dee4cf43828da91b4245246bf44ef818a009c36d86d304ad078628f933083bb0f6c30285fd0efe0404008806107b6)))) (q (q (ReplayFast.packedGroup 6 0xbe417d8036a7f71d7c9fcc7410e7e30c29fbc1d502fd4fd615482569f930d747e48730a7e70f7c24553f185f218dc39852338c5e1b849199272a7df1b649015329a6521e1297bc38d05e64bda815c0c9035240aa9f6c5cf0ad223929f5c03705f2354a9ccd22b071a4e629f4c1350ab947662dc91d8a7cf0df485853e58eae18f439853dd8e561c9c9ee53e386c60d7c1598256a7c3134c2fa53df9de608cc6c853dd84461a229edc52307e24ef29eccfc50ebd4f5e2e184f50a464f561ef93d380a6104a9e8cf3927194f3e2db8b56a79b1ccc95953cb8eaa1cc29e4c2f3072e0d725adc5bf0b6e2d6a820d041075d4f0e2db93c2a78f16dc2df8b30a78b16fc57953c38b7e2d529e0c7571aa522ce45988a90cd54efe1618fd0a4ff49fc12b42658d8e099495952238db6488a80dd01b0ec90d961798364a77b1b1c93092e6a7774e348368782a7731b3c45a53b7a5ce4b0e96188a2a4ff18dc93f53b58d9a47f61fe91fca767015420a47838dc21d0c3c153b187fa47d2132c62b0eca233c44e88b10c9209948d053af83fe3f1a9d6c75926094eae11e91a0a6e74dcc45153a98b9e1e0a9d3c5bb118919a64558668a74b18a439e8fc6a5df0d7c3af837325de23329d1c5cf21214e86179939f8eae0cda9ced2090aa54e6e27d840aa3fb1cdc8fe4ebb9d7646829ccca151e3d4e5e048816aa72b0dcc1ae53938eaa10bc2a9539189464b64326538f8e7a1d827cfc5c51f3d4c0e1f5930299d31a4434d8ce89a1715942b78d0aa71b18bc37086a4a717024c251538985e60e341af53878d9a1b44608538589d214329c1c65f0d3210424d5c01113552d162dd85bf0b6e2d129c0c04d01392d362df8b4ca6ff16fc596537d8366432a9bdc37d075d4de615e828aa34f12f430d43b18fde213c0d9836f06c60d7409f8373234e0ec404882bd05194dde076809ca6eb3f143b2537390fa144a8f0d1f523c14dc609f9212a6df12f42638710a6db12f4245536b8d9a239a98bc6c9262d4da61fb8512a6cf0f94261848aa137426c47c53659fde19229b1c56b156d3c3e787855aa6c306cc56a535f811e13e429183df023200da47bc8f70be94d762b98ab6a6b706cc52551a3a34617da502c0111409276e00889daa6af06cc9a9c37d24b128060088a00a69f0acc9a6c1a107414d1e09f817ea68b13f401b50d1a1a21d7a8d0c6c723414d0e3a3837d0f094d0638b875ea67b21f44515339a48a23ca998c72b0e4a154a98dc1f907e2197a79cc73b1e7222ca43cc8790a194c5e31791e2999715a42b98ccaa61b13fc39852ef9f7642c2972c84f07594b6e1968730a4db49b46c952c98ade144a95ed0190ec94146828875e8d5b18bc37086aca513173c2fb527f83ce197a93dc3fb202949e645788f50f09496e0d99259a37e1d8a922c8d12089488e16b8d2ea43f22d48fc520f8ada15bc67651858e6a46128ecc1b302c9475e0f682b104b9337e2b6856f0ac2337a8e7c56d0ac22aca8d2c4231d6146562b48abe83a7065c0e94c8f8dc2323a8c6d0c30f094616363862b23c53ef63a38fbca28b03548a24e2381be388a701c0df263537ae7018deaa2eb0204986514987f24b6a89cc0e5059944de06d81b88d07132c34148df81ba237a742c6c71d0905be0cb816e925f1b5c4974f438abe3d0a894c0ed2489448e01d92789f47067493f412981c604a2465c039119527162e389c4863317147d141ef83de0c62888c793241d43360cc8136a14f1b1c92c4d3381ba34ca847c37d207941d62da921ea0df171492d506b821e4612813c0ed22e9408e36a91d6a03f1e34964499f8da2267a7f4c04b22453f2635a90229f5f0ac47e4427f8d6209fc7d3cf8f1f4e027a7d6c48b006a0fac8e7825a9f4f007c0108257019a122a3cbc6650f2d3e8e0a885ac9f3f05447cac5ab0e5e0d8a7c7c0b90176095c7c6c03509153e1e15a80ce9ee3132429d845a9e83161430d4f3991a21d82791c1c925c93c7e17983329e1f102c8774f0b8af6148a76fc58509ea485276dc81b04e53b4e0ff86cf24413b46155822a8f871f0c001800f23210c6618c82289d8f07941144ebba35a1d7a755c72f066d3a96176835e8f2f46543cb4e87a4460d9c1b58b2c9d0b0ff492c4e6b948228fc2b88a4c9ccf1d643ab843a9ca30d8c13c900c9c571d642a783369c4b0ff46834e2388aa17cc26b4db981ce46326dbc0451fbd36c658383fd160536be32e8da183ce08426bcc4f50b5535de0d192109aa71cc484c8d518c7a00da472c73b11c935361ee91329a5f1e4c3884d2386c60e9250cc679262528560f6901e82073aec1198102941b043c835416f82de4af2503c5c913fb1e449034971820e0c6c09a492f849e0a2a47fc07b00f202ec010843691fb1b3432348e78e7a18a4977876091a7234c5048569140d234e2b7856514291f2e3668fc68f4b24bc2b7933912891e8634584148c2f1e943b24605830a03843e345338e4e1cbc19d44ed86e619621dfc3bf0efd0c260c985310255077e2e58410820708c4763401182060c24276801108821e82008c4ed03be1814008806700ca018c0308057003236346b58d471b1612dc0c9853107a61bf43868f5b1afa1994214885d11fa44e469c44ed83be1814033806109da36346c584431b2113b630281df06120044033806109da14cc30b88d31b55) (ReplayFast.packedGroup 6 0x29b42b28a6e9cbf2b442b18aba9cbb2af42b18ad29a93397c6a4844b1cb940462ac91630aa53f1631592e2930700444c14fa782a216ba770cfbf08fd32e605c80b707452e9e1ee843a89bb1374272925490f3048443c8ba70e760eec0e482ed0b9205441af836302fe0dcc7d383190b9a41425d3c2ed10f23b845d385bb19712e9e0a88caf17fe0db439d835f06e61d7c5d388d905864b927d6c5cd211d3b867e288789c6707e4a23487985da0eec68488789a1b07242e4857f23c934262ec906e9a0f176430d4cc7a0223b525d4cf491c6609ac7704879998e0eec9c3906d1752072468685c902a20d7c9f1836302fe0e3c00f80271f4e16bc27485bb10f22b92663d06d15912ea65d48151201a0d7c1b18d07241a0c14190928109d234246638c189a1305441b18d07241a2ea40a8835f06c60acc9f18027003e4034686830506424a0427485bb10f30eec2e481510f2208f4286887910f61b8445791a109020c642ed90fb237a18942c886931c4a4eda663c5bb198d341e1dd85c9019617747d683189753342467a874502a20d7c1b18373047a49e43708d0707761e442e4900d196230043bf8ba90e0a1a4c16181ff0b223b22836d06d02a20eec2e491fb201a506c1af545787764e8e3c893a2a88f0d14182540b8e8a1d1c62a53a38b921dfa977c343079547f69938784a38b173446e4d0b87f24b3a663cd0919920db48fe4bb98d263faa1ddcbb928162b545dc940b07762b7a5dac56915990eee1dd82ed176a054427d9446976b2ed48e28cc70b6a2ee4a058d0b19e6054439d92eea38b331ca058bb9176a342c8e286cb2745342e685856919e547165da8bb9281605441af8373238a515ca2c8569274732e45fd51c58e6647149d154599772502ca2b836d0ad232e46555457996a0db46014bb985da2ee2a2ac79320520f3aa29c7550e62354631d8d50a8a34f9401b4cc789ea0544a238cc6a89707e47e34bb99772512c56c544f86e651360a8835ea8972ed439d8bb914e24dd452d4fc58e7605442e2835f06c60dcc11e8fc4a8931d049ba5447a01a0d7c9408cd706420c12a1bc0550826506601a8210976b04845da53758c561b1c9d752b58e764142931d3750c91282e8588a0b11e53f163af88cf119a22c47dd91a1209e120495a4cd782a241bc2f2920c998f13d466b4bb982422ed46638bb89f1f05448064ebb8e7607e49314d1f86da506268cc6c71f89331e2da856f19731cec0a8835f06e61d7c46788cd10ee3eec2869447209d2ee65da8ac702a20d8c11e835f06e61ceca1885c502a241bc2d6919509023aea5dac2ed176a3e3ca058d1917720eec6634bb99a061cdc68f8c130d9616d41b688b5119223c442192331a3a05441af83732162343c27d875525012ed61dd8f8f17723034660836d05da32e40a88ea506c60dcc11e8bb503fe0b0ca1b83aca057206c4234bb997720eee17683ba977351247c78cb920562ee2a16c4fd247d40ae1768f8f02a23a9480683731fea0c84940921b09f62b4a65cc6cf0d8e30625dcd4491f1e16d41768d0d02a217147528363241a0dcc11e902b20de16b42408cb9285a1cd45dc836d23090eee0a88ea506c640341dd8ff4a8933e3c56454478b9a13a48e9487985da0d8c11e88788f4f1e9c3b24bb999920db47e882c317714ade36786c717fd3f163af8fc5256d51162b28acaa8870d147fa544186fa0eb2a1fc0b11116175a430c8611145487690e8786a84b0bec9f14f8f9f1e41b63c78343284a05cc0b6877f0e0a0f3a3c4c6a720da1e22a1ec3fd287521e643c86a6a4f349e435353058dc22f9a353c62b0d4d4a0694093e29f1f17140a88f8f0ea241bc27d85e30b5e122c17693049f1f335c3978f8e99af17140a891d30b5e335c66a4f8f82a20d8c8068f8f1fea335c19f920ca74733cc3a293a2a8773fbc97348a584ea208445252a3918a18ac9515439843219aaa1bc847103609c299ec511267a4b9aa1ad09908254e1e3649386a8674cf4327542585da0d0ca124f9187ee3e4c7c8848f1c4d507ea0f8ab0a863173432c50fba1c243ec0bf5421a8422ad2a17c0bb0bcd3e3e2e285ad1f5a3e9c7c780cb27ed502e090815105da502aa16d21b180d32e690d8cb8877717140a8839107760ee43bf92df01763e3c8868318a857032c273540b8db21a64a05542989fa3f3aa13c4fd0e6150968068304a84722c47dd9232a8373fd419f941aa843158c565541f8ace2afa8e8c56d23a24052a0ec31d06b9506e90680b703364b7a906c363241a0d7aa0cc2c32655505e262848aa8170d8c1af82b3281550562e6906ea82723343b0541183ce4fd2a07c6df1a5d2f2636886c91791503636886c917fd502e93f8257003e00d420854098c6248f2a03c5b7199920062b7857115690e2e400838a98b7316c2b68c469faf43bc7eb52c9a59232a2a02c2c307594b262b98c98989331242b88c4099bf2b6c55e856d1591335e05e902a99ab13142f349238022248a665ccd719be332c66a4cfd8b6a4b22678d3fd06b9339e01381f704a2033a66bccf119ae339a678ccf119fa15ac6664cd78aca15c466b4d0d811600b49f14ce799ce158c6864cd599ea159c66a540386be0d8404693fca803022c0468360a7ff15a42b98ab29f072ad42b58aca9d4702d401b4e9f9d3e3e0c2f98ea29d3f17b42f58e9ea7fb)) (q (ReplayFast.packedGroup 6 0x1b648e340438242010a352c3370666069409b41df8e16507a021c6d92746077c08e808900861a94105865f0e4a18d431b81171e8600da352c6d903be1a949d183bb0c66197c0218ccb05da0474044809f016a02dc13d81712419276e6248573199109ee9a488de80871a94176811d0db24e8c0ef868b0112010c7ca820b0cbe4ac431a863704f6091c08b8177006e3fcc2ca8a01002228144ed89ff0dea1b84a4240438d4a05440bb86d903be1a949d183bb0c66197c17683631d4a0acc85f868b2522010c96d8a0521ba1bec9905349a96250a296dc6d903be1a949d183bb0c66197c17683631d4a0acc85f868b25220dcc021876511b2213c4c190dd0dbe43b286ec633023a1b649d180892046027c65c83070b2a045c1818fcf21ba0fac96d49839306528c4ed930586da5012958c28b06c61c2c0ba877e9e4f35845d04ea39b263cbc1198ef48d4b1b649d186a49cb70adc1134c9199aa16ba352c6a52692077c04486d91cb63244026820701125274751809e9dff4824a0b85529d430aec37a4e9f899210e272dd34903be1b64319865f009a027c05c86330b8a1b64103877f04aa1bec35e4c918cbe323e31b811d296930ee1b38379075d30a631986d920461b040f392008d4b4d240ef868b0db218d432f85c522561dfc37d870b1e4a008404f912701d214043528ccb2592237c66f85c5208a324446785cd106e51dc2d58481027e30a48768e9f1892323c61cc3672159237e17592ea8d4b00d4010809f0172089c89380e9017602dc280803300863a8446f8c3b0b8a411476188cf0b9a20dca3b85ab090204fc35293052922523c5e4c36921591a9682288cf11622f245e58c6d18de18bc36586a49793411446788b1073e2f2461c92b11779237e12d830705d6165439888eb0eb20c942f38e5b11be1e047938a8f155a08fc5344ea18042027c074949298530df41bc8bc918524f446134e5b9dfe3cdc6ce8ea10fae396a792c489204530ee61d8bea91bf36ec7928f4711be3c42475c8eb0661524e1818595283d3cfe6c18f3b088e3cfa9a4d493013202249a48637296b045c4918036a93b1714a4e53498db2077c9a4549d8a06053ca4e94a5a82e16baa4ec5c528ee16ac245814f1fe5524e0ef86d90c6a4d22a42ceb71e920eac87653ff829616aa0efc12103bd4b165cc921b1739437672b8d931e5e3bd43eb8e9c999330f4620856f188d077e027841103be19741768ff5213205c475283210689077e34581de9983045c7e74cb18eae52a43984c2b98565272638c379183930ee61d8cb096f7529486e8b7a987730ec6608c71258a3322761cc9129253586a428d611d863ae27c1d3ff1f0552ce2b98c729e3b3cdc76782611e394d7e19b811382261cc20efd35f009e077c075809ea9631d6498652018d821bb412a440b822e00da0efd20103be4d7c36c812108154a3617782f1006d102ea57804f251a02dc05d879d0e221dec3c8840aa9530bd4a54546b80ca0314a3554af809e4382a56c0cb087115162a285390e614c169828be8a95713eca3b41df8ca64d7c36c90230d821bec37681dea91b49e466f41df84aa00d402781dea90b5234a4254a985ee00daa53c4c109cd4d7e105935ea94b0df41c18b88a94700444b654a18572089aa4fcab10ade2ad2162c2a50589194602e8650a6bf4d7c900c1212401458636c9160a93716dca4d535f82424d7aa4ecc71070630eaa4dc4d30bf54d7e9af86d902fa45849d1817d009e104401a828b04ba0324066804f081710441f083dd2026102c2f39476881716540b8910d081604d42ad54998b9a51daa4bc14f0b5d32fe65f86e1197952561bc83670f0e430c1a7546fa08a239432c88d706f2225c64785b70bea51bc2fb549391ca1964a488383291d524661c86e1186d523e63786e118d932468228659119a0de41be8fbb18521e0c6134c8f991e3242a37c73b0cb20de41d4929309a61b2463d535f809e51bc36c863320461af4126935ea91b08d41178d6aa9130dd41b39258a6bf480402789230b96147c9af546f8db25224a46946e83bf077c3bf548d8db20ad412e803508221bec8bd545da8ba2abaa45c75909fe0bdc39854898dae1bec37f877f02fa521e1058290a31b1cbc19950db86f20d9c8c6834e98b70de486d4c4f98b6313a964d2c9194a32c42b68cc0a5934b242b8856f1939507e7a88f2f07563a727dac3791f69473e8e7941ea90b3b947618d7c8f87017c3e1547f80a651fc208417b82f61dfaa41cc65070630ba615c37d06f230aaa40c5c5029616baa3fc2eb213151f641788f2a3f717248fd547b82160434398540b8e76502aa3cc19d0bcd51de2e285a8a8eb1714901547385c251c610c9016a8df1bfc145546d82221562a33c4d328cd51ae03180c307420cc2a34c09702fd517e28185aaa2b30de48764f958c661b5c12786bd28be05442e28f9506c20aec0d49158a8cf0fdc2b68f92a693082c32f5339a6724d22a32c37d20ad454e1c79152a8c717248cf5461812e0b54146545f849e082c17691b3060a0edc497456395462a842b18aa4a8bb2a8c2b28aa4a8b70064014806100ce105c23f54598e764ef2a0dc73b0e6a4ef4284921ea76f2b1c2b28ad09cbf397c5634e5d9cba2b22972c37d21d949e6536857114d549565638571157543ee2b88abea0db29bc2b58a6aa0a3) (q (ReplayFast.packedGroup 6 0x510c4e3466b8e7a1d8446c884f119e22c436d801113f61a6450e86290cd6240437083ad144a1dcc1b783671f8e257c4e382eb03f2093c958828e8cd743b41b98379138e0bcc1ae823d049e1a9c5124239802227ec34c8a1d290a288c39e8629275e08e43e5806700c208bc1188d86847300444fd8699143a2634a428a230e7a1d8446a88ab0c5219ac11c86e1144a24bc0fc87ca84735214511898d1412279c00889fb0d32287439e87610472235445586290cd6240433684b911b2213c4668fbb018a030c032806300c2271c1b383ad075e0b1c92183a10f0e35b47208efd0a624642921c01113f61a6450e948514461cf43b088d10e661b349a8887492030dcc4808379138d2406179835d0dc2093c51242399412279c4d9837d290a288c39e8a0913ce1d743b088cd105626cc99688d5115600444fd8699143a18a433688cf10162274480806500c2015c18882e505c608e40fc83451ac108e63258239046e0f4c01e82c72485523e170837506214ebe00889fb0d3228744c6948514461cf45048761119e235445589e70c521b7c9d7932d0cd54ebe36f86db275e2894876837306f2271c17991b6a75f1b1c44e88b124424ebc3534a09802227ec34c8a1d0d9a26343c986db290a288c314873d016a00644738fc707fa07e4504877f280a172c04e53af83f208f4145498da90a288c00889fb0d322874314873d131a1b3c9d7548d8a2e1cc2a42c0110d2627ea8ddc6d7237547661b791d89c0712ac7015139853644e2600c6d318013e9e2e28fa68d4f1b1c3534f238f2a3c8a973c6c725cd30a62e08c28a8ff1714a5f546f8b864812a14c1072199499601a9264a077060c81d479b81061e6a331c05b0cc5509e228803d00dd001e036800704394646701844b1ffa230400980052321507e0239046a7731cd49dc42d58e6a22d2167c2d5059e033aa03c053202604929fbc89d0c9d10460298410a70707e432751bfa37e1d82986c1b30b7217da972c6bd1f5e1a2265fc08b011232fa942c13123a3156474f8556a2c304c419b51278b6a474280ad4a929613dae19087309e2b171478a4ca199421b846514f698b9a187a797c37914f53c960d483a09e2b51dc2d7918b0346033a627c5bb280d276e25e84e6904b276c6274043904a010c36c820b05221c2c9904ecf9dd608c46c44deb8c6e37aa761c037029a500a6ffc4fd07dd34563ac942699fb0a3c14882d104b9332e9428d14940b05fc08b8a0493070bac91f48258242209436c89832746337a4c1c6d9274620942e292db00864b2482288cf11b220dc42789830776332c0d58c3b2921332e1dd817f027e52344009255291e08fc8f64983a08a236442788cd1f764b24665863309f64a5c46f89db25ca0df484786df1306173476791d319f90abe37682af0e21323e11f8270985317649094c19847a04fc1a74c178da216ec9df4825904a303636c93a2904b04844124c018dd21af2412c68b10492fae3aa930c940b022c01b482580864b6c4128a0517d6305c1dd85c50db23004a5185950efe1c2c1818c8e98030eec36c865f0c6e30325f5cc0117ee0fdc5f54c178db2010c96d85c5104a28141f88beb077619743298deb181b096c3bf870b0b2a37b25f5c3bb17b630046068beb1832305c1bc85b50e861b843c288f110ee144a502c825140a171436c86330efe37fc761865f0df630a40478ece9d8737fc029841107be30a4a144ebf8336449c0ea4dff85da3b042e2811d0db21dfc3198ebf1bfd3b06045808d06c53afe20883df0df6408a6ffc65f0df63b3a6f5c6d9283d33f63198dff2851323e78d8f2f04c63862412c0431e4a209432e859506063da47ac84931c312096792868b1d820eec96d88250e5e0baca4c8ec2975337ac78a8dfb04d63afa412c6d925b61a2c2e28f25104a3b048b08043023a165418283451752197c31a8c8f011632fe05980bd27ed2ea63b288cf10ee0eec1f8947f0e4e1d64a3b85cd11ca51bc65f8cfd202a32bc65686e117513c9602185c51e4a44ac2ca865d06063daa792c08f1bfe18d408e8c8e9e2f023ca494ec18c661b642e2877f0df61af404690231d8237fc1038255018a3b3e08b8f251f9d37fe36c865f00a637fa70fcecf1e6e09ac70f4ec18c661b642e2877f0df61af404692db0eca236442782ed04a6047408b8f2502a200dc1af8373130538360d4835e9bff1b64a4293829bdb37b478b8e0d04ce3b226f6cded04c209ac6ff4ded9bda098c7604fa986fa0de45dd4f7f9efe3ea2a60c379069940565ef8bdd17c2530480a54c5a9524baaa61c5bb171953065ef85b517c53eae26085e69eff3eac3c08f7e8bf716d42fd42dd816602fc16e4f999f321e047cd54bf829e517a975c4fb25d552ce06694b2855f0aa415786bca2c317148b054bd85520952a5dc04900f150ae05b942aa973067c09b54b79e52383c1358ecaa96b0c841af52e5a5ca276a83cc0c920f1323e36c8c8f2705493e893924e9ed73d647b584971c3152ce05d82dca947079c12d548fa91e32027a3c6d90c661bfc35e4f119b763c441198f46a9270f7c01b5491a91e31dc2b88c80a91f15bca59548587be197aa14d0230db218cc900941f803e00d49c1540585ae0a429e8ca970ade2a4a021c04325b71b6486ec5c5238d42fe3ce8d2e9e871e4c16b828b079a3126159825c9403) (ReplayFast.packedGroup 6 0x56fe22481850a56198aadec6330cbd56761ee959cab771b5c14855b98d6e544a7ecc1891fb156de2319132ab6b036c03746638cc61092ad9c2ed074956c64398128ab5f110c8a6483586ce20d2ad6d28304b9353606e8d4cab571a041134d238b4a348a883c4cb087d12d60d2813c825f03d4883400d85762864265802f019d002e005800d025d0b1625a82c4ab53044408955a7874e32e2ab2c1a90d6e5592ad2c18705322262920d0992481568e0d3813680e3037c038481781ca135a150c2a1102d01f622f807cab430394152823308961e5aacfc45f00ed0a0614094aea1eb43d42ae52ab8cee4aaaacec45d1431527ea4f8da508963e4aa4fc443088e36d266fccdf1003527c400959b8ae62b02accca41148a15bc5265597860a56560288124ab271b44539559199560de46414c37986e30d41c18c6a986f0df41bc8c24984f30dc1be8379184d3ea62a085370e6138f67d48bbd07062f2a619cc33070631a26e2c6290cd937066e0826704c237126e0cdc104c638f2a6cd4d914f1563ea5491e8a7ff17149ff4e258d121a7268ece251a39563625585f30892135aac5c0210871459e06f91668f8f1f1c331958980261092ac3c36303420d72797cf2f14f9561636888b48d6b1cb435a8d22ab070de41be8c22ab03296c52981b3146955fe95c80ceaafb04540ab557b844e0ceaabcc0f300f531c61be8c70aaef1b4413a52d786de0d9c58e416382c64b5aabac36d06de2c02ab9c5c1240555c627d855caadf13cc9e5556d903e09caab5c4eb0aca1432818c76320623eda90bc791242d55a62c291e4a2ab101c7854a05811202348aa4023a55a008c044802f0056006c01681250b8a2812ab3c5c10efd558e05f80bd2ac5455e046808b22ad2ea6044808d175155962f385c10b5d558e83983a0aac3023c046913aaabf056c0dc555d8a3e1052839c08d011641caaadc4fb0b61556636d9202aaaf1b242df88b4aaab1cfc9ec5553a9ee16a29ecd3d925cd500ea01824b19e1500e01b8155280555462db85bf16410bee12782fb02aa0d8a89ec08d011e44f2497c24f125e553e14780eb013947f61bc91fd187554ee7fa80512a7555361b885b91169552e80583ce9a0f15fc68352d98d9a129496c864eaa931ea4456554790a62202aa2c151271143c68789484aa87072430f44f1849e48aa00bc4f1002d509e06f9426a8771b1ca1d51bf8e8246fa907cce1241e333a1c5c56f15ad087e151830b0716087aaa0c757067554fe36b953d8c721af2a9dc24f04a60842a1cc74b28714de61b383751f6e0eb411e9378aa73025c148553786ce3f42a36d46d202154d60ff85f8a6170adc985553386660cdc0d2935f25da04da647c369191d47d68fa91c8864f1cc43449053064d54c61258362a23f007c88f4327856e0c9c112552f8096028aa96d0bb20b654ae1778304aa53114479e5015a02a00da94cc3830e82287494c9044aa4f0fdc2dd95258d9a4782706c1a31c19287610c8a1caa47037407080e51ab506ee2f781baaa43016406e8295016154066a682352a01547e02690e0aa3b171c2bc951b80a6148aa8cc38305c20d2a600c639180108063ff87fb0401517e084945e9e1713cc78551938dd2464a8c6c727231930de6368383186d1e5e25c8796aa2f034c0385515830e038c3e65513856a0972a88c4bf087920d67db83751069543e30d80f70c3d543639b85bd1169393e18183ce9a9b00ec6a64e4d807601ba6a2ce4f1a8a1134726550b80720252a84c0ff0255541e9418254aa0b061c95a550387c6104a810d2832041540640282c89a9b08d403644b18a5615d2213c4591a990f5e1eb84b1084d53fe01c806ea9fb1d0439f8c3ea7e712f49f954fb812629e2a7cc033003a1b54209434d85c20d32a7bc1a302ad53d604280831b9953ce777830b1e9944c63c686248563038c89841ed83da0ac411254b9821e52e2a78cd1719fe15bc68e54ef89860f9421f54ed80a24412a75c3df282d17d625d84af0be94cb636a932c862b016c02e8314a9d31de414554e78db60a2aa72c10702710ae615c822a8277069409d51a78bb6469c2d442cb81ba0b2c03854e38b724932505c569141553861768730a9bf3eec9f347a789d615943d354dd8e5616ac2d783ed282d4dee1b7937aa9b71cbc3948556a9b329c42b78a6ca9af414453c54d586e6084c19954d3891216a2a68c6df2445533e27f8558a99b0dac45a54cb8e660dac2df921ea9930cf48b8506581ca12b483254c785ae1e4c1e652b38e6616fc1b792b2a97f015478b52a38e6a4a8aa58c6db238d528e0fc8290a933018ca01810f006d25a60468089051225a2a49c4b72629521625883d708494ebe12c825503ea1aea9a8c5ed031244da996c6330d7935e62e18d78a5eb3bd41858f50a56318e48dd52a193f60ce2921d3271875390617092f49b0f16dc45a4d6d802227da514c6b70915289690383ba94474dac49a4a1d85c20c42504c0db036e42a403749fb8b9e24b24f3c5cf13ed26c62e789b0938f20dc1a549b38b6a15bc8d1498d80ce019477785311ded25ce03280630e5a1c9419b495f8b7a4a4a480cd6b0cca3632405c0dd01b60eca11cc973047228a4008869b13f519ae27592a084735214511873d0eba263450489e70ec22354466880b105608e415e866b13664cb47d9948f03f2))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec1fe93732bd1304e36686d118254b8e31492e2acb358143445473849a19040fb5039a0720eba8afc37522be51caa1dc7352875595e3668c34912b1b3444a565586f242f61d790bd2089594e74f8420a6fb187c0cc937caca359443fa5083817e52a484150e980aa1974874504186fa410287cd58f21f159463e98f8aab1f0de4b2850838eb2420cac7565187062c42a87c4f324294df6a8781cd0c3d3e76339916a9ed306ac7b44f978b724df2756cf9d1d5a17bc7cb564f83664deab26c1b31875592e7dd9272ac931cb4b10564389f6590aa71c1b329c50c6e18d8558ac8f2b543638ad8995f32b43708caeaa4f549c3b25643ac8616a2b22c5cd26e10a7e151829f1dc547d68fa8ad8ac8713ec90991890aa959061bc92b4ab5b1ca439795ac896b044425a5553aaa616bab1fc383216158f61c1903c87530ea48d1524b8306492a9d8c6cd27614b463a192d0ac0700f4b0155bf81c656faad7c18502595636071958ca7531d149d44c8f8d96323aa90c0852a41469e2e091a6a7cb00c49f248798c8a21e28d4c5b92351550e3ca9542aabf1e4cafd551d895656ba81fc27d207d545e06994fea9cf0b5ca73550b8072545aa49c5272925501636d9404a383170c8e051938da6464aa7ac08129e95426279951ca98303b48cb5265805e49929a4c2eb2691506e363941aa83f0184a0f4f438db63d0a673c2f919cd1c8e39b872284cb1ccc1324f1589f63c529afc2f726bd48063699200a93b1b6c67e47898d8e1e229c8c6cd27214f9600e949c858b017416250fb86ce5302157c6d3055d397687d8e5c9f0f0bd49f246c18d761b042658f86a93f03a48cb533b9fd614dc471504780a2411a925c0d52abd3e2e0c595089f13098ca854eab809e0f7c2094dad8342492a15ac2b50d6e46c26d5c7271d55368e6d5949f089a11242228da29b5736b47c48453089e36aa7c4cf8908aa367a6d6cdad1f153d7e99d8f5eac331c9439695f6a6b71e3cb0c5341856e08aa843c3dd210d47d69ad8aac9f6316dc1fe856f23e9225639988752526227c38b92e2912715cc9778893112a2274468934125c521864308fb092e315f44b89054944b1714512563b905e0c4250ec74b143942d685a82208b97172c785466b8e7e15bc2da866a812f025c07d56398f264252993c1b3264d58de11181f6ac6b1c7c18851cd8e6e4732b19c89d0c4e191a913c7950b92489c8ea502d8b9240b29d8c5bb2761487e399921eaa871724aa156318c5250e27ebcfd724293fbe39a86290d9a3fbc9715527a17a30ea993d08f264e4dea7d0c5712a4d36b66d68fa0ac5f13d4b16c051223557863c995e0840308bc0ed826b007e0802b15c8eb02694b4631792d0aa0b0624a8253ff8bca4ffa7e1c371012616fc7e18276ac531cd439b8cceac4f163c26f8590aabb1b44aa654218d32010a87dd4210ad643eaa10cab10aca2aca8e7d1cf28422b0271dc0532ab9370671d8dc11b854f0627a92ad0af2176461491832a3a042418b83df27e6155431190ef23123c3c17993c124113f5e30d8fd70c3d4f2e31893caac4b15640839010ac47094c0fb5621866a0cdc15b9052ac3f07b48d98363056e06841d1561d867e45c2b0dc4130ed24262b0cc3432c2f0c14394876e92e313cc2918053082600cc1f183dd0aa615640d3813512e24bb213dc2eb04f540e681c8310ab7b1b54ade561585c2231ab09c8a9287158463c783432599583e313871725521af2b06c56904414f861bc90b0a2771a1c89d52ef8b6e4f828c8c4ab23211c060c281b88df31c0437c467b8f1e4bba15cc67b0571582e7238aff06ce2bf2723c36d06d22c6a5edc37106d62f6a20cc7370831234e46989449c7702446e08e3b04d6391ab02c3c5086d4a2e00f803102492e7e945960507ee2e7ab04c11d022e3542b03c053228558161fe928a814303a40505547896e17b429384252a8e15d2b01c45326a242a4ada533380e212ac9995601809605faaffc05904660a5c831533d87fa4cf29a2c10d2689552650e954928711f263e48ea106b95146175898328a157f63c59054abf71b6c84a55f9a386082caec537780964ddaafbc3c5087557d63c8920a9863316c61855f38ade4a4a96fc6db25bd57c6018801d0421011e0238078abdf0dac94955ed8dae093c14752a38d8e4a8a8a5c6e925611bb6376914aabd71d342b2866aabd30ff447e55e780a25322af2c2eb060a47a41048131006d511617594c9067a0f24ae18332a32b0cf41e4438b87162b122b0d19515b62b242b08ad2a32b4654a228ac0a32b15bc8ca48b3a71a18bc45955e38192089aaf0c2d70791577e6dd8dbd0f0236726d6d49f08a236b2aeec197039d540e36990232a061aeaae5c0652b95576e1798cd4abb31b7432f51dd8dbe4cb21a5c23f05c20e0c1b4834a97932f241c1813f23ba4ad2aebc37d260957562b2850f89d60ff42874cd5a3a63e9c7068cd4aba70db49dc55d18dae093c360436586623c7c1b287592971573e2568195113149c615d9270ab830384ae04f2f9e5e0df41c18a8e88d3011423455cda1c200849b6516981c645a278bc04f1e2d44be1ee912eab97079492055c98ad215bc65355c787ba10daae2c67924d54c8e1549322ab874a3c34594ec80e3112c0385053a0a6089aae0c29b214156fe2558185089214acadf800f0f8d) (ReplayFast.packedGroup 6 0x9c032877e83c3015c06191711fea48a41e54065879e0a0c4b6406180ce018c10d400f83c20884007806100ca21fc02b81ab047241bc2e68151271226b41c389b690ff01940308057001e088411c80c70186234c2c785e710fe55144d8487f80ae3c441e08f6e80cb018400781ab0442019411c438986e6394a032c747128a24a44d985cd20de27ea030c00f0356088411c894512520e1c2e689fb00ca244c27d8060870f1cec4d940658b9a015c0328063067a36ac8c085aa818b4604909400f90fe088406280c3001e157c2c78387071226dc4728373074a505495a48e5a2de015a1c4c22110fe003c2c7855f047225143b188cf11aa20dc45583890b9a4ad47de83731ca6245a1c3c221047221fc007858f0abe0e1a3d2c78106210e2639d8057018a030c033806309f641bc2ae83a50eaa0e244de89d104324b444e983b313961b548e3438980ae4a645e494c71331085e170821707020c421c3c9451252244c2da8763119e21dc17f850d09d201842e68fbd256a513c48b406180ce018c2ae906f0eaa245c94c8938801f088411c893504420c5c7b687550e72173429282390882019c0328061128a24a44898939264a16d43d292b511ca0e1c371838911f63c246ba800f203924d64a289290cd624b243fc2210472015c0328063067a4c74198875906e624b490d89288443015c3ca8221240e1b6c90b8025003221fa110c5c109be015c3ca80c5016a019c031806100520064013877f241647bc04f825704221a4c38286432d1625cc49a945b08fe0fc417f851b0e621ce44a08dc11bda14ac4968221128925064d08993277a266a49ac0570f2a47bc90589ff0afe16144bd8945122624d4a24894092f726844bd898b130e16ecaf549ff80ae1e5400c802712da53224d5c6591289263639d89778b7e42e24b9c06700ca01840818ee71b0208bc6b2496da3de08424adc4471d5d24760bc9110921b1704afa49038f221704903461d8f2247ba02bc9230d36015c483891d128a0d141759045119a23647dd884f1206413c98285cd121a1b6c4ad892d0c3a4baa481c057128a240c49a8907208a23347dd88cf116222741a282eb123a0dcc1bc9689122e24e48d98ed3121a093c4a086c72465256e4a28a0b23b608e2481c699124523ee033806500c63994721480b845e35d2328c569216917561f8946e8ba70d9c90f43b38d9a3ec20ebc6cd0c524a9202bc92300ce015c49481d70b0a171c770896d128a248c02b892907e2101c49a936b1272248c4b6894500ae24a40eb8221125a1614032806313fe244c9d0946a8443171c2c2950f26aa45541f88a231271075e02b89291246247403380630472075c2bd84f3062e108446f81210b9a244c993890283af015c494812112da251411c892d2c1a235c44b85690e7e247448181b303ae4c3202bc96d128a248c48e806500c60ecc02b837306620df448940578a0a009400c81250472256c49685650442236442788cd1f76194447d806500c6015c0ac8973209e415c6a385d50ba6202c83e82a5131925ce2e692b492b715fc4d546518aca088446788d910ee213c824956a87670ecc031806506620dcc4b98dab11be282c49645d18b1e3a720ebc06703ae3a5c0318e390a622474033806500c601840eb895b1c723a5c7448d5506de25dc86843b38ba219ac2b785e9123a030c05a806700ca018c03088fb03aa244c71c8e971d1235543a08763061626cc46c84b70326213c32883b28ba319ac2b7891d036a06bc4898763119e233443b8fbb1056244c2da89230882247406280c300ce018428687210746423c9a185d106fa405c6c482a50f863d324c6c98d1c7d39660c481b89a8f019c03180611a8e14c46c649ff923a0314061830706fa0e8c4ff4e57a5ea395a729c2ed289927fe0318e591ca614ac7a849aba8620c5a4b6d32f123a0314061869b074626ac348837d002201944ff922512d93966033806500c639624d5c69b135553ce012801923f6049272cd4f31cb15a2e03280611ac13d062e38f40801f037c0074f1180ca01847884e658cca3992b44c06500c60d141759540ad0f08d46ba55698b8e55a297bc1c528d148de397850304a60d8a7fdc24f23be0d8439682f303523fec8dd419fa312043c91b819f25ed541e398835b2a0d5a162dc9292961b0da41b58b0cad07173c8d14b0186d20dac5805681856656b23e3cbbb06e22c3a331c4fb1fd5003e3e3800f0cc5376604080871bb159fe0458982acfb1d642ac84210e5e3452681c7350e6e340a799cf370a563cca80ac3672171345668a901493071cc4281c5030a0200da1f5c3eb1305432e1be836f219559ee25784d6a6fb17043c684fb0ea217649be8556acf318940ce861a9dc3479426f8ee0a78b16dc9e244e589ca1c42b3bc6d70c82093435e4841849e2102b3ac5c10c4142e639990b89453131c5145069810641a2b39c5291f1555f60d083572af959c60698796acd359a421c92090d7e1df48c55653aca63f92b37c5bf0b762ce2b36c5bf167959ae39387250b561df435e4b4d8b762d32b34c63f09121b0ab33c371179d2a0e5408a8d0aca2a0ab32c4f50a0604927b5d4a91ed5598e06084870b5a16bc7f3872b0d8559862e085db0b59597e0d2819922de41e27ffcfff1f15597604282952141596e7c18abc9bfb02140408dfca6e7)) (q (ReplayFast.packedGroup 6 0x50c430f482592521d94466834d1521057605a815d104a337c494890710721b34b37921e9073333c2b28cd918f642b49228838920f24a463c8c73163a16f43cd482582ba02d461e856510491e6e366921e853b24a46318b1d26ae31da0aec0b50f361d044948c2d0eca4ad482b88cf119a236425d883710ee20ac4278a9105c242b4a8c83130622020c07f829d15424d4c8628a3f156218140ae956a8f37310c60e8b13187a1cec2de86f38d9a57ba2aac5c90392031c8ea9111245206a40d08f2302fe580487040b5824202d466f879b016a1bcc4838ab70b8a3ef42e68765119e155443b8793240e313c4d9892317d9241e05a8c7918e61c6463b46f3816a1e6c6218c1d187a332462087650b6a233c483837313662efca6381ab0de526ce1b493b88de71cec6208c3d136617342e786f2920f332462092b514161734379d083187d02d6090879b0de61d0448383831716157c05a4b8b956e1d042e48793241623ec5cc8cd326ea281c5f64907839217243c98c7918e20dcca638bcd17164dd44834c7198e631c4622c7652762233a379c79b039217243c98c430e761bcc1b994c7177e2df49ba920b18891bce39d8c3d0de623ea63ac4890d7523961a688cc8f37048453f8741185a239463a90930f364b2464e8fbd0ebe282c2e688cf193620dc2e28e4124251e6e0ac8cdf0f35424e1b392c9193a3ef450585cd2106326a63ac8e514fe2adc63a90928f370b843b18fbd28ca549c94d88cf11b212ec41b884f2a3243ec86282950f35424e2e4879124162a84558909328364952849c79105c21d8c7de9527119e17340d5883711ba187c87d962718f704fc6144c758b921e44903838691cb30b453f8c7918f6239463b92b51416173463a90838b8a155627d921329561654835855b0aaa10cc9044c7b8b921e443a0920b18f6481c5e6937517150d361c18fbb214a40f42e6834d20e304fc6bc479b81c21e6a837c795216520962af8825187e170461485d92306590c8c483e50ab53b9e0e490b71dce550a638c55f016a5242379c55f104a02d605a86588de31bc437980ce985b31c46168c710706318a824d28304b5411e39a92a4a0530f14471501d8b66482a80bc4f31b8133b6676935d19c13d9e2df85b7167524a696b892918c53d5e05d80cb0399385e70b8f559eaa123c2468e109eab3d5424b8e149c2f385c7b384931ead3f9e87086249fa752b483b4387870e318c1b68bcc8023004419d4fcf8e561cbcb2c4fb183961892007c00f246d3dbe007967c9edb003cb3f4983801e260a281c00f0a0534560078d149ed7003c8234f17801e598a78ac00f1ed53c4600790828d83003c3604dad801e36b2773c00f244d3b0e007913a9ccb003cafc4e43801e579271cc00f268935460078d509b83003ca294dab801e58226cfc00f28a11bb600786ec801b003c0064d6d801e425a6a9c00f1e2d351e007924099e3003ca5f4cc1801e49c2658c00f280531f60078cb097ef003c8e14bef801e55fa5eec00f19e10b3e00782ce9793003c7614a23801e3c524ffc00f269127ee00794c493ef003c660427b801e09ea4f3c00f22a5274e007928c89bb003c26e49d1801e52a24e5c00f28a9271e00793fc937b003c9f549b7801e354a201c00f080526c600792e0935b003c84949ab801e49924d0c00f24dd215e00788569337003c8cc4999801e46f24c9c00f1fcd262e00790fc930f003c814497b801e3f3a4b9c00f1fa5033e00780ce89b3003c26c4037801e00da27cc00f09f125b62e48a072bea21e24a2d4b90669250603091ba927355d4595837117b924d61709070925b271c467492986ce0dac595492397ee57545f7491783f217e2489c5bd0b6a2cea09dc31f0275241e9058c7a8e3316ec1fe83b30e2e1c6496188fc91f74ec48e448e5a92231f2469c481232521fe31c92e48f731d0485c4687812605a2205c179079d0e1e1b4836717b90ce617c825306b908e6051914f009a56f210dc00f02a2474c08e923683c3003c28194d3006d030e030873080cf170c956806129b9018e0d98ab480c3003c3434027823a009a02bc3fd1931009e0078f9f23a6092c2814025801e04742054019820e04da008d5a9026d003e00c80c300ae003c012801106864cbc9ad8ff50b0e454410d922923a9004600783390b9a00441c3802500ae00649ad83051fea16243979151004e46040bc85aa804f003c0128057070e1e3c0f083ce8023004400780570686009418283390b9a01844f38238804b015c0078343001e00940138063203e35b2031c01100c501966b786651b3d018e00783390b9a009c012806700c627dc3a89570804f009402b800f0f1e4b344964025804a149400780270b0e0192013c525001e009c032d2a10471009e02b800f0f1e1dbc3938027004b009411c800f0b9e0ce2012c057004a006403281c9024913b62238f02870f003c1a18056804f171c90a865d004d019602b800f0f1e01943be85c729e50c5e1529670801f003c483428389d64732110c5cd09d9086e02b802500320494063c7950f71003e0078922816b1734aa1400f801e009400c85c30b8a0492014c4eb2c29003e02b800f0442031c06180b500521e4c8e38705266e086c2bd8317024217340e783cd06e626aa10dc0c70186179c8e0402780ae1e4c00c8027240e0842032c0570032) (q (ReplayFast.packedGroup 6 0x75401145078e6618ac9de85070f455a2683982ed0236405a219c4330d114a5e94b84fb1b8159fe83989bcacfb157c3128560a7ff16fc9ff56718802326ab35d54b0a45521e2178755290d552e27b8c9aa64b2bc41b88b6a96cb4c94575837116c93f8e7f1954aa8bb0db4a2e566996aa0dc46045663acc62c8c1b88bd4acc70da41b58b06acb32fec1b88b46ac1b5834591836f18d5590e539836915314e169c28730995732d4ab58caaac4f291c1b88a72ac1b0d9c1b58b32976b2ed456a560b8b7e2d3a0a5c0b7029558262dd85b7174552fe83594bea7d317649f456018b0a51bc27a91a721fa100424553978ebe434446782bd0fd24e5c148550f8b76543aafcc5bf0b762d2aaf2c5bf15e957562df8b18ab932d1cab58b4eab531cfc3a08c50ab2b16fc5235587950e0df4554557f852e0b2a1d1d1b32b0e0e8aabac837109e4de2ab8cf2f1ea14796706920c97af47941b6836717ad4c7657c809316e9320e2dd8c82a41f4c7490755438b76550aaa9cc4b1a022fec3338caaa37b16dc8de55438b7e2d1aa87c5bf16914cde913933716655436a868b0906d62f5aa86c37106d22c92a84d32715da0db457354f3a9e62c241b68b34a9e70dbc1b88be698b331642b78c4ca84b0554a1254e38d922be2a6ec03329a7008409254c589f6484c2d49189297f4d9c2ad54ad83424842a54c36918d152463aa842f0af6521e279962486970d2c53e53e9a37613eca3f93e8a8db597c1e581a90ab91c8e1fe8722a8d70da4534545b806613f480854558e5e51b2a29c305023a274aa28c1a9034a156aa27c66b18cd2eeea27836d06ce2eeaa27cc1b06d22ef258bc5bf162d4dfe2dd937ea86319ac597434b955a29a41a58a8ea85f0bb47fa91b106b9506ea0d8304a807032412b9402a83757c4aca5403872246ca58bc5b7162d4ffe2db8b58a56f4adc5fd86cb1a014ff62dd85bf16294b5e2dd92d6a7d716fc59953d791e2210c91953cf8b7e2bda9dcc5bf16b94e862df93cea7371b443648c14a72b1764379526fa4de0a2a9b8c0e905194d562068405006d4d4e36886c917e94d2620282ef193533b667684332c494d165f28cc5069631aa99bc37117c94cbe39d8784a64f0dc41b78b6696f72dec3c2532586d60da4573531d86ce0db45ea530d873a30dc7a852f58ae22b0a972c1072b454b86a3d8124a50b13fc94248ed8b6e23b49d44cc9a3064d9c6644cf98b6e16ec67c44e19f7e18942708ff8a5bb0f2c30f898b0c494b5e2df8af0a59b1b74a4352658c6a4992961c107067521ee647881f10f54a9643b88b50a265032640cc7f0ad23202950d5c91966159465452858eb24a1294dca4903662b5a946c1b3293549c63688b08a4df4e0414652658c6e326a922c5cf2619490631a9652a46f4094a3d4c7798ee2b32913c36d06de2c1a912ca47012629ca567cac50aca2b3a907cbe506d231aa8f2cbe706d231b20b2c37102c9475656a856f1585474e3668d86a39b093c9ca4e6bac1639ac1b583711795472601a80210421470e6bc84c521f946f62dd8cf6837f50a4198414b837e17140a592dca37713ec9ff5199837e0f2a8b7d3af0d7d454e175833d299253b4199513b867a578287ec4f50b8643eeaa981090b5d42d6a7690b380320cda84bc0b7285d424e27a873089c713e463e44db89b6138c0675083803e082482fc04b29393f5e1cb8fd682a70bcc0a9839906bd3f5e1cc80ce97a70db45e949ab804226aa7e1d4b91d493ef62b58a589937048c64d4fb18bce068e0d185ae99d71b243668cea928b0bcc4a2835e9cd70dbcb054e41a61e122a677c72b0d0a1572676d5090826543a670ca412aae2b1a66cc5c913324792667c36f29c5333626c8fb1019d33262ec939a993b1b447e14c9b823600da63dc2c3218931e62e086250c3e177426c4c778aca2b0a639c5031b3d31c6083833698c74d7c35246518366173c3284b2b8b7e2caa621c36f2a192f3627e8dc0977f04240924b8b86e6583a59dc4892ba12c762df8b409627279c5ee414d85da04748ef814d12812c060a882ed1ca6009c0d4920c91cb02d455e429d8336417c0e7415da6e242b205ac0b50e66057453f829d11ca2c045898a9106d633b41a686cd1ece2322589c0b502ba29fc14e88e50abe171c27a811b27ae554a580c0b5147d23963b288cd11ca2c041b5834c8de713cc2e386f29603239463c8765119e557c5e689238b7e2092489c3f1120f15e4a8748e58eca233458e955f16020d32379c5791fad0a760ae80b5053a39ac54886f3241e241c39988e48de739ac548966f0de523968fc86cd29991bce39991f9107253322d6c5c1233d0a7653f815d016a1d9446788cd1f760a74548838305c23ef482b929b0b9a049c2d688e50de6241e48985b919991bce3a086f291cb20dc1b59519047a42b409f86df199e3384a86963f0d42336467584fb180259acb34855c8b5b1d94467883706d6546411e90ad027e0b84466882b0e820e0c18882131f7a17347dd873311ca170490985ad0b563fac27487270e5658547e086290c5633bc369960e91cb0dac667950d10731704362919e904b0dc49dc429d8e822ce447d8b3c82bb02d4616892902ba29fc412829d154220e403190bc90732cec85e85ed0cb10a76494876511ca0a72412ca7f125230b44128aa10b8e1e442af90bd0356) (ReplayFast.packedGroup 6 0x1e4421587410ebe2364427895f15ce0db436587b90b6647ba343c5070d0e1d043af88cf0e66320e1b795568d0f00a4283875d068a005c21587410ebe2364427868712bf575c51b46878e821d7c46c884f2b024b5457345078eba0d1400b802908561d043af88d51156320c283868714d22a8c365895e8a0f1d741a28017005210ac2838cd78db2485a641caed0ec61a2c59a476384324b42343ce6b08fb4a2c1768ff508fa4f8a283c741147a2f8453486cb2d0911f61078bbe88572724105931f1fea0c149a4847c8053005c3ae80430d32005e3a0875d068a005c3af88cf106e00a421585072d5a4d12283d3370e821d7c46c884f119e1fa41768ff5201a0144364813f1b4246cc1b985070f7229cc98295e48a0f4cdc5998be527d61a1a215c903085511f6945905f22a110ae00b802915521d043ae875f11b2213c1a281d126c23a741ea960d186e0eba1eac6db04be0bb47fa8209201235540ef8e8907aa163c2ca81250a4a11cc233847902123a5474b8e9b1ca200f41e9933304663a3a1eac51d0a3e1dfc8958e950e163a6c01e8e8f08a208ccabf41dfa0ba07b48d940298e82005c3af88cf106e00a40ef812107aa10ac90793a30d8a1ee464185bb2aa510ae3ae804087ab1d043af88cf106e0eecb5641df940e005c3a0875f005204840ef88cf106e236442783d50eba077c21585c50602045c292820904061b6c1a28cbf261a0e7461b80250b2a0f445e6847308ce11f423c877f1d8e3d2c7a68d891e9e1c2c775803d266612161198f2888571d741a2858f26190f5636d93791531077e17687410ebe233c43b8cd715865a2cab58acc8083510c1768f8e80532aa400bc7410eba0d143638017005201049ec8d1903f23fd473587b903be4b5c0ff92b31b61077e363801700521d741a287411a3207e47fa8e6b0f7216cc9ec83f103be0f5448385852ad227147708f5709ee1a4c21f43d58eba0d143a08d1903f23fd43b188cf113a3f1405a41df8d8e010400b80290eba0d143a08d1903f23fd473587b92aa21d8c46c884f119a20ac3a083752912523c1d6822f2b01010601480170e821d7c467889d0bf21d741a281f91fea1d043af88cf113a17e473580410e66555a020caff03fe2bb2014c0170e821d741a2875f119e22742fc81f9060a3fd4177949d0096027436d80b905b256b414540178e821d7467d8d1903f20484a23944305be1ca40ef801727d200a200bc75d0e8233ec68c81f9288e510c0ef82df024200a4292874127b21d8c46787330c56231c1ea88fb0ec6233c45891af0e824f6468c80410c561b1c61087b9002e58240ff8bce80531d043b188cf119a20dc36380290f72141c53686671525077e3ae874119f634640fc944705de1cb4a21834527b20fc40908763119e22c436d8a05140e52741fc945302ee05f4472877f073a077c2c7842b1bfe120424291a1237608f442b828a99f71d043af9237119e22742fc812119f607fc47d8bdea46f1d0409086db27462a9c1d98aa29f5b16e49e64cfb91f62e4a18ac5b719f509063c88fad0de5041691b8124802f1d8c466882b119e20dc3a0873305c230e481882412c2a0c540828016ad0b5a1455354558e52515421589d2ad5b29cc3338a9899db1d54279857919d95a061b7836d16052c3e1b78367161d59ee1b7836d15f54df6365954c9963046c0918cb0a48310ec1f38522a37318c4920414da0e60532677c72519dd02d63ae80b4843746e410d4027a372009a38cc56f0e3113963c884e481cb0394b3d4f898b024df2054c0d31f11002e054800aab870b5cae141bb81c606ea8c8c0db232140b63ca902c9c8f0dc472353e580664f926ecc0831bb1340e3998d02abff0d54b4044b5865212d2af9c73510e955263a59548a0c7016483143b18b720ec24b8c75112e14cf6366933cab4b0374aff48b38dc222ca2dac5b52be51ad615d86b4ab2f0bacacb5565899a55924ffc72b13fd339e0168ce6a667112c999400b814e002aaaac0e12b4945a60c49168925f1b5c49755018ad65552a4ccacf15c5500606e95008f2f0a943cb41bb831206ea10fc191043d3996a009498996327247324bdda80232c24fbd40117b918b64fb945287e70fcc3168646a6c3291c9b08aa8ad530dc45ff566780a6454258fcb1f06d6599a58fcb1f06d22c0a593d6a906e20da459356ab86d62beab54cbd906d62c2ab53c36d06ce299a93cd27906da5a965518571154130866108bdf06d23192610c36d06ce2f3a495c92b06de0d9c51d4c1bad462f8651e837114d12f46588837117792cbe5f08371165d2f2e60d836b162124ae51e836b151d00a6610875f119e2eec73587750c5604845e8802906d231944958c6680531ccc5368be100522f2a5e8ce6b184204843af88cf0eea0db41b38a6d17a224ae275892aad470db41b78a3697d32f7c1b88b2c966f5a8c5f48371166d5a8e1b6836f16154fe654985651529308639f874127f20d9c6104c6fad4631bc1b58b369f9f1c9c7e756a386de0d9c59356a18ad62b42b4fc6db242d5a762df8a4a88671d54396843313a54fa68c1936727d1470e87e848b019648448e1569ba1325a660298416ad2f15ac56693bd15a15a560919434ad2743d49b39182ad231cc484c851b08215a3e61b86cf1c795a36b3889c4ad1716ec56147a38ad62a92011c0b3017a)))) (q (q (ReplayFast.packedGroup 6 0x358a6b8cd651ace110c6b14d3d9a7a35ca6a0d05d0cea51ecacb4d3d9ade110c6b844ed89da11442258f0089db13b47834d3b9a7635042218d3ca0774b145cd46a39af636f43518db2a03310f46d1500981b606f2731c451088e398a7dcc03d1c4d3eb614e83c89f1f36d46c291391b79244619e907312213d7e26491e69dc33d7c770934b1b21159e56d856715a50c361868d9108923632186c44d06193da6a6482eb072a42d27acc63b0c7a326a718ce311eb13b8699a84431b153a3e06690a29c93114474a4e33860a01447ef4cdd8d0a0cda669ccdd19a6486c6724e319b26111c7b04db187f650cc93d4cfba63e082cb334cf38c524dca670c57f199132a65fb89d125d9320e2df8b028ad715ac5664c398b7e2c8a611ccf30b7a2d3a606c4f500520f7c2d74be1a47e354463e4bd387fa32a25e8c48d092e38c25e5c573293640647dc4b118b7e2c42587c4eb26792b465878bca92ef59ec5e84943983e308c38c8c24862b16ec18a493f913a21dc323871d0a21244e2b288fa901f0234044828e8f731b2c9e646678b821764a6285c11852460c2ec815526ce187c407855a8a1330a48c185d9297d015e1fc8056848309041b38bd28857281442b9539019d0d2e06f806e85531c349bb8290848352a45f1402989ea52946bc401780522a2c01480170abe1d045568761119a23647dd884f04822b1c92a856f15b20aa4525937b211e06ac2e684df0c450aa6014801704822b1c2b78741155a1d8446c884f119a3eec49f894302b20df49a1908f09760aa4a2091bf01c20a6c0c4907c855300a400b8241158e15bc56c8aad06da281c53b424185521d040148aad0ec223347dd812104822ab452587410ec2236442791f526f50aa63a08029155a1d8446880172d422aec1548a4b06de0d2c34c8ade86971b34b4e95f2855300a400b8121276d09861b789128053005c01482a906962a1c540857104c10d2e01482a91502085e39d8216855300a453e86c9024228e41b7898c84c31a6453f40418e7636c2014c7330e8200a4154804106965a8c3b088cf04c21b2c85c85bb19c109863a08761119e5a8c2154041855200a400b834b0cce303400b802905520d2c33380410e821d844678837113a09844bb836d0d961ee428492e71a125ab24bbcc3914e5098601482a906961d043b088d9109e233c458889d14da2b0c1b695d3277a09842fc46678e821d8446788370eba53641dd866727a10106154801700520d2c3ae94d70e821d8446788370cce01049fc434b8552005cb52802914d21b2c82288cf119a20dc4588fbb06960bb49198aab14a61a3ca248aa884c312448d0826128810aa60148741002e157c3998ad1024225dcb518761119e0aa427986c90f7216cc8aa85232782555c74742a98e821d8446796a30e660aa4aab83748553157c1544977824200a43a08a69147a2f84365897695a3005c014812118361d042af8ad10d961ee46d8959495a31d043b088cf08571cccaab8a368553101ca3740298eba0aa40148345085500a601482a915a2320c364836f0e821d84467873318863382641c7410ec2233c44e8a47148230e631595e895a300a43a08aa3042e2aa20efcaa30ade2a9a014c75d187233ec2e382a90e82005c2af80290ec2233c46688d9113a3eec42781df120e0fc49738a47211e4dec3c88f6883bf1d0400b81df15a24d8c5664ad18abe36c20efc74100521d844678733190633ec15487410eba2b44523402999f61d0455481df002e1e8c550862b0d8e33ec3a0875d005133ee3ae8c3905521d0400b855f19f638cc2798e491d1e0dbc77087b90d8e4d74b234ee18b664f6c9e14e8f948a15cc51f4e498e821d84467873319061b243a08761119a3eec46788b1148a16dc3dc892b290e0bb49198a489c67157c5da8db18baa4ef2521ca450ad2290a67dc55f147a2a9c55485730ad216e45508aa50d8e1d043b090b9119e233449588b11f76521c1769233155530e610589c919624d24a234ad18d8e18ac014c0291f8e0b7c719491386fa46fa409c40719610dd6521856b147d0aa650382a90e821d7400b855f024220042b0837523aa1b1c31593bd1f8e07e41fe8ac10b6e1ee41b3944315250dd64e4820b06ea511a1eac75d28850aa6154801686eb0474a2a42a982425a945518741042e1a64554421787fa4ef20efc913277900a63b088cf0e6618ac9de88c707e200a200bc0171516005c3ae83450e821d7c46c884f155a298410b8a7705864c141b98375153a3fd40ef942f23663a94154906b1c91085e00b8aad14c21d741a2821707aa2a74a44890323e90f5600b875d068a2ab453082171496204c56385bd1fea0f5410481252bd604246148ad090275a7c1eac75d068a005c5568a6107aa085e12f87410ebe233441588cf106e056467d8a9d06ce0b841ba8c39291e40c410b831320760854409824299f71d043af88cf02422b1c7fa820b27622b7a1eac34523ea07441ea4b01a0e62c0200bc733002e29f43b288cf1b6229941b68cfb2aae28e26d8c01714fa1d741a28cfb14720dbc6d8842b150d36c651c86db0d8e4f347d693fd242e2a1267dc0170eba33eca108a8699f71d94467812127622a021eac3d51d39257e318956e8d0f4acc575450791f6295a014c4e91389005e3a0875f119e1d741a28733002e00a428386871906) (ReplayFast.packedGroup 6 0x1b4c88883cf060a3fd437f94bd17311a0e0368d410d060cf41a1891105fa0f0433b86e90d3a1d6c103820f0caa260a33bc6d31a5e03dc30c867713b6408c34e478f8336437c15783a48d0735043c9806d0da64a2c0288125005600cc3c783c906e6066c86f8d2f0dd2528434186ed0396163419390e51b451e3e16b878e9a8301b41818d409c8b1a742cf91929af73004996869c9a831e4c888878f079d2e6639686bc8f1f4a2c0288211024a1a5c34586551e8e0424a3d926927121d6a33bc6d30dd2464c4ed8d2e8bff3d842ff8d9286b33bbc2258ef2827704ec7e14327a39e3cb20b7c6bd0d7e023c03040a186861e3c1e7406da5d20c9c945816f00da02841768ff5258a4f8ca0193071a820d0c0848f4504ae28542c88e5d024a03345b68021086e4b5c6d18b98814301b40b783272516532412d835926b6397433b83c11af62db472e8a4f014237b26bdc229044a1a0434580c911ca3d147c84677864e0d649ad8e5d02de4a2c12d806d29921e4c84586771bda0f249248ea3149d19deb33935b29921c1438691ff24da23921acc32700da16442c683430c1e070c3038e57060901b60b78327251653243c986770686164472e806d05da4f8c084812500962fd46a083cd16da0d646f68ae716d616f43514d4185a60edc12b835c97eb42ec92483cc96db2db47228d6904663b225b6cee92d0e3af2405c05325c101b633b834310160c9ca64806d0db21a2c5b6865300a63ee25bbcd691dba112c76c4b6d8b22197cb0c8da31af5202e036867706860c9ca64869d11ca202c4c98793079a0d0c2c883272992368c33e8e8f05fe5812405c40f1015264e02994dd0829202e33b8343076e1c148b985b3064e4a2ca6490bb0dfe23940b7825b00da1a742c88da30cfa19cc72e8d7505fe4b84b02804b0992577c3dc8b9f0d463b5479082671c4d1ee69ac823108a23b52036c6770686164472e816f064e4a2ca64879309a21c0c386912b079a16cc92487b900da4b141c78fe924fe37b435193591b0a202c6b446a396ee2db43d38b6a80db1ee419394c925161e4c38683cd249219dc09d83430b22397489586fd0e0613440b7825b280e197c036863526da3fa46f68b6917ea4d64351406d8d1654442c88e5d22561c3438194c9074e197c78486351fd237b4386806d14ca086452747b9864e532494587930e1a0f34924867702760d0c2c88e5d225605bc1d3869d0cc2350417692c527c653747f483591bda264c55e8bf30f722fb26a0c67706860c9ca6488e502de4a2c12d869d0cc21e4c38683cd249204ec2c88e5d22560e9ca6e8fe913262c3e029841493271c340364677864e53243c983cf07960c147fa96670e0a1bfca9687290e5a45448ff877f004219dc9ad869d0d1221ee74784368cef17042c6416f864e4a2c3c994e70db6501433b80e90dde0ee49038e5f2446544c0b78ea48ddf539caf095ff060919de193940529ce269c9458f43298e52c417683591fd2012c9118125021a4aac3ce8ea11326131c2d84327808e21ec85a8677161e0c9c19e8d410dde1df436c94dd081e1bd46d18e5d157a2adc55887b9a9fa23ea37ac4371ebe400a377cd410f721bbc43d8d2f238e170480191bf0de91bbe6a087b91a5e0c9c17e833d216a19dc587887b0d1619e437791b1260e23947c8c40f1b45350643d87031cbd0c9e43d90b50cee2c3c72e87930f720f240cd8f4520761b6437b941b0d3a0284207872f0e521cb417682eb064e35044728feb1d463e4452b503b90f642d433b8b0f0f261ee41e4819b1e8a471c69785b31cba0144945812525a208443418da30d1641647518b989e8b1c0c86f4b0f8f260d0c7a2467790f6082c10486db161e1a7472f92230cee19c49704e5f8c3203dc80184e6961f1b6c104820b216a1ee443d879306861a441e4905906e6066c8e385b3024a00cc084843b082a437c9118da31d42131c81d8e5f156e2acc5878ab0a0773a8cb30903aa1bf186486f50b590f616442c683430d2e183c0e186072962506c72bc72f230e16aa3dcc87b0f260b5c1e083bd0e0a570c85a83311b663d1472e8e57238e16cc3dc4fb98eb64b823dcca8d151628e43dc8a649e8b1a5c3b78729283536ce2c8858d0c1e480a6bdca5515722af4548929914fd0b16a948f4480db1bf4899936d1e1201b46ae8d851a9e35ec6de8db3030a0b123dcc3710f7121ee3c9830300a20c047279111024a506c019847d057a07e438692d10d2e1a2c2c8843b1b4647bc55d8ab3156229ac55e8a910b6621ea786c707112135d67868d749e0f544478395b680db463c14b806d00723ee25cdc0511fda1cc47b58635042121ee43d956a97332e6c5cc87a717413c3678284511e1939267248e9aa5a31974968507b81aa41ea8f3ce8f08793cb6751903a9e13479c6ba49b19aea3c242258f0c900b1b6c16b89b124dd01b606e8233059a20140364d3d9e5a3cac2238d7c8b3b167439844ed89da34f2968d419082941763ca9674a0b7416c82e83c8a58b0bb49f18053177d49ee17f9384a4ab57bc1b88a66a46f19f4b0251e79e0a111c78451bf817203240e7513986d6299a003c0dd052e0b2441387b12156001a85ad4e505d638ca13cc279282142ce175875706660e5417587572165428e33e905f878a3fccb024f078cfa0f12780c615079d359e69a8d67092e)) (q (ReplayFast.packedGroup 6 0x24eadb868880db1e4c351834300da024c09c81f70ace171c8f7806d0d460d0c2b3851b05fe048c2e3811b12221a7455b8d5113fa1b343988aef0e722af41f88a6b24c24b3a0fbc13900da046c351891103ee1034202821f006d07de09c809300da046c3c986a312220d0c19e869d11ca0874176920b2962471c091851b0a3e4d4c38289b715de19fc5b6413980da04e40b2c55f28dd04e6351834300da2444081869d0236024c19e88e5024635441768793043a482ca5891c722561c1490285930a2e523439c867f0cfa059409c875f157904e646787e9116204e20b2c2ed122207dc1b19307193641742d283ee8273164c11e8265005204fc93a83cd0356181c0b291c1090204e2132c8e5006a0fbc9f184810b4a04fc31081ab02ca04e68d08aba82071bbc5d0409380da046c3c986a312220d0c08181390ace171c09182ff0a36481c3c985670b8e482c4ed91ef0d3a0fc44db914f0e725a5c53c8ae1149a07fc2df80931a6a115496c4139820601b428f81030f2601b410f81390a42481a10fc793223e076e29091ee8273040c036811b0d4624449aa806d0d462444aa587930206453c19e811b02720d0c1d3869d0cc20874905951b238e44ac01b87050dee0bfc1ee909916ee19fc5b689b103b6359c3ff90ab0ff6209c7c78e0b224637b412d8257068e0a4c15982cd1a8a087c79b421d8b8601b2100c6e910fd040e351834300da080401a86ef0d3a18f4081855f0ace171c90a8727242e44ac37a86811b45040e036955f040201b435182650a3a0d0c2c98793241644ac17786ef0d3a145c31e8661067a046c09c8da9291a4aac38287390cfe19f40fb84ed0206007c0518d3b0ebe233c458823d0a5e13b428e81d9006a0e9c8e18347043e4ad482b85cd09760a94310821d0396070c4038ce7117a133c373848123422972377c6d90c6e197a132d46f00d908063518911068601b4aa582010abe48542b342018d460d0c036891117421a74aa5811b04025014132969f0b250996291812305fe3fa48518da284031a8c1a1806d1af61a8c1a1806d12222e8434e954b02360cf409182ff1936354410092170d3a1c1438190a30e6219fc276810394c60994081823308963cfa100c7930b8e482c84a80a30d3a354433087930e0a1bdc38190a30e620fbc33f8d3b040109966b8822f0ddd08062768481027214bc2e3826506164ad42e686210772369c1008db297431b6432f863519352bbe5b48ba115de16fc1b8921e9acf4bfc10e82971e9134ee2768d3b02060804119844b1e7534ee2768d3b1ace08bc79f84971afd36a6351834300da164c28e919e840313b422384511c52040c79f8ed71f4a080497f4da7877204e429783a71af246041a38de91b2e369c3c08da89bd33894185821f046608c49788de89c4b3dcc7bc8f312b423dd26d9cd990886366a351d2e90d4535269c4838d0bff52e4198430d861a17fa6a1cfeb24d6408a6a0d1051c612fce6cf869c8d4701b43518b858f261b4c84a42b983da0ae499646a38d46532403692c1060a2fcc9a4851f26b6350c2e3919f05de326c1ee872d0e521cbc3ca8b8519af1bdc7124bf380da350c35183050e5e48547fa879517e60f3c8c086071af12fce0368d430b8e35225c2d52d26160f221acc3591ad51a8e35192c100da2e146a09436970b350c3ca8e5720b601b42e38b85242a1c9c39584f70ede485c37ac79523de1bdc34e912b0d121bd43124b859a861a8c3ca806d0b8e0c0408d81231cae4b040fc855f0b0e145c5c28cd7042223946a4900f079e2e6c09f81ab0e722af43af88cf113a1fa40b285f91575059659e8bf32cda05926a4c705233d2e163ca8db30a2e161c2e391ef17361a7433e8ee08a5f3524731852e84cb2e0c5748b63170a2e1c2df82649caf1a8c72b865d286d395e0368d430b8e1e548f78d430d461e540368e57242a1c9c7b494449caf01b46a185870d463916a768e31a1661a726d9c7951e1a3c026a5d059251e0f226a1c06d1a8653247fa8d4b0a42471c3c987051f5a0f3a6a5cd431fea53241828d4b26b61cb4397806d0a461df432f88e51ae6159c9364d4b80da1e4ca648ff50b26147490c87051f5a0282297c52f1a95350e03687931a861b6484a4d438d4647246a18d8180aa104a6a1cd4300da35ee2c9946e9ae71e4c381870d2856437c1e74d438d4601b46a186971adf4724091841328dd350e351869700da1d9cb1745678ace596a6a0c2071733101464d46ef9b023cfc2218d7e8d471bbc036969f0d45276e7de8a628d471a8c3c7c2d70db64444af0819b039e03dc85f46a38412080c03682d7134e1b6c88895e109f2485c0cd86db237e400c0e7899b01ee0a3469795ff2555159e7c185668d0736946a184971b6907760ee8e308cef103c93643c1878235cc2298f02878311542278d6e80db4ba4036868329921a8c1e0878f06862e6433b478fa9921e4c36983051fea0f24396878e87831a8c341928b00da1b4c16b83c10dfe36cc7fa935b297a35ea351c6832516532403689db06861a8c5ccc6e90eb61a74405c633101656f2351c06d0d064a2c4ed879317320d0c2c88e5d29922fd45b6920b0da634bc72e85910b663fa4a0286a3280e56f45cf8cc6973301b4341928b13b60d0c3c9920b05ae1bfc1db8d7b297a3a94084812500a656f472249db8f26) (q (ReplayFast.packedGroup 6 0x1c036829d05ae0684a6495e705d61d6415185951c66506c8dc92e085471d6417584f325da3fb488e41a1853a0b6c3c980070342032c96581a101960a8c14e82db05ae4b040039229056a130c176941b09da11f215ac007053a01b40d080cb24520a8c17685e305690ce63aa8d510d110ad62ca8e330ab5068614e800705ae0b4c16d92c1019e597c151879300da0ad40d083cb0b2a4a2c0cb89a129b63a94a0d94bd12e617842d841a1856a0a7416982db05ae4b04067806d13ce06a40d0955b09f60f942f0900120410ad614e92c10546001c03682b505ae0b4c16d80cf2cbe1e4c1e585951342156a15ac06d05a64b0416d80cf0b2a5142151c2a3053a01b41698793000e14240659003079648a419c805120ee5a2415a84c30992470215ac2b50bc6133c2ad851d0df10ad626282b50ab517869b38c01241116b6b2f946d13421572284c29d000e0b4c16d92c1019e1e4c28483cb032e26846bc4509853a0b4c16d92c10a12033a15ac51d056914260d081a91af10a8e14e82db0e1e01b4a159077054614742ca43c1878235d2151d12d294e156a14ec793000e0f241e7819b00da073c05982a30b2a13cc14e94c92bce0bac3ac92ed1fda046c28e8f5917ee0184321920723910a7600387930792142414e83ce8a13001c3c9806d054616547fa80510a3a5a2415ad1ef0d390a8e3c9800707920f3c0cd81cf016646fc03682a32992579c1758759071a460415a8fdf02620cac0339532856b1d6419b81e526223dba151c793000e0f241e7819b237e0e943c9800707920f3c0cd81cf0166400c47791bf133601b41768ff520ee0a8c4b986d9259a197469782b51c2d0d0e16283c1046636442278d8a856b066c46d82b51a46156a151c0070f260f3c80188ef05450b16162834308a6115479d43439b06113c6bf42c5858a3612151cff505da099436d8d6f283509967fa805100da34bc34e86710eaa5a249704007800e0d0c0218007054a0994003891100da0a8c0edc5c90e1e076c79142a386060bfc036800702420d0c2ca8265076e244419e82d705a60a8a17ec3bb06be05cc90542a3823a045c34e870d0e0a1bfc6d58dc106160b344728da30cc61a049d7931884cb001c13283430085099600382a5000e09941a1806d024216543ca82a3039217242ec862085470d0c003826502421c6c2ca426586861e4c284869d054601b40038121205a337c19e83a70b5a19e438892230efa0eec472826505fa57c402892968b5b0d0c3c9869d0546001c816833d1b4628944724509800e0fbe2e2912a8787147ca0341db8bc2177c4c340078606001c036834312220f0c28482ff07de076c8f8859483b7142403683431222001c1e182ff07de501c19e868b0e0a076c32f43ef92be0fba284c00706861c148e3869d00da0cf4284851d0b821652297c6731f51142617f84fb0eaa401cb1245078246405a276c6330daa1b0226ec63906150ee652e850714c50c2e5f58bcd006d095e90493132045001e1818006843b1b4457740c58c7255ba003c0c5000e095c03686d90af21e54a03865f0e561c9431a8a1323de34bc2fe860f14320f34869855c818b095c003834300da1a74185821d0c0e183c062421d800e095c1a1869d07720cf4036821d06161e541e68e8f29ba122c8c143b98da62244151430b8eaa0bfc19e830b21de185415184fb2d250c2e3ca83cd071e0e4426e87950bb259d2151c6d30dd234ba12bc007067a01b412b86d30a11095e2d68006843b001c3ca833d272a01b20edc72b0e4a18d48dc8fd32c49040e0198414800f24441a1806d05fe001c2ca90e30246040c08d84ec800f1e4c003900311de205419e90ef237e0ee41a183a703b6337c9459407043a2db415192cd2b7a095c6f68b6b16de519c5b442a396da2e7c6d28e27198e3e4c7bb8e611e7a3c1402c808105460644185906516fa2e045c388931705076e3c9891100da13cc08d81230a5e2fdc0ed85230efa197a297c123023601b417f8911068613b680b869c8147298c2b98a5a800f0d0c00385950246046c03684f305fe24442764007879a434c1a1833d00da0e9c2978cdf2516501c10e8b6d000e012c051825f0d462e7c8dc95d88d4736947828f3d1daa0a5ca0040078686337ca0390d300da0e9c00391b90cff1b6432f400796da1a745cf86611b4a3c1479e8cc7000d14be091811b00da13cc17f8911068613b66e083ef8d3a47bc2908102867353247fa83a480db4ba403643279cd249446a742cd86720eea10fc3fb224d040690d8ad280db0404036821f0d2e0a96090840e843f01b4090806d0086103c080c2a50f26087c03682cd068604842c68101018d0b3603681210b210a963c9821f241601b41668ee70efe481c38283bb07920c9c15286912096479a152c3270f260b3410f806d1dce1dfc38283c924160a9490383bb140204746a091c910f50c9e3c982cd043e01b40908ee70efe1c141e483732256481c50082a52416368c1f7869120963b1c19343ef80da3b9c6d183bb1c8a2392166c303054b1e4c10f920b00da0e9c09094c926b63974021877f240e44ac38286f7205a0eec47282659b461a74330868116da35d45cf8ed51b4a3e6c79e92ff054a037480242258d2e010a10fc5c500db4ba4036421d97ea46fc11241f796ca487a09cd42b118501b6351830300d9) (ReplayFast.packedGroup 6 0x15bc52b442b8db610aa5c7ced329b12de65c78b9687672de45c8874107652e3e5ca871917250ece5c683b3171d1cf69e6873d2171319e3a082e1253d318657a8af30e322bc23e3c7c706d25aaa159c6db01720b44159926e845f08bc1884c5b87fa33d2619d2ad2ce251ba5d9cc33152d2dd60ff85ac95f32dd45d9954d15f1316634c800698ab0d1467d4c4f84523b1ca954c4789b218925fad08117ea226a0ebc3fd03ad31061828203193530ce2b48a948e9b1d7c466882b06220864661925b16b91d263a68c550e9231823a6c74b0e9a344a618d13d269256f2537cbb503fe29c42b48a6e983f495451b4ba183fe2e847698d1c983b499c6f5825497eb20ac50e47238e462b82144c1cd01ea527c1444b2985762ca25f5d0fb0916505c06592110b552fa639a90e697b731ac64681b316452f368e1930321f91c8e5468a9f05c21c8a5d0c64d214e18a46904723951a2b8c5698ac90e9618a42758722973b093432b4b9b86d646125c3d4dd280e10ec6d14b838236048c4c34b8185fe5a425bbc2ed23be05c4af64b69925e012caf64071807601c23e0ceb71e2636f47368f490f823e125a1ceb51d623a3474895a11ab92cf63af88cf10ee227468c92211a22143c68246c3821a170436145ff8bfe0d7a59cc6ed0d792ca69a68f250b552c3601b84891d8528c60b7808d00c231d401b4a258236048c01b90992cd526de2438c9a93634ee491985bf16bd261e956887a8e2f1c5c2d6495b95fa16f45e7491d990215942b78c888e7b1cf43a08c58922329c42dc8a3691b7263487c48c38d9a1dda459d583186513963ce84e490ff48248e08e9f24ba48d243dc06121251e5e6ae8e911d6e3a347588ea91a66111c3cb4827994a311c8658b42900f24e47b3929289df13bc518845112b520161b388b50eee211c41f9378843705448f2821a8fff41ac90681a506bd1fee706859924191e3e2dd93b48e1f157c43c46f98a3e264a37bd20922321aea2fec5fd149919de7548eb508a23572300c601278d14269048509006a19da37acb3907fa2cf2379cab107fa2ada377c55f22ee159a361d45f282e43ea35ac12309f117862c885e08d472b743708ade8bbf35542ef8e948cf7061483e45af955e0d9c54f450182a2171428084890b5d19de31f84ca8ce31d1c3c2963b11e5198e618838318b6319a325c6290c95188636686208caf553c14546218da22fea30cd48306f20df460f46119916332c603460fad022fa227cc4f92d1918061be8b168bfb2b6c0d98aae8bc339747a845df888e3a5a031c063154116b639a93648a1310e49899209019a45ba267ce491aa9132e36992010d75131694d8aaa890f122487e447d8996130c36141bf837e0f1a1decc9506d23042132cc910b550896243918a818f2d241b88bfc80db0dc41b48a3a800f4ba4003400d878a1562003c00d044a001c00680c7077a5324af381db0f260034063811700da1d6417595e72992001c1329295220a2e6c205c539066d099603680c70eb21e4c006811705d6579ca648007042244145cd869d03d60cdc2a58cd727ba471c37f840a83b700b410840c7801a01b41328007216e076c0634265801a001c13283bd8f26247490342cf84060092132c00d044a09940038793001a0f3c26283bd000e1e4c1e492c1079e00340e2806d098a3a3c66084e71a5e1b4c3be86c50242103c348929521de06ac1b9811d02da05dc23e830523920b3a23ec55f0e5e1cb44e9847d0a76484a23ec40f0ea23b842ae8dff14d658a462785cd090211f490e924d0e8e0da460e447d88fa31046718b9d0e8e086445944c5877605e490543bd84ca2394003800d0f260f3c090817919be16548958676859f122c70b4265801a1e4c0d0c705264102861fb8cf6805730546798bfe801b02843ca800700da0034a6495e700560f3c132875905d6082c16795971c6613fc87a81a12c410b3eb4a890684cb02843ca800700560f24036800d0eb20bacaf394c904ca0cdc0f282cf1cb618c4ab792e0859f0034a64806d0eb2001c17580a104ca53b419b426580da53243ac82eb2bce38cc279890725da3fb432b8210805701b4006875905d653240508795000e13141de81c300565114483820b2d2900ae3ac82eb2bce5324acb92e11c6600ac19b928f0c6233bc15a85df059d00360508795000e01b480f850907920f3c0e581c321de003426786db100a18641328e8e801b47bc36c86110c1e1804388800d0ab5133e0508007099e01b4a1b89070602506a267c0a10f2a001c28483c9099e01b2284c0a10f2a001c03682d7258213140e189870bbe1bcc8f890ef203e506c397872921ea10d434e44c581421e548f884c489db1b449e644c585ae02840368007258213143ca83cb283655f461444cf9fea52b461444c58f2a15e42e392dc88fb3b8467242d39eca137215ac2eb28350a8e5868bdb16510a7618083c483430bac9708e3319b90286003806d0f2606843a890550d22028417595971c6613fcb1040a18342001c03687510d2e1a443c9905501420b5ca0d92c10e5e0bc417682a329a60a72151ce8f200619ea14ec2d305ae1e4c4c384390b59028600381a10d2201b43a880a1237e1e4c1e4819b2006266c34b8d7320aa0a743c983c9060a506c028878f0db6488c14692e1215e1ad214ec0070f260f240cd95b28343)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa41e1840d24f222d2206c75d0eca233c43b873b25ae2bbc94993690c1d0f0eade87710ee6538c0b486c926390c8e10e875d054219fc19183258abe397440091b9231230a2191c21d02ba532415095bd0e7639ac96b8ccb25250a8610e82a106464a2c9624323843a057415094c91cd64b5c665921e8543057410e82eb05423fd4151c05310162efca5a42a182ba5324735821d25ae487c3688a4e843b0874091811b0cfe4ab45fb421d82ba101c202840d297608748398ff51732046c290851b0a3e4fc4654832305461b648f792170e160a82151c21d02ba10342029073173218dc7fa851b1e2a4fc41928323080e399c08d8ca90a3e1484a5d94c90db247bc90b86fb0e161c240e88f832b022d0c3e0421d843a10148e1421d880e0574175863325da5324735904511b2213c10e82a320da1b4490f83c318f61e8c59543c38b7e28ea151ce6b05464f341e185bf14790f0e82288cd1f76233c41b83c3256628ea151ce6b05461b4453442a3a08a23347dd88cf106e0a8c1e1c379267e43b42e686df1af2306499642a38da2299a10ec15d05d618cc97684070eba0a8c83689db04390a8e0ae94c91cd60f0c15193cd099616fc57644cb86f21a1a1e1d045119e20dc73590ed0cb21b7c2e6932d047a35e409f834f14a10a8e36890f685433e0c5b64239a08a235445588cf10ee1d743ad927b03ef1d7454193b70ec62b3a0aec15d0eba3164a21415d8eba041489e92c1002d0416082823902ba1cec0fb8007208a233441582a107861f1c26582a307060e7c1708755085e196463383110dbe173409382130aba1cac34444cba08a233c44e84cb163e299c1fe92ce89971dcc82288cf113a001c2bd94912a1a175484043c385424114467889d0e761b3485c83c309964ff458b87952729132e39d90b90b6641144678837070642b4b228658878755442f084fb0bb21e542bf93951da64e4ca8742a1a08a233439d9663099642e49c38403042a1b445e24215870608520fbcb65062e001c3b885b325ae579478583f12922239c9e7415d87860a842d98e6b208a07dc46788cd11b2196441b884f0b9a132c30893fd26fe4c140ae895a8c2307dc82288cd073a39ac1a28ecb03fe17841a68a648bc316fc57e44cb9872550c1a695d485430a84735921e85435a3c73586cd208a236442780170806132c10ad045119a20ac467883721da196425d873b0d3e4a6417095190622085436882a08997595c9828bc488071b445ea43c387861dc496b93c52bca241c1f888e7279e524467643c39cd60c5e39d90b904cf1b3413342a38f8e4a64a86423998b2041411c801703ee43b432c86df0b9a4cb4ade86330d32307480980b90192033427d8157185216ac273877b055d08e600b82b90daa56f43198239073a041461880c5080e0d14a5d86f7078607dc8768e0f1ea2362477582011e9a113418b41f79cd638f487c86d1131904160fb84030996041454f872d05be1cbc1518d0318262d34470887d0eee20fca058ac9151a0e0ca8c90ad21224a74570823d027e173436f85e10b5615843be850f0d7a18422f0c5c10b55132e20181f7020a0bbc39784cb000e5a3460982a30bc21cd457045e196b6232454f834d1519132e20181f718560e741a28ecb14c62b840ff8a78880707dc2018c59073a0d1461586990bc1100e082872d269219fa133c6d116e108067678eca83ef07dc10082670772100a20cca572ad62962201c2f108061064a8792d727fa4e9494c81ff12b5106639d90b90e922c7a201d6632a8631dc9e642f18d9a564a133c26707720802133c10503ee0804003872f05de5a3439d879304ce0bc43ba966316ca54349d28a6f03fe307a178c73b21722c5caa88283869a504a133c6c5212908060fb810505e20bbc3968729002e0a0c36984cb04ce2ee41004283802e041417789b683ef041462c82f105de0e7400b83452b7a30c420185911cba55c2082c1f708321b0c00e9447000e3164349875b020a304c5a682a3121a158414146c3a88e001c349841903ee00cc086944718b21e4c39185b3168a482c36147238eb61cec39886270e46487c58f96630e9354341fe88e68e4718843b087a7119e1b4444e95e91805106608d81f685072b24141841918b6343a0fbc1f7288e0ee6349800683ef1d6c5e68cef07724a2ca6e86430e6213a40fb8b4d14c61c8c5708749270e340ca4c94d7150618a454f8935174107de0fb88db2a1e4ff4afc954328924a644ad48dba70e487c58f9663267a2c9a0fbd38725ae07da1dcc75b179a33bcb4d88db024a537402283b9169a24342b0872287734a2c11480070e761b4c486858f0ac20ee45b694bd0e1a320423f43b98ac20ee246dc75b179a33bc133c39d2a5e04949458345008a08a41338c2b1d963bac6c4823114c5099e1148345073a39ac46d8ecb1dd6383c6c48231149e52dc13394bd1e312f36091909300c22f3246dd68f11b514669058519018533be62c944699cf426463a4ce58dfa368a4b4c08916da25a266ec56f17f5335e044949c92d337b44b44797ab021e5a665c6c914c1331e17592ed0c82326a660ceb31bce124c7544ca58dae01840468656992b00b40178642991b44046464c9189be1a72646d00b0519322e1b78f9699130db4138902b26093206a7791070d7d31d67f6917c972b303c1b48c929723) (ReplayFast.packedGroup 6 0xd36576836b264e2da45c442838f3616fc2db834d050623243a08761119e236441b884f0b6600ac00b837d260a236c36b8b690efe4de43c88b2091b700ac3ae894d28860412464c02b0eba2c5c4a79443120604121a6c02b0eba23243a0879b0b7e4dfc3b09443119a0d3458d48c98d9a00ac588921e912b08f47da428380561d743cd92d70b7e2ba4a21874105062baa192cc6916d22f8a0d8c73321960df47e881ad03620c947e6829b09764afa41cc2f3212520ce2b98894904b1b44604480b87f23342379c3f90de5201e3688b06900316ec64147c78c82588a3d3c57919911e8e2e18c0c8053170c014475580664a12361c7910d850bd631e82f48e93022c046836313811cf63978f6c8e2f038c7ec41e1939e0782375c0bb1e2d10661fc9500805700ac20c940505ae1e4c36d87110dd605f490346eba6ee5012241cfe90e211066a0286df21da0dcc40a94c6877b137c91186df0dd643b41b994c70386266a1dbc6db21b90ece3498b5c84430bb4013822128990c5e38b90b884cf1b3497182668057532401542678b6e15cc97784d307f23f142e7849f0906115a007c2ed023a054400780c28057001c349802a83ef0ff4327402b805604ec0fb83b3000e4b04090875d020a0bb49e282670e66411418b88cf119a22c47dd83b706e22bdc9198b8515f10ede82288cd1f76233c4588b7116e6170c1de43b383ee00ac39d813b0eba4114467889d000e4b04090810505da170c1d983b708324b3c0ff83f11f8e3c2c313875b212510660039045119a3eec46788b114ea0ef6176875d11ce48cc1f88f0b0eb62e0c53b43b78766411446a88ab2786487c1db837116ba2c643b192bb16bd0ede5e28c0f0ec64aec60843b3a5764e1a17ec57325dd07de015875d000e048496085850d6a04141778ff50b8e1e5426f95692cf24c1c12884f5234e3332015c02b0e7607dc52d8b910276296c1d982672c12411446792c10e660edcaa689b305fa31821dbc8fb16d50ece09d9609062e099c82288cf25821ccc8ea8b712a9a0da457a82fd85fa0eca0fbd045119e2274015813b0eba07dc8ea8b8f071507de960802b03ee411446783b7188a0bf444e83bd17fa321467c89b2877b3b4c5e09299179d0ede09d802b237a07dc82288d51156106439e83bd25820bf67fa83bb05da001c3c986d305fa0edc1c843bd972a1e4c3338369184a1d8c1de87238da64c82333cbc525322f5220cc6c521b907de82288cf02761d745a281f72b32475441294d883ef2d1482288cf113a04ec0fb8c450c421cf40638ed314d908e609d82f083ef2d1417896270e7900ae39d802b000e08e482288cf0276099c96b921f264a4b5c3d388770f2a001c0fb855f121a199c20c41f791f61b0c5d5402ba08a2354455802b0f2a001c48686c303ed00ae003802b047317240e484df11ba173432c837320de1c14a31402b90724b0409d875d020a4a2c7fa9045119a3eec46788b10f2a001c11c890d05da1cec3618b3d03fe00ac9198a7484735374aa193cd2cb22434361864304710e461b98391071e415c26d940e81430fe405046fb99ba3022361c4df0b82341a344d2ad09ea31f2343c1312c410a8e02582a28c6f170c0aa8c0c8c2f1b4490f4611819a20ca2ffc72b2c9117863ac85fe8aff43f4a3783df2385132e179838d245628542ff440d8496138a17ac2f52c6d067e0cf954087ab179c7d584cd0e210f0e1c68c48864b1ccc39d929c864724bc02795ec854316fc251415d8b7e4e2a09dc75d28421d7409d82eb02ba272439695d926921a640038c5482770574150875d02761a64191890319bd04ee0ae82a106462da4345830518b20f5419286dd0eba0f0caec869925d24114467887709962d142ca840d2ad604ec1b9831f21da46e42bf870d170e336c3708cd28aff4ba42bf413b82ba0a8419184cb168a0c1482288cf10ee103428989c918b20f543ae83c32bb21a640a9859525d21c9439594dd16d21a2c192833b17ba04ec0258eff259a1c3437f88570bc6577c7bf85e117a24d622f0c1d12b02123475a440d82ba0a8419183c30d321d741828c5907aa132c2ca92e92bb22da434583250dba17841b9831f081a46e415e857f85222db49bb857e8bc30a840ae89c918b20f543ae830506460f0caec86990996054c2ca9045119e1fa497487250e5653745b4868b064a0d7c19d8bdd027e04ec0258eff259a0af437f8857081a178c7cc95df1efe178424693588bc32bc45d191d9172515fe5c38a548997240c0ae440da1da32bc30b836f16921b845a543c382ba0a841918699280d0c8e36e89c9024632c45cc824b0cad0a860ae86dd0542420c191803523864a2a191c2a329390a860ae95bd0d320a84a0342a38cae444c12ec0b904b90a86ade80530dba27245ce8b98843b0944589415d82ba1d74a10415d8d161a6410e875d0db2476c66f821d0eba05741918ff505d60a8cade94c925d20a8419286d923b61654945867f078646e45b6831f27ea46ca1e1c75d0b221cec5b6870b0e1a559c5c39353100d0a8e7fa928b05d60a8c9624325a5225072191c699043a1d74191867f064a0c8c0ae94c9043a39acade867f0e561d9446786350e662fac2d9921f254a4d4c1fb940c86470874a0342a18d320574a64821d05d61ccc15095bd0cfe1cac3928323250204fc82292d7119e)) (q (ReplayFast.packedGroup 6 0x21dc00b907305da331465592330236048c6618239acca367a10bc02b0276010408282390506005c10b85bf208a233c46688d911623eec42789032a8613d4af292ad05d62c1c9828c7b06e630e4752812302aa367c4d842838276010410b88c92a8508e6015813b008204149f5921e842f041490f415385f21f1a082c2150d921b4408282170056010409d877104720bac36287730e76054c5da936125fa549c9cb837316be46dc5914239996a32ec39f85690b9e4d848d14217920608e20a9c771008204ec4038c090ca2300a082c21500561d740a9828328860414015813b008230dcad482170d8a1dcc3b090bd119e2364aba8bda85071d7401594431206041210bcc511416315a0a9c02b0da204ec0208be52cae2ccc00b877316d2054c6354215842e085414182d3027601040158017069a0bac08d921f2c1a0dbc8398b5f208a141c46788cd28462d721a6c7a727850b4e020813b2a860a0c10b921f06de291a141c215008204ec3648ade842b085414182d305d64bb431f92ad198d0a0e020802b02761d741699443020a1b5c141921727850416015875d073a04ec0208c37020a265c16e8ba885a700ac09d80412a860a0c144d337243d0a0e015813b00822da4b06921e842b0b4c279821511be0a0c091811b19490a0e27988df0c7e267c6634215842e00ac02082d3050604ec362875d2886485c61b8773051242f40d98bdb042a2eba169c6c50ee6085c020802b027624341a6875905d60d4c9b091d525164bf43b2837311b2213c1da82bd2b760a2c0258249024a0b4c11392c286a70bac3ac86d10ee21dcc10b8041005604ec37d88070c4220943b281b30e76235c85e96552346225c1b984030b9a1e042fd84fb09a212540e894dd2d323f24756434d827600ac02082170ee62434368835316d20d3461b90bd03662f6c5d7821518ad0d3661b8b5516322d1c57a8b230ade1d04170903128ca1d3411e834c86a71dcc020813b0df6201c412935717890a26020813b150d0a0e020813b1632440c46c884f119e20dc3628b19100e2da49bc8b22842f00ac09d80411551054e5cb8215299501060158283073e01040a9821702360bac0918289072e306c839836f0eea1dcc39d9045119e23344588fbb08320d4c35a93bd246610344a7894d16ad10362068b508d6b290c39d8b5316b247d4b41435385d616142ea835288330a0c1cf9045119a3eec46788b1113a00ac0a9821702360bac0918289072e306c839836f0ee61b6c32b92170496273c01b8fc5246626ac59f439793760a261cf821702a600ac735898d06ce0dbc4a9802b1cd6048c36b892f0cad085e1cf895b02a700ac141839f008227240a98aad05d6085c49a8c1b20e6048c08d87750ee61cec82293bd119e23344588fbb24660a244a7894d19790a262068cb682a7106449a9073073e0a0c10b8123005616142e386b5006a306c1258bdd02a651bc32b8289072e1de462349c9926a26ee1cf802b16d2306a20cc93520e60e7c14182170246046c020875d005604ec4dd84190db6195c125954b17e5106659b893908322cba4ddc93520e60e7c14182eb042e048c08d802b16d201844ed89ab0d1124d61cf8217005639ac49a898d8db60a8c01a91c2926b00ac73581230dae24d210bc39f005624ac60d8b69155a085c5514041873e0a0c015804106de26344dd89c9149628f41f89458947b15eca3749c980560a0c1cf875d131a26ec4e4907302360bac09184f317c204ec34e49db927253cc1fc936a939f47d45a08bcb16b12726637873b277a0fe449489c18af615fa4c6c39f0082256e1b7828305d61dcc015892b18362da44ad8a4b042e411446788cd11623eec91986931691256e4ad82171481256e5a58fa116810106141839f0056256c4c6857b1376010455642a3854633f24ddc2eb0246046c279875901864bb48398ca51cd526364c6895b073e0a0c17587730056077c4958c1b0eca2da446788cd155a22c49d88fbb24661a4c656498d92b60e7c141802b1256306c5b48ce092b70a0c1cf875d005604ec4ad84f30236048c495907317e5256e015839f0eea1dcc02b96a523c22a8a4a7c8cd1f76233c45885690b9e42c480d848d06e648bc8d049138e7e244a288c3fd0a21103636d8d511356103432b494d8eae354484949358cae0234497c24d136d236e0ff8274873f0e7c3cd85b70b7e29121cfc283073e0bac46d879b125e41cc08d8123208a233c45885bf0d9a13d41a98be107e20fe424889c5163a4e3459f492f85d616fc366857f06a616141fc8a3e91b70e7c464c5c72be90e7e366839f11921e6c2d992d72bf21cec9ba89fd100123263cd85b32bea2d121cfcb45243d0d4e473945916c241143ab88cf2c66424a1a6c6df2a7d0c962df831685070a0c015875d064a510c1b78367002e43e487686df069a3a1c735967706de0d9c4a989b6869b1dcc1fe8fa111ce24a43498b24864b00ac3ae94430056005c1418e6b069a23243a08761119e20dc4978e87064a0dac170958f073e4a6459a86590dbe1734a9f823d20e20d4a192c02b0506005c464834d125e3a1c73586d71c8e1d043b088d7112e235442f88cf10ce227490b832504ce24a446d87410ec223544dd8e6b115658c436f9677136d24be3a08761119e1dd43b988fb87fa24fa46dc69318d923264bb8b6915a1) (q (ReplayFast.packedGroup 6 0xb46a3781d68343001c0eb81a1068a267c17f81232c3626aa0ebc1a1133e075c974840f05a216341f78007068a368c4d594ef246a1cbca3b42d1933e075c0038345081e4ba40d0876d0553172489585a91b45075e0d0899f000e0d1417f92e913265374945843b0452075c15481d1239e16344d58ce5126a44ac7f48b6d0f2d0aa600383450eda001c1a281a1133e264c97482ff13560a9638191da83af4ba417f876d0db60aa44d541a1800e0d143c581a1240e171415281a105fe001c1a2878b240e267c3b4876d12064a2c11494dd25d2001c52a81d706e630b48db8ea50c8616720ebc6db239e2db416c9113051e08f4168870d03a253744c983a3072233ac32181d70e62166c3419359198217bc55a43a392522adc55886fb15710a960d08007068a1e2cafd41d7854a2adc51f81d715690a9664f8ca319421e220ebc735191506860d0899f054a068417f899f000e0d1437c89930a42447c3b48a248343001c1a2876d03ae04849748007068a1e2c5358a550746473c0d0800703da3b449a091b3185a3c720d0c1a116d90e8e0eb8121070f1724003834523f629aca7282ff0f161da438187052bee59e430d9131102a17340d5816d241a30b41c3839d1c3e158c1d1904116f90e8e2b182c31a3e392c7998c3e83af267ca37966f000e24e4b148ab71562075c55c4103803a040a156c35d055a0e8a4dbc0b7230d26c605c915a9357368c3b495f6933f001c34b8344932f384c69c84471c21263602c805f1b1925b625d84b91ec5256e00e82f72285254e72890c88c6b3bbc25b8ef6840f0144103863504f5253e8e590c9051925361618c9c926b52cc3869018925f0bac3a987258f4e046c40591708bff1c942ff42f584960bd21a0c58906811a1e9488e5b06b918d639586350eb22744343803690c34dc4937475b8eb21d6a2d4d23529de10ec1f385a88d83130c36048418c7e2cea2aac7570aa920963c986931a950f2e3ac82eb06660f2c41291110db605e41df4825a992579c10891c903d627ea28cc2eb11be15142a5847e85b70b6c59c43cb85d61d6419b8131073e1e4c00395e71c6614644e04331866250a41e547c78e6a474a1a6c5c502a20d8c1a6910a8e47088c39147a785d61f1c3d3820322e11f1e17588070f8d202e352905910c60cd40648136900f0bac8b8811d022e441435247c7a5161e9e3d38e5b18e21a923d3c3350666578c00c46ed8e9a0f3c1e481c507261bb23c7c3fd14ad1de629c913e89974e643ac84ca8eb70bdc8b043c3851a0a440f383c28ddb1b4c06786ed26de45ba3a6c39523311c8e3a9872b0e5e318a37dc7350b76075a37ac3f910c24b8a275c4eb0f1d1ad631f96528caf134c893465187fa202a325c5c304c91806941865684cb13d4132406d80da44e451b45fb8c4e237a2aad39f020e1a92283c2f317c113e63698b38849b09340f04089811a022414644958eb20bac182820329ba38cc7218419a0b20cda206c86311d5100e62491d706650ef63978d14873f0e3478f4315800e1d740638793062a17240e481211a1a137cb3e896d07171554181802a862b031c0908315000e00ac0fc86cd274a1a4c1c54315818e04843c980c70e46031c01581f90f26001c18a86db26410c5682288cf113a1cec68c83150c8a4e1c1dd9221243e1a4c1cf41e18b8a51fc0f0439f992e0da460a435386a62f221cbc6cf16e90e4612783a286a7094c4fb434d89024eaa0d8c1b3217904161f8864a818f191406381b1020a005c020820303f21cec82287cb119a189c7dd82d30699041608280c7008207e436693a5208a233c46c889d109e193c1fc8353062e53cc349893886a716dc2df93c7278a18049828b048363041406380170d9a01040fc8b45062e06c439d86cd0f961d8446788cd113a3eec32783fd05a63a1a0d8c6cd008207e408280c7168a0c5c9d294f30d2606c21a6d561136d0b4e36b82ed236e093c5c540c7820a031c16986db00821e4c36681f90e7641149d287cb119e18ac44e864f07fa42541cb800685a74aec2d986cd008207e4822921f274a233c44e864f07fa170c003869305ae269c36d800705a60e2c1768391236d031e0638041000e1b34082875d03f21cec82287cb119e189c315889d27fe193c90f83f107fa2c9c1a682ed09ea1cc42e18f0b0d261d6a063d2bb0b661b4c3c9804103f21b34822921f274a233c44e864f07fa42540038693018d04164818105002e1b4c90b81050d9a01040fc93a503621a4ca8794f30f3506c6366804103f24e9400b869f208a233c44e864f07fa0fe402b86f513e25a044f9966f036230f217cc2bd19390b4e5a4836b190904160828741000e1b3402081f9274a1f2c3b086270c56233c44e864f07e20ff416982f9062e0d4c10189a7041213e41cbc6931a090d4e0038edf069b5aa45a542f99dbe57e2169d3a5000e137c3ca86d32bea1a4c15792170b662d2418b836b018e321416b83bd10810a0e176900c842f488410ad64b1135041600380410d2607e439d81050d9a1f2c9d2862b18bd041639d86d3242e1b349d28761189a233c1fe93f6808304ec0208105042a085c11cd3c3243d0856015813b0082041410a87752c1a4cdc176907316d21cec00b8761119e233443b88b11f760a0c1b78b5f2b9248cc08d812304722d72141c73b0ec223347dd88cf1162) (ReplayFast.packedGroup 6 0x3dc77983a501a22bbe02c886f10da1ec48b4800300dd2ba61d280f71de614be06884d6825f03dc7798ef7095a034405d8081025e38fc02d81930f9a223c24b8eed0bae1494294845b88b63bd2097c0bb017202cc2978e8901de04bc6b58ee5074a03dc77995170f6e21cc07284971df227d6ace8eec8f3b03dc2478ef28a5f020407b8ef31dee14bc292879d22d227d44fcc48f1de127d602c8d6b08d63faa3cec3a501ee3bcc06887ad092e123c7768ef11fd6117ca7f8d6a8a5f3bdc0c4808101ee3bcc25680d1287e06ac1d280f700b235ac23589f513f2150c31143a581ee3bcc05d84410a5e3bd422a844f089235ac7768eef01e2039c07783dd2b3a3b946f88e89086e3be42f9852505362ba477b83a50312238c3ce854b00b638fa574c0f71de614bc77a84551ad603c477284491dde113c776959d1df20a6c257844101de3a242f980e71be20204068917f1c7e016c0c2907d1487123c14e8ef0874b03dc779852f1dea113c77684551ad601242248eef07ba02cc4e889c701de3a242f980f10c460e941e388b31dd51e7607b8ef3095a0204068943e8a5f1e7422080f71de602ec297959d0cf2290c90480e71ea914be3ce80bb01662ba4776916b08b614bc0298432874b02dc05c80b3138e27441d24ae981ee3bcc2288d6b01ce2a0e24b8df090531234778479d888203dc77983591dde110ca5d8eec88271adcaff85a125561e7219cc3df1452122c2098ee30d3e197491d8eb885935674777429d82b603e62d28e7281ef03dc37e8ef881ef03cc6b580ed1be200e4068833905924b4c03782c91dde12e414e8ef701f23b9414d80f31ad601640768df1010203dc74480d10f5a20a444c81831ce50b261648ef5053a3bdc301853b212d0a7607b8e89031203b46f8808101e635ac25d80d101f23b9414d82c91dea0ce402c91750f6211e456892d3150602cc0288ae91c7e2bbc29285370a8218147f680fd053a00da577d5b72a220f9c1808ff695d302ec05b8543228d2b46a8b8d6a85930ce477680f91dca0a6c0798d6b00b203b46f88039010203dc74480d108a656d43d682c91dee12ec0c488988593034407c80f301da37c407b8e8906723bb46b5803908a656d416487b30fee1ebc3dd87b100b23b9405d80b9105239cc0ad8183092602a404a81b722ea3bc4771825f075612e42d092671dd63bbc1aa83e514db118c471482986723bb40768df109261ed62d28ef085931ed441487af0f761ec4772829b1ad601646b08eb9221209ac249815b05923bc473981ad22ea169425d8ef6867303e4772829b01e635ac02c80ed1be200e404080f71d1203445368eef09720ce477a844d2b6a1eb43d787b52aaa22643dd88291dd606240c181851dee39cc71f8ad11d72442413581ad1ac20b22568c10f0166458ca5c8759065229be1c38d46867329b477784b901f23b9414d80f301da37c4068846d067229bc5418ab18a3e2702541c0811ad600e46b0906294df03dc74481891dee180c84b433981ee3a2419c8189030a3bdc29f8e3e867329b477784b901f23b9414d86df01e635ac02c80ed1be200e404080d10f8a1eec831846d01e635ac0768df1007203e406880b31ac2197402a8e3b0066472419c825f0d3a02542be8159280d29b622c83dd1faa1a2c9e94a439ad63bcc1ac845122d63bb2405c86d1c451c8e5208b0087931d4c19f82eb22e2014439180c309f6202a046c2f302a2078c1b18373047a0232126c5bb04990f0e1e183c89483078c1b986590b9a009a4fbc151049e27da4fdc503292e00da391c33f05d62f8463992970e4509362db8ac081331b5c14890ff013209324c1c757130523a64e888e893ef3fec7cf49f182aa2c324edc6d72745100e2e292ba837f475c175833d2992079c13c840318921d640df49cf89e20e3491589cf0eb20cf4a64929104f206fa4e7d22b05e60e3419e929106650aee1c891b7057605323d3c56318010d0619f8753000e273c34a83410f4d273eb08800693932a7c8fe8aae855b0bb415649c18cba103a47bc5cf11ee4ea24ddc9bb1382356c2248d5c9383112c2268eb493773abc6ac84551d6125ce3ee915c89e348ac12982f31d8213c4343833d137654ea2f0c38d05e617841cf44f18c721d5c27882f31d820e3419e91530e6225cc4a249bb8c660cf4a64827b1a910c8e7ca83232b790c463a3831128fa40f24d5d24327c1267e105813a92d30e747754939867e006a49ac5c92be924a6364938c912b1a642b34819826e27ec09a47978db2476a3c4c383153d1a9e00383448d07041c84c8f6a8cfb30240d98be48c130db49df45a9834a0062283d1570a0d09661dd82588b370c5400b45638ac61a642cd80430ac5167621c867d11c6151cb02459b8d2e158e0288da0847f08fc64788190d4d12de38f88952c1d127639b93a684ef1cd4368889d103622d4967849d04ed0fbe1b388c4874729e411f8a9e870f15242a88fec85bb547c143860881af035cb2e42d18f9e214c29884b72b120c22154c03d00de509c06d8e8a83431a6c00d408d8586322200dc007068a1a4400383450eda0684003834505a20c0c09080bd017e006c03c802d04520304017808d0d2e10ac20a82dd12d2473c154838685a33b140d0c3030341075e7548eb1088e35720d0d2e9000e0d143b681a103ae0b4417fc5212255)))) (q (q (ReplayFast.packedGroup 6 0x3a46b58ee51d120eac0c3804f1dea00ec0018294809f14ec0d78eee807717cc87595b4801303dc779810f048a002425784ab09523be47778ef10a8e153497d400982be37c40278ef502b635ac0748e8901ee3bcc2f99167048a14940578eed02be37c40748e8902b635ac08780f71de602cc01d8eb900123be41368eef232238fc2a885490d0509b605789f4801300140048003048a14940278ef502be37c40748e8901ee3bcc2f980eb1dca043c1d2829b01ca18144378e3f213e153c2128eee848b03dc77982451dde12ac0af8df1009e3bd40ad8d6b01d23a240758ee5021e0e9405d826d2b6a000c14a8eeb222a17043c88624852b0164aaa880a84db03dc77982451dde12ac0af8df1009e3bd40ad8d6b01d23a243db826990e6388a122c0af1dda02ec89740af809e3bd40ad8d6b02be37c40748e8901ee3bcc2f980eb1dca043c1d283d105521ecc3db87f710e603942468ef91de20f9457480af20120e9c1d58eeb197238ac33c916c82bf02cc05d810f01720f5c74489a11dca056c6b5808100b217341d280f71de60344694848f0932126c24b8ef11dda53ac2d2869f1ce6091477c84af0536545c3d6885111321b9c0c68743212209b40af88ca848b043c07b8ef3091e3bc424b8eed0b4a39cca75869f0b42165c05980bb01720f5c74489a11dca056c6b583a504d21abc771829504c60d24122852f10210d261a383491dd60efc59443d782b635ac01c804f1dea043c1d280f71de617ccada83778f661fdc19c415b81ee3bcc0738df102b60b2e24b8eec82b7056c777810f01760f7422f859c82b7039c6f880ef1d12013c77a810f01ee3bcc05982431dda01242478ef10b4253ac2d28e7302b6060c165814301fa03fc0618e3f0aa2568a165c7e510e65632121c0e7028b090c6f8404f809e37c40a28eed048703dc24b8ef2828b11d405980bb021e02e41658eef009e03ec74489a11be203dc779848f092e3bc477683df028a1ec41218070828b043c0278df101ee3bcc2478ef1092e3bb42d28e7329d6168405980bb01720b2c77780fb1d12268477284ab00be3e8c29e853f0e6238fc359818b22ea3be207dcdf11ad603dc77983a5035622fc07d87df0fea0af4a8b87ad028a0ce6925848f036f1ed47394145810203dc77984ab00be034469485f1091e126c77885a51ce6056c0c181b7028a22641bb9536809f0b2c777810f01ee3bcc07380eb07a23bb4027807108e62ac2027c0f71de6043c1658eef07a23bb425583a501a21eb43db8873009e135a0d7c5250a7e464471f404f8bd2214c406804f01d23a240758ee501ce0e9406880bb016e02cc23983391df2272c0d78ef11d56197409d86971e4d06be14d885300be12041eb919b2a0619840d78ca086730e9405d83391de2425c292948487a3039c6b58eef074a034401e806f0f5a1ec407b8ef301d23a240758ee50956017c068848d1de21694739808303065554ae0965d1dd63be42098ee28597043c05d82ca865b17a484b42cb8a76119c91b9234821f03dc77980bb1dee043c2f58ef5002a3bbc23381d92b8a10f47e78ff683b3119c2a085372051058623383e52675005605b80b9017603dc7798ef70bde3a244cd8df101de35ac01c80f51dca17ac77a83a502c23bc424b80151dda3be41ef829b03b20b2c6b082438cba11cc6c041d99de6125c7768ee504be09ac1318eb91dc601546d7416181ee3bcc2f78e89016e02e405d899b0253123c6f8410f81ee3bcc77b88171dde0f446f881611d1227e406bc129002b03d477280ef0102017c07b8ef3095a0e9406880bb016e02cc24b826925f23bb477183df052a122c34f80151022216c86b87b10f8a4c24038818f1c7e0154739810f10310056131829500be090c91d81d9002a3ae4678832d01ae063c0c98e73021e38fa196d09f084a149429894291c7d0586040805f01ee3bcc1d28717025203dc77981611ad603c477282951dc627e407b8ef304d3125c51483df1dd905860c481290dbe03dc77984ad01a234a401c88bf0f7a222424784990936125c7788eed07be28a4771829f0bae1d1494e826902c20252094cef9065a3b940788d6b01ea3a241d280f71de604a443788bf874a14be3d89516865b020402f80f71de612b41d280d1016e0af414d80e50e2e21bc4368e890f622264ae7906901de01c40c98eeb1ce61e7471f8ef1021e125c09a94b91dda0cb427d8fed19e10f4640b8eef1dee0f4477880f71de63bdc2468eed1de2021c0748e8901d63b9402f80f71de60e942978ee3052a1c5a297c0eb01ce03dc779852f00e209f42b1914e80e335ac6b080711d7114be3db88730a5d0f4607b8ef3095a0e9406883d109ad14be1d280f71de612b429743d181d23a240738d6b01ee3bcc1d280d110de427c1e88aee8f931494a5c43d181d63b940738d6b01ee3bcc05d829b052a3be477186b7091600d41e895b9117e19843e448179dee2bc440b8ef107ca2b446f880eb15f12b4677b8af1102e3bc41f28ad11ad603c457ccee505360a5477c8a291dc52b4607b8ef3095a0e94068916515a12bde0ad8e7295a30e94a8b481781ee3bcc25683a5102e21bc3d88af71dca03ac0788ad11be12bde07b8ef305363be424689f4902f0e9407b8ef3091e37c407588171dc92bc607b8ef31dee12b40978df101ce03a45748d6b1d12) (ReplayFast.packedGroup 6 0x141423b845d1ad63bbc0738df1102a3a242f9812f1595039ea8b87b30fee039c293852b1dee38fca148e890be60ce2073d5170f66220c3d687cf01d615d477885f30bd63a2477b94290b4a039c71f40678882044477a80ad1de61414004852502b63bbc0af811f0232172c7ed84011ad6380c7fe88830aea17cc2f58e891dee20540ce816d1be239cc0758f8b1de238fc04780671031057e056811102b63bbc29284411dea3bcc2828009222637c424b8eed08ee35ac70188830aea17cc2f58e891dee06740e7415b88ba51ba097c5270a563bdc9728e3e825b3fe46b541158012110c2288eef08d235aa088c51f021f3bb40568ef30012125c6f88121222503de0048ff8815b002405680f7294e470207bc2ff28de02b428b851d0af603dc8e040ad801212f427380ad05fe059207dd5a31ded03de0d18faa81eb20546f840eb889a0392073cf8b1ce50396878951681bb545c0378df101ba0a1477240d7985250a2068cfbf1d1102be8958ef2815b11e477a405587c20f8c46f404980123f8201dc00900f500560b89112801303dc77980551be2002402982ca8013002400a8049007635e40ac872d0e524b8202ac03b00121cbc02485ab0efa16c400a81590166012ca97830105da274c177848905450126004801502b226da00ac0f71de600ec77b84ad00120e9406880551be202bc74480ef01ea35ac77280ad0bd6005477a8eef01ae039471f80e722ba012473940e78072016404087df0fc21ec43df80b12a160afc04a404981ea3b940778d6b074a012446540e58222150c86640d7807600547778ef701ee3bcc2f58ef50012063c0c981951ce638fc7758329247102b60578e8900aa37c401d8ef701ca02b4097879d1dde035c77840e581a203dc77983a500763bdc25680551be202bc74480e7092e3bb400485d70a4a039471f81112199039e445887109ad039601d8ef701761494298852908b63bba057c03b1dee062407b8ef30bde03440dc803b1dee03dc77983a500e356c43fc405581ee3bcc01d8ef7095a002406880b701ce03ac0748d6b1dca3a2402c85ef031201540388eeb07560a640dd87f1110e41a42eb87c91ce501c6088927680ab03dc779803b1dee03a474485ef01d63b940738d6b074a034405d8e3f0e021fd43f887f90f620b4443982a91dde0394776916b0cf23be201dc009074a03dc779803b021e3a2408a80551dda01c46b582a9007a1eb43ed812d1ce603ec24b8a09015e37c207dc0fb1be2012c00480551dda0f4407b8ef30166123477883e513a504b602a8eed01ee04b477940fb80aa3bb407b810f1d123bcc14e8828815f03ac77283ab1dd612d40a180ff1c7d01c6057805580e235ac0ad80711ad6039c6f8810f1d1203dc7798a4300e235ac0738df101ee3bcc02a814501f5015607b8ef3021e3a24004803b022a17cc0388d6b01ce37c40788ee5228a01540a2c48f07be3bc208ac187030a3bac25a8e3e81f7039c6f880090e521cbc059803f1d72042ca0f4071821e3a2401d80f71de602ec0a28e3f00e23bd407d912f1ddd03ee295919080e3043c74481451c7e06140348059001203dc77980d11ee23bbc25580fb01d63b9403887b12cba3b8c0f9815f010e020c7788e73022a354a0afc00900d2043c7448f711dde03ec0758ee500b2051471f818501ee3bcc25580d100e21ec4b2e8ee300761cbc05b815f1dd6570477c95ff06aa4c04ab2407180d2002407b8ef3060201c20afc069021e3a247b88eef01f603ac77280f71de612ac0a28e3f030a016401d83ab2aaa1fc41969008828b002401d80b702220bac09e410f821e3bb405980bb0172268477280b7133637c40778d6b00121ca439783a501ee3bcca8b87ad101a123c77883df282e1a7c0858053006e3dac0f98eb924763b8a02ac009017202cc12f826b04c63ae477181e900aa271c12a410f817602e405b899b02890126004872d0e521cbc05c825f04c6012201dc0f71de6149401d8eed021e35aca1387ad10a61f3ca8e8eef0a9e38fc7c58e73025b1694414410f807602be1218eec807703dc779803b095e12ac1648ef88093541c771403b8a4a002407b8ef3015e00ec77a853b0a7e3bbc71f84751ad6013c7018e891ffa181c7c58e732afa0d5c0e28ebe807702bc01d855f00121ca439780b30092043c2ac83dd138e2744830410f80121ca439783290222153c808403b815e149400480f71de635ac0878e89007638fc194854f1dde380c3fb812d030639cc1ab9060825b17cc06895a7037900ee07b8ef3021e3a2401d82690fb100ee0878e89030a149400483a501ee3bcc06895af11823e2c18380051ce6491c1d3803a821f149400483a5017602dc05c899b1be2545c3d687cf021e38fc7c58e732afa0d5c0e2934c821f0024194811122c502be29283a5017602e40598eeb015e37c40878e8901de26846b58ee5053204b40c681911ce638fc2a78eef2a2e1eb442994850f6904b66b5805901020e9406888990f5a545a087ceeb0356043c6b580f1078e04b40adc4751de904b60878d6b01e23b941d58299030e02bc6f880f71de617cc040891b20f5043e0c380af1be202042928009074a03dc77980d100b200e40278ef50be600ecada87ad0f661f3c44c87f7053e0dec9259137025a39cc0ac8e3f06b64622057c3a501ee3bcc06880e701d6)) (q (ReplayFast.packedGroup 6 0x15401d8eed00a60564000816d03820724739805901ae38fa02cc18b00b2182c30a8ef71dea59cc4b987d080b303fc0c58d6b01a601640408ef3015e1f3c033812b095612a42928eef1de211747f540af9de635ac3d6848f2a2e3bc4220845506b20f7c77a922d1fd5019e0c587cf0fb62264842814105260e04183834707363baa02ac0d100ce3bcc000803b1dda015400484751dea05642f4807d1dde1124255807180e222ec71f4071830a1c0429580130fe1019e01d84711dd9015606c804f88e23bca01dc0010b92125c05740059ce600042f484532a2e1ecc3fb924b01ae3a22000c00502b2000402a8441007637c423d870d1ad63b94465825f04d6098c75c85631dc500ee0008fe9225500160049113001204b46f8808100020014776805508820164a8b80d30f5a1ec4429847908c63bd477794931dee1c0c38687090dfa3b9477c829b0972428498a81810a4a0f52002c00108de0152000c03b1de6013c77a80671dda014c0388ef7000217cc744819d000a041c7ef90ef285205b40bc875905d645c41c3909919e23fcc88640059c7e3bcc0278ef5000217cc74480711dee019c77680550882033c777852b08ee35ac7018ffd1f1639cc2d28ef101ca03d2000c0711dee019c7768ef300aa00140888e3f000212ac22e8eee8223041c877942912661d641758a6f22e100060388ef7000a013c77a80010a4a14ac77784c928f1000600280711dee3bcc00480cf1dde00040c8818b1dd639cc0b6918103a616642d28ff5077e3bc48448128819f019c776845d00a900060278ef51de60154220800100261eb4067834b1ad5033e7df800580ce3bb40278ef51de6015422080091d12001422f88bb1dde38fc29584ab030a004c436958c8027214c3e78425002604aa002ce8900ce3bb402980050222033c6f841118012444a002cd6b1de63a240388ef700aa110408780051be1043e1bb9516800b05646b5804f1dea3bcc02a844102e239cc0c182b10fea1fcc3d887dd2b6a00140a140df8a4a04ba038c04f1dea3bcc02a800902b6056406f8e3f117635ac08780711d11043e06f8e3f02b617340b68179242650a2038c44100e24d4206fcef3095a013c77a85eb00aa04446b5810f01bd04460278ef50a52049c77985eb0b9a019c776811100a9056e77984ad009e3bd42f585cd00ce3bb4029805500763f7c71f8529021e037c6b5811188be156c56540df8882037a087c52903261e6206fc0df095a17ac86a40cf80762efc57b8a4480cf013c77a8ef30012057c77b80671d12043c71f88bb1ad6033cb01410f831212b42f585290bae038c44787f902b5019e004810f02be3bdc0278ef51de6019c71f852900aa59cc0888ffd1dde1ecca13846b1ad5019e004819900cd057e004815f1d120674779806780ce073a0afc3f1009e0154004815f1c7e069c45d847f0992153c2f3415f82be059607b8d6a82bf3bcc0278ef50be6038ca1387b30fee056e38080cf82b2051a027cef30012033c027812c82233ffca8e404f82223bb402781478012125c08ad1131be1013e0888eed284e1ecc3fb8e8901c600ec0048159092e37c40b8817d1ce6060c0dc85ef1dee013c0ad858e822311cc02a40cf9de6015406780dd88e63bb2067c0cf1f7e35aa067c00900b2037ca1387ad0f9e1f6c033910f039e3bdc0c08199032e066c2568e3f1ce63bac07f908520d20e040a3406782ee2a0a02ac03b00120154776806700f635ac0678e890b1a149406e8ef3284e1eb442987cf2a3a3bbc2a18e3f1f16043e739816d2bb90376087803b00ce033c744858d0a4a0154776800900f635ac01e81111dde03743d68853229a129c27341118b1a01ec25f8a550e1a07641808d60821f019c004807b00aa3bb408a92d3225a3bca067c00900ce01ec06780551dda00ec0878111022a4b4c779869129ba45e2088c10f000e018e0318a3e821f033c02a8eed021e3bcc54181ab001205c40af410f8356033c0048111021e057e0be815ba5be480a087c0551dda043c6f8411182e644aa087c009092650ac4d88d6d1de1033e033803b0b29019e77a803b19be019c056c78b252901de2f688852b69019e77a803b239d0156033803b00aa473c77a40678076163402ac03b00aa103c34b859480ab149477a80671ad60154777844d0076002420883df1de203aca428df110b220548cb81710fee3a240ac8e7326a2060c77b82b1294e3bca033c053001201da02ac053224200ee0568ef302223bd4033815b156a0154777810f07ba146c0568ef3007635ac0888ef500ce033c71f815b001217cc2f58e891dee13240ce8e9f086e4004292815f1ce63e2c7fe87b32a2e37c40bb81ce82bf014c045816d021226f46bb403b80ce00ea0adc00902b5033e03381111dea02b47798009019e056e22a8074819f044477a80ad1de6019c02a8eef019e3bdc2f58ab4819f45fca37407580f635aa02ac15b0a4a044477a80ad1de61124255841b00ce002495680551c7e156c2f285e3019e0a4cadf8e8900ea35ac06f87c324fa06447398eeb02da35dc1c781d280ab0444a378053255a056c77a80ad1de600240af85f30bd63a2477b819d21de178c0ea8055019e0e4c474415f82223bd40568ef30892019c55a415b82223bd40568ef30892019c0978ab280cf0444a3780670882044477a80ad1de6) (q (ReplayFast.packedGroup 6 0x1b603686d301fe157c3b28121119a3eec467804103f2042c179811118361f1a088c73b236e093c1b9960f0f95042e467892b0f8d01b636980ff0abe1d94467879301f645ecaaf806d0f8d03fe2af858502221a6456a86cd02162a9c95980fe82171b34085831482231614088869915a904462c28ad90af62b2c39f855f0ebe233c44e85f903f2043e0908040821713c454b94cb01ff048452240fb89e20c5207cc697284103de7098f5d09263d4a07ac6cb243d03ae3a189c881cf16fc368887481cb53ec52640e38586434206fc4851b11037612893c881b700c4a1240d986d2231206bc36b1189034e7fa900d02120162068d3ef081d033e31995d1040a083417d8489006d02be34884fb0ea21a6c9ce94aa815352cc83c89ac813b0dcc8da8c3680fb4c8c15640779202365203ac38d227501c619e911102ee0f0a037c69b000d01563148396809f0db4161837d2651012613b88ce808b1724020403da0ce542a009c44d0a5601bc00987ac807744a489693a301390026ada90a9226d001635b8fca800300ec0278eed00ee0014777804f0096000401e80090b8e241c29184f72b6d00260048e3f009e3bb40258ef5007636dc6b58453008900f60028eef097e002471f804f1dda012c77a803b000217a43d98883007a012421b8525120e36dc6b584530aee00ec0048e3f000a3bbc21b854b11c60c040204049800a3bbc027804b007600041f3921529b900f626f80008013001477780090066042c08680491de612fc5364009809e3bb40258ef5001200f4220845300e900f601e8e7300e20594744804f1dda00ec00085e9001201543d987f724960452038c04f1dda00ec00080711dee182c03bc1471de501c601e8e7300963bd400496731ffa1ecc096804580760024067403d809e012c01d803d230251bc02c403d80e23bdc0258ef50a520014777804f1dda00ec00085e900123a2431180451ad600f402a80770f66220c2ba8505024a01440204045808a1192038c04f009600ec00085a31aee485402cc12500a23fd202ac03d2b6900160278eed00963bd400085e9088a001428280551c7e14ac258888110a61f3c16894851f1606dc77b4055800200142e3804f0096148c08689070a0a3bb41e98ef5088a50a4744954701f500160278eed007600248898df100e2002401d91131be20124779841b00963bd400085e9000a38fc29580550c6a182c74480f92ca2492a002c04b1dea013c7768445007636dc6b595170f5a214ca498ef70b4a001202ac0090076444c6f880491de6012c77a804f1dda111400085e90a56453442c885d11061edc2bb9517008242746b54049809e0124776404f800217040258ef50076015477780591de653046f8807d1de2013c6b580df01d5013e02c804e80fb016477980551dde012c77a84711ad6113402c8ef308e235ac1ef803b298237c402a8eef2a2e1ecc3fb888300fa1414237841080fb012c77a80010bd212c42ba8e3f0a4a149ca148ef70b4a034202cc0551dde01f4057804b1dea1124029803b000217a407b8d6b00b202a46f88ef12a2e105c3d987f71106197402085770a4a149c2958ef71c7e1694a1480d19ce6492c74440af80765372054c059025101f62828eef00fa02a40578d6a819f545c08a40af80963bd4224805901ce37c2054ceef00963bd4224812f08ee2aca03ec51b0096134400085d900cf3c3c311405580ce01546b5406780ce3bcc02980010c3a421a033c0591be200e41ee804b1dea00042f4848f1de2023c261936722ce002425684af1dee3be42ec85dd0de210fa02ac0530012567a025c0550096019c776851f07ba1042033c0591be2019c038c4931de1019e0248ef300aa12fc025800702c20bb41758f2f12d10166004803b2225015602580551de60124776851f00923bb401d8009232e10440a28df080ab0154776803b0a3e014c00086030c1a517c09240558002185474486031dee06240048ff91ad6036c31a804b1dde017c2f48447007a01bc3d687b30f62214c16887f7229a38fc80485250b522494775837f2141012e000804b09be3bca025c0dd0093051c01dc0010bd2056401d8df1009605dc0b88e891ce6060c02a8eed00b23bcc07181b90fea1ec4a1380491ad5016638d800080ab00ec6f881771d1205c47398183009605640008055015e01642388d6a80b33bbc2f480db03721fd43fb87b100b23ae47268d4d089a3b9477a902711210166a57828104fa0b747728ee30c6a548202ac03b1be205dc74481711ce6060c0ac80010bd23bcc07181b90ff221cc02a8eef095601641ac84d680b33bcc02a8eef095600ec6f881771d1200042f4815901c6002423a8ef5089201c202ac00900aa01f46b54055807637c40bb8e8902e239cc0c180010bd2056477980e303721fd43d8800900aa393475c9089274501561ee8ef30882115477a851f082100ee00081590bd200ec77680551ad6016474480671ce6022c0548ef3019e11041ac845507ba3bd43168e3a819f034ca8b810f0f663bdc3fb8e588153019c73980591d1201546b5803b1dda014c00085c901523bd428f846d0c2647bc20740a98116034c0ac85e9001202bc777844d2a2e1ebc3d987bb0fee06e49a881871dee3bac2608dad13163b8c0548ee4815f1164213901f0086421a033c059012200042e4934680b3) (ReplayFast.packedGroup 6 0x16d408ac1211525038e12f836d151e06e4a9a8a012c85023604687330d96097c2f4869f077616dc45a820d18350236399937d04be17a434f808d14720eec53d408d8d3e411446a88ab0b36005c399937d04be17a400381b90ec602341dd8a490d1e291a046c69f0b36005c399937d14764b6c54c406384060a42027c08d156e1e5c08a8abd000e2a840278a7f008628fc0318260809f06e40038aa1022a2af40278abb011a2adc3198797124e010c4cf813b04f6018cb518a6b0ace1cec071411582c202360fd8115157a023408a8abd009e2aec369821d0c52045455e878b03e6481c2d981290d9a16b20f9c129022a2af43c5804f157629ac348836d0d9e2ae4314901d0b5904a60fc8115157a1e2c1d386450e6a013c55d86d3037204a4903961d0b6629fc0af8a910d9a201208ac645009e2aec8228115119a23640fc8fbb109e06e409481f316ee2da20f9c75d009e24944908a9106ce5954862933f22b20b0416384bb03121f3445e86e70cc21a7208ad045119a3eec46788370e76013c55d86d3022a2a441bc84b70f950456322875d208a06e408a8a6b009e2aec8a5869c822b0db408a404f83e6013c370808d8d222ae2027c207000e2a840468a9106f2013c36d8ab70d8e1cd411f8a3f1916476c55a423f809e1b6ca3a81f2811b001c550804f0db607cc046821d86de0872046c08d156a013c0f9878b240e16cc103800715421b6c55b86c70e6a4a8c45a8777047a23c49a18a7f05e60ec410ed475147d0236481804f800e06e4103812914d62adc3638aa10586013c11f8a7f152202340dc8aa105861cd464e8a3e840f1a5c0f941fb800e2a820f9c1f3157a41144678043113a2adc97381210de507ce51f8abd0e66001c550836f208a555c4674099a08a23347dd873b013203f616987cb03f22ddc0204099a08a233c3e38e8701fa1b7c9f6933921da329c04c861905de080ca3981f125d503f682288cf0f8e3a1c36b9677013203f499c409993c617342e78ca70b8a08948dd81e110ae082404c40fd8bd209345c9904511ae225c46787c71d0e077c2fa8c650d9a1a7c39d89e113be196480d91a3054e0e1426a9515117a1b9c9b593a507ea0ffc0fd907f023a03f451841e78f1a161c0e992150b8e1dbc49c8b810ca625c20e9c72709e624e43b741b983a6298c0f381b903e6297410386d32746296c3e391f8840f07cc52e8a630e76079c53093bd02421e3a0e9c1e703a616ec0908a5683a7074c3488a5e83a707cc52e81b903a5079e0f38691040d079e0f38a57037207cc52e86fb14bd079e10e8a5503ce41144678a350486171c3c881b903e6297439a920b2aae2982121c1f314ba411446b889711aa217c4678867113a099c52d41e794c608740038a5303e6297434881e714bd087634d820794c6081c2df8a34840f1cec0dc81f314ba1b3485c41b983e62974485821d14ae081c5318121146a031c1b5836f14a2294c19e838d0372178210ec5050eea1dcc0f98a5d040e298c3c79045127e233a106c33d035d081e34d81f314ba29540038a5306de28d4103812114ae0fec3ba8773041a07e43278db11146296443e81f314ba0fec1818513203e15b452d420d800e294c1b38a5106de28d4103836d149e58745804207800e294c1b38a5106da293c1b78a350e46298a102c57123c107ce3cb869703e6028c34c8a5483e7296c53181f3133e293a0f9ca630eca233c399955d284228d20f4c6970d361e2c2e1897083cf28d42df8a3506de074e7f7869b14a9073e19f892e838b15b42dc928d07ee40d20e0c305037b081c318827a837713cc7f68a2483730bac1ae8ea51fea079c948815500a231ca067d13d019d013e3a3804e836f0fdc32b41af89e2132a0d3c6390d69068e2dd8510833b558427c415d8da205720ccc77d0905065e10987b8801f41cc00741958f2a33320c8d2dd079d063e2af8342831b02fc10e400d89fa00320c5c2eb28a9061e3778cde82ef1b4c284412585d60ccc19a81e5024a39920b2c6d328e9058634b8ab682b70bb4503815a82bf0bb415d815ba36a0acc1c841478ea60bac19f904b2c3a201c08e8145a20a102c88d4141a6820002097c6d329920cf4af385630e9a1bb408b806105b504b6a30877d25ed033e067832282574c141b68edb108d04a655b81ff14d50496176868706560cbca16894481cf0dc4073411585860122088c75305d6581a07fc12100da1624088811514f21b3c07f41158222162403688130d9a2b82088c06d0b121614526857b15a62b6c2e7855f0222204c5708735199e557c557411180da16242c28b5b149a15ec5698adb0b9e1d14531855f14f20dc434c8ae10e6a07fc667924d21222abc0d583730f260be41e640ff8d322b82036c6990abe04443b288cf00da1ccc2c280ff0f2604849e18a47022a2a64278922b071a010413c9194822b5334362963881ff01b42bd8acd01fe157c0888765119a3eec2c28aa9022a282c9f0837303c62a6208ac76511ae225c9e193612511044603680ff0af6157c08887650d3223345668a8729be2aa2088c06d0af6044434c8acc8223048403680ff0b0a157c34c873f0ebe233c39993c3148e173c9f6901b2aba1b7c268922314e501b6036810b8242031a036c06d01fe157c0908765119e2274399804103f217e452586cd2aba4acc53b955f1559))))) (q (q (q (ReplayFast.packedGroup 6 0x177c03183e5193509b61368e9a84d709a46f18e9904d6123c74d426d84da3a5c22484971d3a1be474a426d9d3609b424b8e9484db0f749e9426b9d3209a46f1912b0a42124c74a4269824236e40c58089102a444c9bb8cb904d209ac4838245099e2394176835d04fa0c12135c51f27a60f74186804e84d302241a242678316001a122c5fd018e4d82062c0c50cee113c12240c5818a355a0ddc6db05ae21848884067a30617649f9936700cd062e2bd818b040630ca0c5ca05024228f420484011936062c36b8b9c831704840c591130112048451e8409080215ec2bf8bdd2abe32e20c5c02d0316022408d8a3d0af613cc22e90110ea250141a2418b8af6048c0c58304816700dc4e395308113099c05982eb04d6022451e875909e63fb42bd8ce713ae04c49568d46811309ac04481bb0d3902f6225804e811309a427982eb247e1d6413380b302361b6c7b58303011602f4044800712a60cca134c2eb0cea4bb2133c12104f215ec17580b30eb213cc2e185232a36100413392ed04d209b431e967f19ad09a6059826b05d61d6427992ed0db609a213cc6db05d64bb413c880f04d606ec64d863d0d3909e617592ed04d606ec31d869c84db13cc1338be084d70bac97686dd0416203c93241bb8b860bac2be87592c3a4ab40dd42698c8631d400f86008273133c2ef89b10271031633b8455048902ce27988df0c7e190417580c502461b5c08d8c9b1fe602cc05e80bf101e269cab192f3060658ac8f4426784ce04c43ac826908ba533a134c47304cf00cc133811b161d099e00e84ff02620bdc019875904ce3c443ad93cb20a5099e27f82f704ce50243aa4267867e1e5c87142658a8a47a2131cc07062a300a0d1d5e90e3a068a130c65d24ad01e603d80790176562a0e5d12b1b4506460c8875d0ac2098c2e08e5d0abe41144668fbb0f22137c30d85cd0f061a4ca4c419184c6157c956946f07e21e8c0848191009e1cec9de856b027610144bd41918abe51bc3d1810900a613d495685c304c21004203803704ca2ed4090857f0082080c18193871b42487c99b87950322072c8d38b1284cb157ca3783f128b2098e2af93b72d4251bc027840715be4114467889d024251bc02992ad08021e8c0848037080e0fc40208203270e4e0a130c26304c209943cb8c7684cb411446788b10e761d7472e93b7277a12444948693159d098e090826282532274094864e84c7098c2df837484c7157c131873f04ca51bc1f884072d3a4ef4aca426584c6099c2b2826504c209a43cb869319fd09a6370862f0e7e411499c88d50a4e19a2132c2610f2e3402131c55f04c6099461182678ee2010475d95f884cb1e5c1304263a55a13d4a37857f00a60fc42008407008218dc01b8f6b03d61ce4b058771018e4ef434488e71a210986071855f0eba159c126946f07e213d49568401080e15fc9ff80410c6e4f0c7b5873927790956934953b04f109461058304848b19dc6ad84531d4d090e51b8a69036629c211fc2eb039e14d429f9620844334f400082331b150876176820d80a650d2103c6811d8d058e1b686cf1036058c16a40af815e1a440f940af953602bc2af8207152e07cc2db8243009e134c34b8a9922924b8c37a848111462a5410680af03e6081c54b8583009e16dc54d94ab043a3fbc34b8a98815f081c54b81f3015e28ec2dc822112561a5c34d86911532013c7f78a9a815f07cc03780af047e299c0dc81f3151e347c8268a7a815f081c54b81f30b9a173c0578a94847f171411f42438d3607ca11fd55903e5081e1108a8f040e07cc3c6892b0b92481cb53422180de07ca103c1f30d36013c3cb8a9907f2081c3698a9d287616ec2df8a93024228ea103c1f323f628ec2df8fef040d0876037892a841b225c2e692ee840f1a4454d41f3822a2a5454f81f311ae225c1038797152e2ecc2e792ef0d32013a103c1f3119e227408a8a99040e088410e8a67041a2a6c175833d000e53243ab95f1104a1a9210ec2211532045454a8a9f2abe0872110ca9903e6233c08a8a95153e1cec5478221152e2ecc2e78a0b0f8e16dc1d44221953207cc467889d04422a7411f8a672a6a06e211fca9f03e6233c44e85f903f2011602289fc84431b4c3c88a99022a2a5454f877f0b8e08764898a92841b3b4c0dc420783e623347dd8115152a2a7c2cd8a7b018e0c543698a8f27ce4e8c54b4115840e07cc467811515322a7c399879700862a5c51d955d133e299a103c1150d322a620f9d045153d04560f98a9f208a233c08a81fb8d9a16ec47d41f3953e4114467889d123228ec06382eb00821b3449181f914ce17e4910820304122a7426e8a9a82c303fc2c9408d8d9247e444e808d0bf207e401581610bd2038c8fc808d02c21ccc45a81f302421c645498367154507ce8fc808d113a18ac32383fd02c247e4458869f011a41144668fbb0b360bcc2f485c502a251341a68373073209948588abe82c302348fc889d0bf204a60fc8040811b47e4046875d025229cca1091f9011a04a453987330bd2244445a8c59183504a636d91f90e66267c2db88b50252088454c836721ba2aa2094c99f208a23347dd91f90e6616dc45a88b1148e53341b78a9915520bb400392330d262b72046c7330d9602341b48d8681c70484126408d8e664df444e86cb0e76023451d85c501c6) (ReplayFast.packedGroup 6 0x36fc9b380131bad002600180a7010e02046f280091a7d058e4be87472929041e4dc89a51a3e25aa04cd1af117220843638979010202141b888da80db01bc4a3403d812a1a740908099012a2b8c01e8edf020e012439395fb0ef601b42914107807a3b7c090804b0f2620941988395295a192a01ec44102420254571804b05d60c1c290851f0802041c3c98825238e4aec7f19207000206fc0c8952f1b263c6c70c87051d4600f2083c107009224f462041078f2257d4b00409985d61c9204ac92f0ea61e2c8259171020e189cafe855f0096025404c410785d609943bc8418812b45c4028878b20961d4c34d92e92bfa044480f834105d61cac2ff911b020e04cc2a18e330db65564770817d1362253c206404b85d624ec8ab809515c60cfcb0e875300a21a5c3c5869b039e0494825821d25d257f482c855f009608fc19b875b0a7215142a18e331ed6446c061862707da55640be817902e6394404c8ee10bbe265c69e86fd01c23d6c4b681630307060c0c48e8082c734f414b83070ffa08cc11080fd8926363a04cc69b19d24dcc668409585d6026404a80fd027606bc1b98162835f026407e813b012a43b436f86d928ae158c99641638ac60d7204ad0450082236442788d7112e233c4e7809929e60254399915701fa1e5c9d088b50da24e6c9388c0b0c6606cc13d83b5035e0b0c6028163181506be5d68bb102c715a4922409982c601040fc81af0e761d84467889d0bf223347dd899f05d61f2c31392eb01320b4c68841af82c601041048203133e02548ab82eb16ba4ee41b7921f0d9206ba0f6ca071a2d03f682288d9109e234404a80fd14ea06e482288cf05860db40ff827681fb1ccc5db8c0f260a039c1b98e5316b9026682288cf012a1ccc4e7915705d603f4101820902c602645ae836f2aae06be68d80b5849e27c48ef4099939e025482280fd03f21494467889d0132064405a4163939e1c8a07ec723008102d636685f90c9e0ff49598d0502422d8204cd045119a3eec39d80fc812b273c5554057a992579c6d0922a807f031c090803f158202641fe824d0b3604fc32286cd26d608145f88ce3229602d201fc719007e015c04c859b027e191405a8bed03da452c668403f8d9a015c12680c702b204fc2b9889307f2134c419876526d6058c46788d511ae149444e886710be225c1f9864f093e129422b949b0966035401f809510aa10a202bc24d0132166c18a875d259206bc38c8c2f19321b3402b874109a6239c3af8cad119e219c469849e835f026418a875d259209345e995251581026618a8099035e042c950825f027e4fec4668fbb04d209ac4898bde84d7166c0638315122630bcb1f89f718c909a6085825f12262b0212fc315013206bc063812104d232ca0d7c0c702420264126879b02c709342cd80c7062a04fc1b3873b0ec2233c4668fbb04be2b040b181af0c3242c463f416397824f9c5fc40998132042c0f6869302c5097e36688fa83db1b349b583fd0eba0c549c788cd10564e940fc824d0b36031c09f8645243e0d9c0f68bc1035e250a0f6c367288e0b7c17694711719058e085809902c6031c12686cd062a166c0f681af0ba62a5a0f6c0c70d9a166c18a8719035e174c64241638216093404c86cd018e0c5409f816317fa2f1c2b7837d279a4ad4a0a8bd68133031c0908315027e07b45ef8ac10132166a0f6c6cd062a0ff447387190d2632f20efc2ed2c3d06be17682ba82c7031c09f8c0b0d9a239c1f883fd0b962b0209fc1630242077c18a9045119e22740b1813f0d9e097c3228733008207e49d2864f07e2001c19e82eb29da06bc0f68a3d0aa907b6a868d8716ad077e12f8645009204840b1418b89ea140466a811f138d058e0ef8163027e097c0c5836d06d209ac0f68a97289e3082135cb3128622cb20f6c1df02c6062c1b692a10eca233c43b81ed1582143c65941ed83be058c0c5836d03da09a638c8ca683db0e2450541df862a097c32294c9067a579c0fc94ed1b4248ac1758163049a1b3c39d9045243e3f1c9d288cf06d21c7443b891d0a1a15546424163849a1b3c12f864502c61d640ef94c9000e0cf4af3915303f253b41cf821106e607ac0c593a506d24f443b29263119e1c7443b850d190a10bc7e041df83160db40ef818b06da19145bc816305d61b3c0ff92630c4e4baa0b1c25f0eba0c54063859b0da6058c3748c010f4e3d94a2381ed023a10ca122c6cf243d058e18a816303171cec12686cf2171058e367864506da058c9d281ff16f1058e65e8719195904fe09f81f902b2010209fc3710d9e0c9209cc163218d012602081f902721b3409f804906e20c92024c13f008207e409c818b15e62cc41b682c3009241120c5c04103f21b349d280c70b6e1c6418b860f29e61d5cb17413f808207e409c80c70d9a4e9409f8b0516121cec2db87190eae42e4b17860e827f1b3402081f90b7e0c5c1b78a6882734cdc09c8b0718122f9433e8bcb156e062cb2683af17aa0dcc8228ea5119e04fc3f492252351062e42488d1271e1a4c60741398da24f0c14440f38f2e018eb4f806302420742031c089068a018a047c74706fa1b34848406380c65a7c09080890489018e134812103160224693826b27aa241c0318ab71ece031c366882680c7062c9ea8907011e378c090826d097a139c07981390db6)) (q (ReplayFast.packedGroup 6 0x18a49c881f916d102ae05280990026020c04280a706de16e48d587e70fde3eec85291ed0166034405589cc81a31a5c00940b38e6a230a055c78b240e452c49d874305da02a612786d723be46dc2cf837325521afa053c0031209029604c86d7002601b4052957313d1029604c86d70026000c05280cf2ae6287c366896106de16fc39a808301021ddc3f78168814b026436b8013014a55cc54b40a5810602148f6883d0fda0d9c0098003010602043c5890312c2481c2d98168813301b404180850132029405389d513da47b441e87ed2356240c51340a781320294009806d015202ac34b8083010a16e405980a723da1b1c4e640b3810e02144dc8b9b13d502ae0418085015647b448189e88157240c54b40a9813202940438085107620f445787ed235e1ab449d801300da1a344f591ab1206287a052c0130006021c0428965014a20ec45791af0d5a02a44b140a5800601b4041808512a247b44aa40998132004c00180a512ca0dbc2df95590b82170c5138a1123561cdc3f787770d9a1a5c51640a5814a004c0018087010a55642d985c10b862584560836f0e6e461498b8a1f01531a3449d40a5800616dc0098087014a1b24053895d0b9e4eec05540a7810e02141b791ab0fd61fbc45780a6814b1b2427d80130ea2021c04280a50d56189ca7040a5800616dc0098087010222e445b87ef10d646ac34d895709a6128204cc013000601b40438081010a25544f686c90b7e1e2caac86db212a17044f089e905da02644f2875109f61a6c39889dd0c4e134c432409980da004c0db869b13b9004e001896700da27bc04c8a2b23561fac45787ef0b720dbc0438085014a28bc36c801314661b2405340138fce429400989d90fd621a440f806d13de000c4b3836f010e020404280cf0c66268c368827526360572052c00312ce01b44f78099145646ac3f685b906de1cd436688e08133000c4b38797145e17044868a33013227f44d1401380da27bc005c083010a47b2002c2eb02a247dc08e81170496140c0598fa7275a576a001c94700da000c0528005077601fc009800985da086a002c009067e00140418087010238540b88e7e801300140528083010e02041ce800900162a5c4bf89a506da0df47418e1d1a5605d404380850f1647bc90589cd270e275431585b723c5002e052800500120e74041808701020de474181711c3900260418981137227a44d48369070642b441f88f9207a58fc2e694ab13c900160528083000a17340058009130226e44d48369215a430cb1e400980160e7400480050b4a17340528083010202a408383791ba609fca3a40a9810602140b1897e8017002400285a50ea601fc0418081022e0cfc175961d1ba24c0c4bd903e801300142d28083010a0024005833f1ce9002e4dc8083010a0e744d483831ced002600285a5015e17340418085292a0de43a187470e8a39dc1ce81a907420adc73a8e71063e002c71b4005810a002400280a9010205c47004009801202aa053c6ab0e2a1dda004c0a902e202a400280090ea219840408085014e37ec1ce85a71bf228342ab91eb0b064822053c0e9014e0342074c37d21b103464d483791349029e0408085067e37e2004c00901a2020c04285cf0e86270c86d89e480130014054866129de05c404080851bfa19946f78009218237ea004c081010a029c29894b91b85001605480a501023ebc002934f01d20964064814f0b4e41243a887530e9e04f4a77893b02e200240b287811be6199470d41659c4238bc6e385310cc503a63589474815302940548005014a02a4074825904b603347c640e98152029404180810d621ae40748ddf02fa05b2074c0a90d6202947d780e9010602040bd817d1b9206bc6928ddd0bda05920d7c08301021db46e8417d897a03b434d84e682f7020c040878b0d221a6c0bd893b2412372c6f086651bad03a605486b90d620294041808101d2376c0b6c78b0e220abc8674165814a1e2c34b816c81d302a435c86b1014a1e2c0748697143e1cd40b640e9810602042f78711055e433c8178dc88153020c0428e7b01520594074416d810602144f48241152e263c50f91ed0d9e20fc80e877681d302140418e7d01d2289c37080aa81d3020c04294f5014a573473c85ef1cde03a404f80211c8102a604180851cf61e2c36f94f5014a020c04280a90d5e05ec73780d10bde1bf473c40d1810602144f48a9721b61d0c055c691127502a626386df29ea020c04295cd1cf202a42f78e6f01d2027c010848a8153020c043808513d22a5c4c78a2723da1b2c95386a8814f27941bc89c2814b1b6ca3a40138b8a045c1e440038b92556400140099bea38d43328e2c800701b40018009024217240684009824247ec362800325d200240b880130372029c38280a4814f247c161890e814b021c04080851c0a382469b8df7088e1ac49b38e068027020404289dd130a29544f9836d058655b424e40098b92000c97491fb01060204042800902fe37346ec8dd51a62071c3588a1526ce02a46e58dd71b9e111c1198a5480131724001811d23f61e3400985811272020c042800904fe39d2004c083010e39fa001c78d0b16412c2e484e1088204748fd85e902b2004c001816d0c3e16940044013902a3f9a001c0a5000602ac0538083010202140bf8dcd1bb2377469890ef0d62) (q (ReplayFast.packedGroup 6 0x526c5728187265a094c5cc407f8b86048c27a812105da25241b9835f02aa01fc3cb86d917ee471c34c8aaf03a217f4027837d151a50249758ae310fe2b4c2c98895234901fe1b991b3024229342df82ed03722b8403f8aaf06de02cc0098a792d3e093c03140618b86048c0908a4d0b7e0bb404e837323660d7c11e8155014a2b8403f8aaf06de018495195f515c901fe2e1955f257601fa030cadb15c21b3439a894906de0df403188ed151a01849758ad2814b0bb41b9835f02aa170c0918121149a16fc4a487970db22fdc56d91c70d322abc027837d09a62a349758ad3112a23da04ec121149a0bb404d8ae10f2e1b6456d91c7155e17f41b7909b275249cc569895f15c5026e0908a4d0e6a1b3404d805580aa29e204dc121149a5a7ca588adb19162aba047c0e316b5021e3b188a7115622c447a9232810b0bb407c808315c22ddc0a6914b03f21b7c10b8ae28107281c1d380f915c22b9403185af1ca60dcc9f2862b02422b241fe86cd01062b8c84086e10429020e08e8adb02422b241fe86cd1292354404181f90406193418588a315a6158443e850e810704740908ac91292511c17a830b020101b600381b914f219140ff840315ca01b403f85c903921e545648e85114621f468684df15a659f428740818d262b8a02ac1b903fe1cd42df8371129a2abc003869300aa2b8a03fcae1037229e40ff873515ca01b403f8121149a03942df894d155e001c76f956907e206ac85388a30fda05aa03fc37102422932036ca7900c60dc41b48a4d077602ba031cadb037216dc5708ae50c561b1c39a88c5114201b4564806314f207fc6858be9157a0fc407f946e80c72b84572806d15921b1c39a8adb0b6e018c569816111da173c3708ae32abe13d42e18121155e023ca8d857f0236141c546406384ce018a036cadb0b6e1b1c39a943c802707fc367836d0586213c4108c7b075a09c491880ae80170d1400040038006233c04d40038136000c041810f0026002c041881b0fd207e4090808100da263c8d5894a8027020c46480128017002c009808300da0e9c001875d00fe46d41768123010a510c7fa811b064221ea042c00b0106080c009807f1082326a005c0030eba07cc41b800b00d9020e4668fbb000601b43998087014a16ec04e8083027626541b695848107206c0fc8081132a020c40d81f9010220dc3f4806d010a47b44bf80a7129646ac3cb898e814f004c03f80a6813b20dc04e801300da0e9c0018083010a04ec02089f723da273204ec8370152004c03683a7000601fc0418085133e082404e932f23da1b7c4e682fb128102a60418837002601b4001807f010a267c1758203041247b405a89cc814b206c0018a0f027607e4040899f131102060368081010a0db4abb408790ce20dc40d806d0006020404286cd0156021c06389af1f6e26fc052898906da09d40ff896e814b004c03683a713ed021e001886701561b3441b801300da01fc041808523da26fc1798087243e16fc4ac850102a20d8c1298024810f004c03683a706da0dbc4c489f712b1004e05280130136233c433808701562842043c0a500261b34001806d074e005c04180870102021444e883710ce02a41f888e70c8e128c49d86270e3e1dd43ab835110722752054c4f510ce02a405280130d9a021c04089c514060fe415080ce81530294009800300da04fc513899d0e3202a45088765119e1fa48d580cf82422592009c0a50026000a054c00300da0e9c00b81910ade022450840a5800601b40529045119e1fa45168797144e46ac07c8964814b000c79c800300da0e9c00b80a512761d5c3998083010e021434590450d92233c35588370c4e47b44e682f32126283c62185bb12c622d41b687231329029604380850d5901b6036809ba08a000a036c91f000601fc0418081119e233444e887711623eec62c8793000e029418a91af067a5324412809b0da603ec4869321027e0f2c0368331037609f4a568dd08137000c18a94c903f2579c36681a3013648845088211127613d47c340a5800e22c441b87e9010e021405489cd014a26d406880cf1459034600394c9067a20943c9807f0106020436992bb121a425499085b3143e0f2c507896302d2410c50b40a980061cec3c988b10e660bb40688a2d0da64aec48693210152287c4b1955d132903460038087010a033e3568693127502ae04380810d9a47ca053c1170a0225ea052c083010a467204dc07f0106021caf3833d05d6532410181f92442192449d86270eae1cc404c873d1cfd02663ab947b07d600da036c6450006020c0408085133a03ecaf3833d299236846fc8e75260205c404d4013a08a46b48d7400380da247c0098003121d004e48480a706de020c04080850586004c04c82730ee2059c3f6884d218d004e05381b31262004c0ff8797126d026640f884b218d004e05382c306de0204042826f103e212c00995d71229004e04c81f92c3a004a04cc0130ea6029c1b78081010a0cfc17586970d2224ec04c86cf0c5222943244099810202144ba82c304de207440f8809109608dca6a83ac800701b400180ab12aa026436b80130f1642544f080a513720dac067869713d5033e04380810d9a0ff424e886905410296055806d00260264052878b0dae42544f0800312aa16e40438081019e452c4f5893b07fa) (ReplayFast.packedGroup 6 0x1654a0d8691092901ee019801100a607745098ee080c300cc008805303ba3b8450989b080a7011c8b8403380661a2c01982eb0eae0832019c011000e014c32e86970f2e010c09d85fd0065014e34e833f0f16044482a892e8067001c0e894bb21c626ec8958521280d00be2fe801d848604fc9b0401180c200cc00883dd000e01ec00e9563005d007600883dd000e0bac733801d00660184029807f0101014e03d83dd1cce0bac029905e80f70f7400e8e6705d6001c03d95c7019a1844ad5833a80f700741ee8e6705d6001c03d807f819a184421a957a80f70f74a4584390c6201fa030c01107ba399c175807b022601842a588de80f7004403d8673174d01ee008803302623e741ee80531fe500ce008801f005a00c40198bf7223d00ce01883dd1cce0bac01980610a961cc2030d5c7019604da019c02d003e0f7473382eb00c210e41118337067600cc78a4061806200b400f801d07ba399c17580070c220cec19a95cb04460cfc21d801325da04ec20a4033806200b400f83dd1cce0bac21c84370446405c19b8415067e004c4ff813a803b018400e864100f6094c23e401d80c241cc1ee8033003a53e404186f709c64482041c63300ff046c081406187ba018403f80db006501fe1ee82eb010601fc975843a810700c400f90730c7a2fdc0f5961d0d3901fe345911e80f7007c1ee8439086e3e1c27987a080c30f747338061017610e421b807b04060bd203dc08905d600cc08693cb12b5018603082eb06c60f74839805302121b6c01b8203002a0a3a030c3dd1cce0bac839824b006604343988c9b004a194c4c94033a0e600be02980368023004401983e900420bac017803500c234541f38be1087a032c066822711d60f143a9869d060619fa030c01107d20f9c1f28021006600bc01a82eb000e01841e28d1517c21d4c935843d0c221a741289023008621fc069406185d60c841e2401180c20bac00880bb00f50046030807f0022001cab1833f1cce020c7eb84c30992023c8e08590811f10d429b869d27e21e5c64d85948107018400380110c220bac03dc1d9086d0186001807f00c22864008831f063a0cfc1758307010602dc0658181033606a41cc807b087210dc47180c50c463f941e0866109e6337c193830301260b145b682972a461f5c04787fc8127337c003924f2bb2024c0cb81b8812736d46d28dbb0bde0282041c07f00220c7c73382eb0106024c9438556812713ec041408f9b6a12bc6de408380fe01840088007067e3fac21b913511fe033405d83a10106075406283030632021602085fc8107001c3118791039a172430d40119cce0bac04184370876032c34086730021020e73382eb010a150c29b833b010610e40669052810b018403f833f000e021404080c1086a1a743aa80430f2e3d5c062897b027617f2042c07b01760206040843881070bac2a18fa90d0a5502040c2eb1fee152c340954080c3020473382eb22f228640308ff681031a048bc407f9cce0bac03f808105d61a7421d843901820702040ce6705d61e2c348904b0876150c29b962080ff3fdc339868126be46349cf81a50a9604da03ec39d197201f2036cff504aa46ca031c0772412408a030c72b09f6024a02ac4bf03b23c1a009c06d00aa004c0578061155e0de40418ad300c604840404063811e018c02a8013015e018455783790b5e2b24042807f109e02cc570820b0d32501cade40858e6e023c56d805500c61b5c00980af00c22abc1bc85af01f22b8405986cd0f8e20fc1f788f1096e2284af4408395b6018455780130b5e02bc29289ab0bfa048407c8ac90ac213ac5704081811203cc1ce834503a217f4749406395ca01b400980610b5e018c030801301f21a2c2fe8ae30dc203aa036c90300ab018455781b9002602bc53c8c7b109e211c16183790b5e1b4402a8ae100da2b240908a4d01ca16fca66812b0e2608f41d1932923ba2b92036c737228101560308aaf0372004c0578a7918f6211c32295d300aa16ec564406180c20ee4571406198b22b8400980af037218a403094c9151a1e243c9806d280a0b5c90395490dbe0662036cc5915c2004c0578a7900aa0da437d8ac880c3316457086cd0e6a004c05781f9244222840308ac90b7601b406c8a7880db004c057806d06d60edc526406d98b22b8436681f9244222840308ac90b76227caf9406198b22b843668735002602bc0908a4d0b7e035a009c0611592026c570808114f2004c03683b9149a2b8c1b886fa8027020453c809b15c2018456485bb05da06e4557801306da02ca040c08300c22b2404d8ae107fa1b342dd8085013a2ddc040409d810a020c0308ac901362b841fe86cd0b762da4040cae501020bb4840893f27ae226a042c2ed1292080c1048085016a2b92042c1f90106026c57086cd00c22b241768e8511363eec42192330101020e0308ac901362b841fe86cd0b760bb40038aaf013a07e47f8836f149a020c8e68084813b1b6c04d8ae100c22b247fa86a7013a476c56d409d809e134c10f856d15a64dcc27d85fa81370184564879715b603e45268699009e001c0e28aae80ab2b840908055149901fe5268aaf0bfa0dbc1d740618242293417689490b86018436f807f01362b843cb86d915b6471c55785fd06de0ebc422884d1f76225c8588ad312be4554571804f0dc2)))) (q (q (ReplayFast.packedGroup 6 0xc740a988790776018c2af819109b25a64041842d19b1036608e809f05d61dcc322917103f208440f581e51b424e941b2804b06e61d5c7c38555273e152c7e0409f8b36031c004809f1775035e32280d70242012206bc73b00861dcc2c2876128de048446783f10251035626f8042817342f490f8659035616cc8e240a38d9a07da04fc307018e00fc2e495f50b3502765fd8aa32b22497a013c4f50f2a1704003968d024616148d3802718f2070c0ca4027806a02e40c640058b8a05448fb8e531602009c12380050bb62664a348fd6812b53a4124842a811f05442e2824f13ee0d8409686eb13cd021610081b88107368c23f804e80870044021407f85e60212039c72b0779018e0c8847700c628f40c8846b0abe108409980730c4e1d7434c8693192a01fc8ea873b027e536436d8ff901e2528c3e5407f8f223fe405c80ef01e213943be8c4680c706442af846b00c613ec0c840638eb20c6c398404380fe04ec107809f0daa18cc4cf80070eba013c02182b90cba04843458797011e020c37e870d1fba0d140e880011a7a177cac084c50466018a041c007009e0d140418ee0811f1e5c32e804f1a86095c0bb920908620bb481181d90dfa1bfc18192e924da063c051404381ae023c04f807f133e001c3ae804f00861a2c3cb82b90e76411404e800111b2213c06c80d52bae025206cc75d00fe010c4cf800712ee035c04f868b208a2364427808f057200043cb824d009e027439d921f01aa1b4404a40d7800e1cec027807f133e2a8c2b8875d00861a2c3cb937f01ae15c482288d7112e233441588d51156233c43b88d10e660fdc285871d0e42036c0738b6717ce03645f140dba08a235c44b88cd105623544558aed166a2cc406cc21928721e9417e40d7977a25dc27640d580fe267c003875d009e010c3cb93c52a1202749e686d116c62dbcb278ae6811f1d74353407f8072023c01f4039800e00e4005c00b150d00e6090803880470384011403980721d74003804f25ea1d944668fbb002e2a1c554934300160db41b386df14e605340f94039800e013c97a875d0eca236442788cd10563eec1a280170d3e2a1cac38aa9001640f482b9259075a06e425d829b2a0a038436993a30072165403f86e680673b84027402f86f20d9c7da834f0e3e0ba417381430fc61f84446802f00661b9c069c05f0cd9034619e89cf071a1d5c092401b8022006a067c3fb009d02ce39a86cd01663f448238ff10f521c7c11740c5934e014a058c66f0cda1e04b1a40158e76093c169944b002902ae1b480f480e30b5c3c986db00e1014e19e80112bc20acc1b9839521da136ca68400b860e005c369800b0082014c8ed804880a746d41278cb900fa49ba005c307018e002cb068c6b05c20c1c00b8741172e30dc94c8cc3180208f449687608017002c1be8307018e005c3a0876121da196446788cd11b21b7c415884f00a60eb4913960d06de4ac45ae4053906e014c57a82c3160e2d74600823d22963edc5914053853612ec1be869f26f6062407086e7007322f4446803900a60174187400b86fa0c1c00b875d0cc2002c05582bd0da61e4487686df19221c42055c30700160df406380170e821d8446c884f075a489c0ad960c8017031c33087410eba1d8446c884f0156593c0208af51d8e002a055c7410ec2236442788cd10562354455837d21da1b8c32c8a1b16aa0dbc9bd83ad035a01ec3e98baf043251c4187871f05ca0c2433640a981c2062401140158db60bb41b1828b051e0b6400a40a7889e013a052c7350d9e1822050c19110f1027e0038011002d002e10c800a813b15c4acd409b94e61b2c56f4099a57a17da04ac75f11ae225c04c8bc3012a2bea04cc37d043253cc60581b1161102562b9928c812715742c640918d360042047c0110b361b4c00893a3018d02163ab84f127120e349159545142a067a041c0472976197a040c991027e288203fc66106fa08640a08f508007000c3cf407b8006570203bc00320fd0186001860480a7000c984403980061f32019c003016100be00188028047000c4114011809e00bc8ed8023067e00bc18187970d3a0044175877d00660104090811d022e4a5c2c8403380460cfc0094011a5d200cc0088da3054a00be0118303005e00cc008803925d2368a01cc023067e00e466f802f00660044abc80530b8a072a029c00703a202140eb4039805e00cca37402f80460cfc0198011000e164c2ca81210112074418192e90a3a00bc89584ee805f17f409d802e804700cc008800700a63b840ee80230bbe185498788ee804745c4029803300223b840ee8023132e01447f4803901da4e0404f8121050e0f6a01cc613224a4382011c0390f2e00cc02980111dc207748b8803911221c1c69e8023012206ac2e4817f0116184c30185e9022e04840ac80d500a226341758061297216443a98147039e1a941018dab013243cc7ad829b12da03dc03b80fd1b1501de00184470cf63952030d17100a200cc008805303ba281c03d40398006008c090806122e20144019801100a60774770858d0b2a1d6434b807b2ab21a440b9870d0dfa218c11f80951a7a3d6c000896d030601dc01c95a480f71d641758144804700cc008805303ba45c4003807b00fe1a5c2c98023037901fe03d80330022014c0ee8ee105d644ac28e92af0b1a) (q (ReplayFast.packedGroup 6 0x48cb348da123660dcc8278a0b0b9a47049b3802b04c60dc45a7402b8af6156a00ec015006e06e4010801d005e0934002802b16be2c1c05590451646233c46682ed11623eec91980d916b900ae12680050e6600e482288cf005622d201cc24d000a487cb31837105da30445e2808701b2303a01bc021270d00be3618042803b008400a8005003a00dc9c3802e806f598c99b807f139d00be0c893cd000a550a015d66300ae4cda00ec015004206e4002801d2cb24adcaa1921e803b001401c81912b521d7c46a88ab005600745af402b800a16f453983710136487a010c00515be240c82288d5115600540dc8005011a00ac017803918ae1d8c010402f800a2d549e19647243e0dbc03a8cba8057001400a808d16aa41144678733152e0dacaab401d96321d8c1d94015824200548ed86c5140e411446c884f119e00ac0028733003a06ac0e4920f013a16ec45a401d802a4f948ed86c5140e00bc82288cf005617240028733003a483c45a80d511ba173400286590b76564200eca07216e052c021833d09be00742ed89ca805f00ac00a838b002d00ae82288cd1f76233c45880150b9227f4a2b86c5000a054400c801705e6010c349804b24662b7a00cc2830055005600a86db0032437400b4019802a290400c40218d26345a00cc0210032005400281b900562a6400b85b70db60014017808d198900be82288cf0e660d9c45a904511b2213c4668fbb11aa22ac4678837060e056439d915918764cfc86284bb0bda54140da82bd05820a2c11e86c9005d008600c8a9701c6001439d802b2c8e405465d4019802a001401e807100322a5c65d83672c8e00fc07193cc8033048400a86db040600f4022803f00e2171495c82090a060bac99080050eba09340108037290227eca3b9099247e17343ac80990b1e3ec400c903703560334266870b10c61a8c3e0403787be0b3a010c0150db64c84384824d002a1b6c101803d008a00fc03885c52572082428182eb0eba4f9401b8021290251dc2e680990356014c04080cd1f6200143ae8aa92c820452040c5c525722fbc51184c90b1e020a029c2d9012d011688b825d191900fe002812123a900f61db8016802b048400a9045119e0eec0028733049a590c45a4015800a026a007c6990085001600284f5000a042c3668005001e19148228089119e22741758121008207e432492210c4e005491e803c802b001409083030081001600780050b3600fc4ed80c6800b41144668fbb119e2274468800f0e66014c00281f90bf201140408aa30d9a240c12688751d0e0dbc00a8b4a8103001482288cf113a07e40514045a08a233c44e800503f2028c0224073919a3eec2e281e10b9a4cfc05792c7011d018e175875900e6045c0614045a08a233c44e800503f217e4029800f154601143b9836700c61c8c6434063801e4114467889d000a07e491086490c4e0bac3a48203041223347dd801513063212022d045001e281c0318ac0800b411446781fb001e01040298045140a001482288cf15462b0454983670f8d018e3e388ce80a700ac3c9800f05ae269c36d833d1c9e57841df817900a50086010803507ca0fb40418d150b1d00b6a6495e701a1003e00783150c8a018c09f879300865324af3833d09be53b48e495f10422007401685cd0cb20dcc474833080c7003c3c983150c8a5324af3833d29da57c41088da1005a018c369816f0dbe0f2c87683730661018e00783150c8a5324af38da12456018c5ec808117fe048458593872995020682281fb119d018e0078315208a233c44e85f903f2532200ec33d0f2a3c8c7a09596801f1914007801d0bd20122007c04301420484040806323f2003c3228733270e22d412684df013e02e40fd8bce8143048404091f9001e1b3c09f809f2ba6038402184df0172530a031c93523f2003c09087c700c5027e82288cf0242028200ec01d0086027c2c2804103f21b3482288cf113a1754327409f81b6037457f937f013d037606d9045119e020400780dd03f62c0a06ed045119e0374070c1ff058609da06ed045119e2bac96b89b281b7411446c884f119e037406d813925ae574a06dc80101b502e61bc80b881bb411446780a183f62a8a04fc00f04890076040800f0c8a04fc5f18a97003a5952040c09f027e036c2db80810b7e2c12040c645013e00fc05080db0b6e020412682f30316046408f8759130d036e366800f243d0286322800f0142035e9c3921e8143027c1dd9045119e2274020891727fd027e04f8d09013e1724afa80a0813f027c06382f325d6189c82288cf113a191402081f905e2192204fc09f09ea031c322804103f258b43ab9045119e2274021804b020a271204fd045119e227402081f9013e1b3c91080d71546574ca8780d98d26010a06bc04103f24114467889d0c9e4884007873307f622d402786932a1d027e82288cf001e19148288801276218849e6400f8eba003c0f996a728d5003e0079045119e035c0fd860e80c707ec560400fa0e6027c17580d7023a045c06c830300c600dc06e90d30642003c68a800d0c7e1c3a007c09f01b20374190811701ae1d7406d800f10f103760f1809e81b75174a6b4063a0e60bac0218645006a037406d8ea506ba0b341a98149142a136443c80632d3206440fa85190a66237a06dc0dd006a41cc02186450732) (ReplayFast.packedGroup 6 0x12c01f802d001a001c974803911662a5c6cd81b9000a0004542804900ab1db47c04049807e2a9c014802f1eea3dec8748ecd046a08c40098efd0d022b5a01cc005007e011c974802d000e00342c081b91e5e366c7c08029005e3dd47bd90e91d9a08d41188f351dfa1a04768400380ee00e4001404780360002021c043008a2e9c92040338002012c00d400f801e013c561402d8122001200bc0050d2e2e92007c005005a2b040078017000a00fc7c4402d800a00fc551873501221a6c00686190d9a322a000c0050122001434d80050d22001c02392e91b1200cc115800100923d2c01680548093011c00392e91b12015c7a68049008a00cc11590e90109015e019822b0002001c02392e91b1202f402ac0551e9d01265d3951100923d2a02ac70d01be06e2019c0050066014e34d8007800e00341ce4033800a011c02592e90372014c00082ab00661a44763405383724ba4023821301be0804002804725d2362406680c9017e1a5c34888570e1a47247a78439017a3d32024c02d1e9d011e002806f000a02447978011808e0012007c0050d36003c01f8011001a3cba007c03f001d00de02480371b3200a47be4037804e00dc6ce40499eee365c0178f72801f0014008800f073a011e34d800c801f00140088049203e1e34023900b0096014c2c38301000a1d9c6c482611e9600dc0168f4d001e3d3a029c0050ede1d3c6c48f51005e00a47a68ba71e950046002878d2096162c0084047809206e400286911d8e000406f869b008d0126002878d0092162cb0b4049800a1a4402440518d220012024c011000e3fd4797800725d200447fa839d189e0212019cd891d9608d4794400d800a1a4400292e9001a1db417683050ed641cc024812100aa0144019865b0efd00ce002800d05da1db4182876700a61dac903920b225647241dd8033203e10ea028c05102e617248078e390b190156002800d0eda012408b81210022001c17687ff060a1d9c3b590730e623fb47b5865520660f149038a070ff6024a024c00505da00343b6830500a21d9c3b580070022012402a87312236057c90390250a3a016202ac72b0a2e4b82024c00505da1db418280510ece1dac32d86550efe1cc428a92e0801b0bb400380110ffe0014176804900361da4006869109f64742024c2ed060a013c02a89c100860124a1b4055809e0154003801103be000497481b91d46015c1198d8b014e009c6c693df097e001434880ad0879015e6be80291e5501561768305000e004403e806c80a7147c1304043800a1a6c29080050ef6074c021404f8d2e0012025c69b00090126aac8004808b07a400240438b86148a020c0cb01760304360403f80de001201ec441084900ee20e804e8073107c0274037888e013a017c44d009d00b6228804e805701ac027402988a6013a013c445009d008622a804e803b108c02740198ada013a00bc33f03410056076803a80270d9c8af400f88c20152001c05b0005002e39b8c5d181e330c1b6837d182d00261fc804e800b004c007899f004200642f480270ef6002c0078015000a32fc00e91d500521d9446788770012005c83a8acc8013036400280190bd200748ea8765001200a400580270ef632fc007801503720824101807318d6330c3359299154a018c61a4029800a2b0a00cc02b004e001401480190f2632ea015c00f00160364002938f03d900a6007800b140e23347dd8015001e00240058a9706f24cfc87685cd0dbe0474b3b81e0804f002c00780150dae4c8200bc6d72642171411291bb10ae0252007c029001e009c0048015037200140158c25002e0da446c884f18f630d495d85b30c2d00ae014800f0012002c06c8015000a1d740158c930da64e8c1b4812129e20934276402b8052003c004800b002a06e4002938f2532236442786d32bae43746354029801e009c00480d9037200143338c0e804f002c07c8005004e002490780150da6007482288cf00161ccc9d1824d05e222d2013c009001600543c995e72992076c097401d8242002a004c01d001600540048021802a100c005401d8016455c00a801d04a61404012401d85e6494c005401781b200149c78c5c8017002c00e80c5003a240c020801d0406002c1758017002a00848ab80b480430104181801d00160bac00a8021090e4ab46204021803a002c17580d9004238cc2ff4021933e002c17580050eba4bac5da81d126c2174200ec019003a003c024401d802a1b4c0058043067a471c2e18699056a002e007800500160074aaf801d002a269c01082ed002e4a2c05a4021804206e40028a99000a4a645434021800a036456e401d85e2001400c9045119e4f0c90f966914e60014399954d148d00664868014802f04741048040802b003c00a80190042035a00ac01d002e13cc00a80052786241c2bc8066802f010c00e8021002a01048e480290322008400e8015008257c400b85cd29ee58bc02887391b421d7c8d988cd06e61eaa00bc021002a007402091c92be24e1c0c88019000a06e43998017208a2344b17805123823684882848b0176032c7f08157245646cca59832110ea3a8c2c293c2802f00748e080170116008400a801d00824724af893870032001424580cb02ae009c11c4019803a008400a80050eba598c99b90730086411401688cd008200647dd906b004e))) (q (ReplayFast.packedGroup 5 0x3e0dc804b25d2013c01680030dc22a2c0168003150e012c369801303f200b40358049000607fc53286610dbe59dc1148047008a516c4078025001e2c3c06780648027004c025802d0cc23b1c035804925d2011c0068007008a516c02793b300ca00fc01b4013805a000c370804b25d201ac024804f0cc235a40098d65045a08a4115806d003a009c00f81f1006203246b19143033a01146294015887a586402040139abe19946b240038006012c0278047001a06e41838073008a018c02a80af019e1b345fa40038dca004c0dc837d0e86347caeb821905862124404882f115251c418782e305ca016c0c98fb3047602c40fe804b005600ec001401380260d9c025800d015d004e02786df0dc2006c0dc804b001a02bc025800d008e0864024837d0cc2004c1708a1d057a0c44416882f0b9a20dc4249519047a005460881770da64cc435e4015860e012c00392e9008e011403380490db60a343889379081e013400a8036803706e400d821906fa00f418780330e6a18a401182e504320df437186e50e86149402e866d115a213c1d68061075d0176093806b0092106c3ea403d843201ac024874310621ea445588f91b8a423c20d85cd006613ec2a940238e86231c4169470803718a4035804906fa1b8c372874309d21c8400d821928e20c4481c8831105e17340c488ab109237141d6841b00be0f64296807b0aa6427c01e804680371c841be874300460c4c418801b115601740694023809613a4035804900b6049c01185cd0aae011a011d04126560614011401b8f5220bc47c88490f0e0ebc05483ac8003006c000406d83de0002035c06d0001015e01680068033008400c4031805a02ec01a8051087202dc0188001008e01b409a87d4805300b40068007005201cc7ba401b80d6006a014c02d001a015c01f8f810052366a01fc071019e01da005c03f001500160f3800480ff00fc495407d807e2dea03bc03f186d01d601f8c2680e700fc7974071807e1862037c581000901b63b4800480d71d4400240678f160012031c03f1545015e01f839c80ab00fc5544053807e2aaa01cc03f14f900be00286970d9a312a007c00f1629006601c8019000a1a6c9744019807e0044029802d003200bc7978054805f0014029802d0372016479a8d9b046a08cc7668efd1d8e081c34a802f1ef5006601f801100a600b42f4824d057a015c0dc80591a5a02bc00c8aa315020d9c7e88747002620d499486c50d422b1411e86df2a7a2b1a00cc0050d36006202cc03f005a3cba02ac00500aa000202bc01100a600b4002803f00021db47978f8080a700140168052809300143b680008073) (q (ReplayFast.packedGroup 4 0xc0024001801a00b40008011009e001c00b800b003618a43a5800311fa423403e4007801a00b400c874300061e1400388f1001e007444e800921010046000800d005a01cc027801500ae4ba401681b90022033c6cb8049006e3ddc01080130e1a45e47988035046608a477d4011800e00b45434001802200b400680750e6e013c56e8a8900021d1c36685bb015e0d9c94e4013802600a200ec013005d005e00980168037004c5cf4019802601c200ac013081d00460098ac4801f004c625400b80262dfa003c00304320df49a1867111e61c7cb0940058c525522000c00300a2003c36d8001176e002c0098cfe8003003c028800300961b6c0008047001a001c9748015000a103c03780750ca23ddc6cb87030031003e001800f00a2004200ac047001a011403a824d0372014c0528a7480232b74008801500ea012c0098053049a1d1c0dc80af158a0d9c06780b2802b004c03387470096003403a877f274616cc32881b900a601fc0594013808a00ca007c00300a22a22001c04b009e00b4007800300d20124023800d000e0114039840f006d000e330804b0dbe1b84001802d1516482402486d3002a1aec395872d0c7e069c47180cb20ed003e0258661000600b4007804f0092010c540804900f22a1c003800d0086033c039840f1b2d) (ReplayFast.packedGroup 1 0x12c000800d005a013c02880050372015402980af000600e2002c00d00b1000602880008007)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h38 h63 h64 h74 h76 h84 h90 h94 h102 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u26 26),Z4498,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1740,Z5275,Z1740,Z1740⟩,⟨Z2484,Z6979,Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3725,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z4803 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1871,Z5544,Z1871,Z1871⟩,⟨(R u116 Z2649 116),(R Z7359 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z401 1),Z3947,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z4925,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5775,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u120 Z2913 120),Z7605,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z705,Z4203,Z705,Z705⟩,⟨Z1564,(R Z5095 u84 84),Z1564,Z1564⟩,⟨Z2274,Z6832,Z2274,Z2274⟩,⟨(R u63 Z3231 63),Z7787,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z4652,Z943,Z943⟩,⟨Z1771,Z5422,Z1771,Z1771⟩,⟨Z2504,Z7008,Z2504,Z2504⟩⟩,⟨⟨(R Z297 u102 102),Z3780,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z4826 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u38 Z1948 38),Z5593,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2723,Z7457,Z2723,Z2723⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4001 u12 12) u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1374,Z4972,Z1374,Z1374⟩,⟨(R u74 Z2180 74),Z5864,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z2947 57),Z7663,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4246,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u127 127),(R Z5136 u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u109 Z2332 109),Z6857,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3326,Z7823,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1041,(R (R Z4741 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1818,Z5447,Z1818,Z1818⟩,⟨(R u121 Z2551 121),Z7218,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3825,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,(R (R Z4861 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u71 Z2012 71),Z5636,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2770 u125 125),Z7508,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z620,(R (R Z4034 u12 12) u76 76),Z620,Z620⟩,⟨Z1427,Z4998,Z1427,Z1427⟩,⟨Z2223,Z6726,Z2223,Z2223⟩,⟨(R u57 Z3022 57),Z7714,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z788,Z4384,Z788,Z788⟩,⟨Z1649,Z5212,Z1649,Z1649⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6903,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R (R (R Z4764 u12 12) u76 76) u84 84),Z1077,Z1077⟩,⟨Z1849,Z5501,Z1849,Z1849⟩,⟨Z2613,Z7268,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z3874,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z4892 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,Z5687,Z2074,Z2074⟩,⟨(R u63 Z2836 63),Z7563,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z666,Z4095,Z666,Z666⟩,⟨(R (R Z1497 u94 94) u125 125),Z5047,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2243,(R Z6796 u28 28),Z2243,Z2243⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7750 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4431,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z5238,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2434,Z6931,Z2434,Z2434⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3510,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),Z4562,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1753,Z5292,Z1753,Z1753⟩,⟨Z2488,Z6986,Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3753,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4808 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u109 Z1914 109),Z5552,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2665,(R Z7413 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1355,Z4932,Z1355,Z1355⟩,⟨Z2147,Z5784,Z2147,Z2147⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7614,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z714 7),Z4215,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1572 63),(R Z5102 u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2282,(R Z6839 u28 28),Z2282,Z2282⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7798,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z4666,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,Z5427,Z1791,Z1791⟩,⟨(R u57 Z2509 57),Z7017,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3787,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R (R Z4832 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),Z5610,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2743 u61 61),Z7464,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4010 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1379,Z4977,Z1379,Z1379⟩,⟨Z2196,(R Z6409 u28 28),Z2196,Z2196⟩,⟨(R u121 Z2957 121),(R Z7688 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4319,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1609,(R Z5155 u84 84),Z1609,Z1609⟩,⟨(R (R u109 Z2342 109) u125 125),Z6862,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3339,Z7837,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R (R Z4746 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1823,Z5466,Z1823,Z1823⟩,⟨(R Z2582 u52 52),(R Z7238 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3840,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,(R (R Z4866 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u71 Z2021 71),Z5648,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7518,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨Z628,(R (R Z4044 u12 12) u76 76),Z628,Z628⟩,⟨Z1461,Z5016,Z1461,Z1461⟩,⟨Z2228,Z6756,Z2228,Z2228⟩,⟨(R u57 Z3032 57),Z7729,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z800,Z4396,Z800,Z800⟩,⟨(R Z1654 u94 94),Z5218,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2390 126),Z6917,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3386⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1084,(R (R Z4771 u12 12) u76 76),Z1084,Z1084⟩,⟨Z1853,Z5514,Z1853,Z1853⟩,⟨(R Z2634 u52 52),Z7283,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z362 71),Z3878,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1254 57),(R Z4906 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R u120 Z2852 120),Z7584,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4124 u84 84),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u62 Z1509 62),(R Z5061 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2248,Z6802,Z2248,Z2248⟩,⟨(R u116 Z3106 116),(R Z7755 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z845 65),Z4443,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5243,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z6948,Z2454,Z2454⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z4575,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1760 u102 102),Z5299,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2495,(R Z6993 u28 28),Z2495,Z2495⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R Z1128 u94 94),(R (R Z4814 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u38 Z1929 38),Z5568,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7440,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3984 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z4953,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2161 u10 10),Z5807,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u120 Z2928 120),Z7627,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u7 Z722 7),Z4228,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1582,(R Z5109 u84 84),Z1582,Z1582⟩,⟨(R Z2292 u76 76),(R Z6843 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7804,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z4702,Z973,Z973⟩,⟨Z1802,Z5434,Z1802,Z1802⟩,⟨(R u121 Z2535 121),Z7023,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z4839 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z5615,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2755,Z7470,Z2755,Z2755⟩⟩,⟨⟨Z535,(R (R Z4023 u12 12) u76 76),Z535,Z535⟩,⟨Z1388,Z4984,Z1388,Z1388⟩,⟨Z2207,Z6715,Z2207,Z2207⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7697,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z772,Z4334,Z772,Z772⟩,⟨(R Z1630 u64 64),(R Z5173 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6869,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3353⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3620,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1060,(R (R (R Z4754 u12 12) u76 76) u84 84),Z1060,Z1060⟩,⟨Z1831,Z5475,Z1831,Z1831⟩,⟨(R u116 Z2587 116),Z7245,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R u120 Z1212 120),(R (R Z4872 u12 12) u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2030,Z5667,Z2030,Z2030⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7539,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u109 Z635 109),Z4067,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1472 u61 61),Z5024,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2234,Z6761,Z2234,Z2234⟩,⟨(R u121 Z3047 121),(R Z7737 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z807 u76 76),Z4402,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1659,Z5226,Z1659,Z1659⟩,⟨(R u63 Z2409 63),(R Z6922 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3424⟩⟩,⟨⟨⟨Z164,Z3692,Z164,Z164⟩,⟨Z1098,(R (R Z4777 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1857,Z5519,Z1857,Z1857⟩,⟨(R u116 Z2640 116),Z7320,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3882,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4911 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2105 u45 45),Z5754,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨Z2863,(R Z7591 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u74 Z683 74),(R Z4154 u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u62 Z1520 62),(R Z5067 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2256,Z6811,Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R Z7767 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z853 65),Z4473,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨Z2469,(R Z6961 u28 28),Z2469,Z2469⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z4614,Z926,Z926⟩,⟨(R Z1764 u102 102),Z5308,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2500,(R Z6997 u28 28),Z2500,Z2500⟩⟩,⟨⟨Z290,Z3763,Z290,Z290⟩,⟨(R u7 Z1137 7),(R (R Z4820 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u38 Z1939 38),Z5588,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7447 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z3996 u12 12) u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1369,Z4960,Z1369,Z1369⟩,⟨(R u74 Z2169 74),Z5841,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u57 Z2940 57),(R Z7643 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4234,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z5128 u84 84),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z6849,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z7812,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4736 u12 12) u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1814,Z5439,Z1814,Z1814⟩,⟨(R u121 Z2544 121),(R Z7192 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3809,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z4844 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z5623,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2764,(R Z7491 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4030 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1392,Z4992,Z1392,Z1392⟩,⟨Z2219,(R Z6721 u28 28),Z2219,Z2219⟩,⟨Z3018,Z7705,Z3018,Z3018⟩⟩,⟨⟨(R Z780 u12 12),Z4371,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,(R Z5188 u84 84),Z1638,Z1638⟩,⟨(R u62 Z2364 62),Z6877,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3647,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,(R (R (R Z4759 u12 12) u76 76) u84 84),Z1073,Z1073⟩,⟨Z1845,Z5489,Z1845,Z1845⟩,⟨(R u116 Z2598 116),Z7258,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3864,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),(R (R Z4885 u12 12) u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2061,Z5674,Z2061,Z2061⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7548,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z652,Z4083,Z652,Z652⟩,⟨Z1487,Z5038,Z1487,Z1487⟩,⟨Z2239,Z6786,Z2239,Z2239⟩,⟨(R u121 Z3060 121),(R Z7744 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z811,Z4415,Z811,Z811⟩,⟨(R u1 Z1674 1),Z5231,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u109 Z2428 109),Z6926,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3710,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1103,(R (R Z4782 u12 12) u76 76),Z1103,Z1103⟩,⟨(R u116 Z1861 116),Z5526,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2645 116),Z7338,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3886,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z4917 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z5769,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 Z2908 120),(R Z7596 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u74 Z691 74),(R Z4183 u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u63 Z1557 63),(R Z5088 u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2269,Z6824,Z2269,Z2269⟩,⟨(R u126 Z3201 126),Z7775,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z864,Z4485,Z864,Z864⟩,⟨(R u38 Z1724 38),Z5268,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2479 u64 64),(R Z6972 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z895 90),Z4499,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1741,Z5279,Z1741,Z1741⟩,⟨Z2485,Z6983,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3729,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R (R Z4804 u12 12) u76 76),Z1115,Z1115⟩,⟨(R Z1897 u45 45),Z5545,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2651,Z7364,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3974 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z4927,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5777,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7607,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z707 7),Z4206,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1566 63),(R Z5096 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2276,Z6834,Z2276,Z2276⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7788,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,Z4654,Z958,Z958⟩,⟨Z1773,Z5424,Z1773,Z1773⟩,⟨Z2505,Z7009,Z2505,Z2505⟩⟩,⟨⟨(R Z298 u102 102),Z3782,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1146 7),(R (R Z4828 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u38 Z1949 38),Z5594,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2735,Z7458,Z2735,Z2735⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4002 u12 12) u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1376,Z4973,Z1376,Z1376⟩,⟨(R Z2183 u122 122),Z6009,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7668,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z746 71),Z4247,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R Z5150 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2334 109),Z6858,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3327,Z7824,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z4742 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1819,Z5448,Z1819,Z1819⟩,⟨Z2556,Z7223,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R (R Z4862 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u71 Z2016 71),Z5638,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2771 u125 125),(R Z7512 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4035 u12 12) u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u90 Z1433 90),Z5000,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2224,Z6727,Z2224,Z2224⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7715,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z794,Z4387,Z794,Z794⟩,⟨Z1650,Z5215,Z1650,Z1650⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6905,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1079,Z1079⟩,⟨(R u116 Z1850 116),Z5509,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2629,Z7273,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),(R (R Z4896 u12 12) u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2075 120),Z5688,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 Z2842 63),(R Z7568 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z667,Z4099,Z667,Z667⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5058 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2244,Z6798,Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7751 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z827 1),Z4432,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),Z5240,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2438 109),(R Z6936 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),Z4564,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1754,Z5293,Z1754,Z1754⟩,⟨Z2489,Z6987,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3754,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z4809 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1920 u102 102),Z5557,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7418,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1358,Z4933,Z1358,Z1358⟩,⟨Z2157,Z5796,Z2157,Z2157⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7615,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z716 7),Z4218,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R Z5103 u84 84),Z1574,Z1574⟩,⟨Z2285,(R Z6840 u28 28),Z2285,Z2285⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7799,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),Z4667,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1793,Z5429,Z1793,Z1793⟩,⟨(R u57 Z2512 57),Z7018,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3789,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R (R Z4833 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z5611,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2744 u61 61),Z7465,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4012 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,Z4979,Z1384,Z1384⟩,⟨Z2198,Z6577,Z2198,Z2198⟩,⟨(R u121 Z2961 121),(R Z7689 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z758,Z4322,Z758,Z758⟩,⟨Z1614,(R Z5159 u84 84),Z1614,Z1614⟩,⟨(R (R u109 Z2344 109) u125 125),Z6864,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3341,Z7839,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3617,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1054,(R (R Z4747 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1825,Z5467,Z1825,Z1825⟩,⟨(R Z2584 u52 52),Z7239,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u56 56),(R (R Z4869 u12 12) u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2022 71),Z5663,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2781 62),(R Z7522 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u109 Z629 109),Z4055,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1469 u61 61),Z5017,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2230,Z6757,Z2230,Z2230⟩,⟨(R u57 Z3033 57),(R Z7733 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z804,Z4398,Z804,Z804⟩,⟨(R Z1655 u94 94),Z5222,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2393 126),Z6919,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3388⟩⟩,⟨⟨⟨Z160,Z3677,Z160,Z160⟩,⟨Z1088,(R (R Z4772 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u116 Z1854 116),Z5515,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2635 u52 52),Z7284,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3879,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4907 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2086 57),Z5694,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2854 120),(R Z7588 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4135 u84 84),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u62 Z1510 62),(R Z5063 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2250,(R Z6808 u28 28),Z2250,Z2250⟩,⟨(R u116 Z3114 116),(R Z7759 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z847 65),Z4447,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5245,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6950,Z2459,Z2459⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z4582,Z917,Z917⟩,⟨(R Z1761 u102 102),Z5301,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2497,(R Z6994 u28 28),Z2497,Z2497⟩⟩,⟨⟨(R u38 Z267 38),Z3759,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1129,(R (R Z4816 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u38 Z1931 38),Z5572,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7444 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3990 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z4954,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2162 u10 10),Z5809,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u57 Z2933 57),Z7629,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4230,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,(R Z5117 u84 84),Z1584,Z1584⟩,⟨(R Z2293 u76 76),(R Z6844 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7808,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z4715,Z976,Z976⟩,⟨Z1805,Z5436,Z1805,Z1805⟩,⟨(R u121 Z2538 121),Z7033,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3805,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z4840 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z5618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2757,Z7475,Z2757,Z2757⟩⟩,⟨⟨Z538,(R (R Z4024 u12 12) u76 76),Z538,Z538⟩,⟨Z1389,Z4985,Z1389,Z1389⟩,⟨Z2210,Z6716,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7698,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z774,Z4342,Z774,Z774⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5174 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,Z3355⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3642,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1067,(R (R (R Z4755 u12 12) u76 76) u84 84),Z1067,Z1067⟩,⟨Z1833,Z5477,Z1833,Z1833⟩,⟨(R u116 Z2589 116),(R Z7248 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),(R (R Z4874 u12 12) u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u38 Z2041 38),Z5668,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7541,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u109 Z641 109),Z4068,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1473 u61 61),Z5025,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2236,Z6774,Z2236,Z2236⟩,⟨(R u121 Z3048 121),(R Z7741 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z808,Z4406,Z808,Z808⟩,⟨(R u1 Z1663 1),Z5228,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2418 63),Z6923,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3425⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3696,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1100,(R (R Z4778 u12 12) u76 76),Z1100,Z1100⟩,⟨(R u116 Z1858 116),Z5522,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2642 116),(R Z7322 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3883,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R Z4914 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),Z5755,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2864,(R Z7592 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z685 74),(R Z4162 u84 84),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1553,(R Z5068 u84 84),Z1553,Z1553⟩,⟨Z2259,Z6813,Z2259,Z2259⟩,⟨(R u62 Z3192 62),Z7769,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z854 65),Z4475,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1715,Z5252,Z1715,Z1715⟩,⟨Z2472,Z6962,Z2472,Z2472⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z4649,Z938,Z938⟩,⟨Z1765,Z5418,Z1765,Z1765⟩,⟨Z2501,Z7002,Z2501,Z2501⟩⟩,⟨⟨Z294,Z3775,Z294,Z294⟩,⟨(R u7 Z1139 7),(R (R Z4821 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u38 Z1940 38),Z5589,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7448 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z3997 u12 12) u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1370,Z4966,Z1370,Z1370⟩,⟨(R u74 Z2171 74),Z5853,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z2941 57),(R Z7648 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4238,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,(R Z5129 u84 84),Z1600,Z1600⟩,⟨(R u109 Z2326 109),Z6851,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7814,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4737 u12 12) u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1815,Z5441,Z1815,Z1815⟩,⟨(R u121 Z2547 121),Z7203,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3818,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z4845 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5632,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2766 u125 125),Z7494,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4031 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1393,Z4995,Z1393,Z1393⟩,⟨Z2220,Z6723,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7707,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z782,Z4372,Z782,Z782⟩,⟨Z1639,Z5208,Z1639,Z1639⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6878,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3649,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,(R (R (R Z4761 u12 12) u76 76) u84 84),Z1074,Z1074⟩,⟨Z1846,Z5492,Z1846,Z1846⟩,⟨(R u116 Z2599 116),Z7261,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),(R (R Z4887 u12 12) u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2062 120),Z5675,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7549,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z654,Z4086,Z654,Z654⟩,⟨Z1490,Z5040,Z1490,Z1490⟩,⟨Z2240,Z6788,Z2240,Z2240⟩,⟨(R Z3069 u127 127),(R Z7747 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z814 1),Z4422,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),Z5233,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u109 Z2429 109),Z6927,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3712,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1105,(R (R Z4799 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u116 Z1863 116),Z5528,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2646 116),Z7340,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z386,(R (R Z3895 u12 12) u76 76),Z386,Z386⟩,⟨(R u121 Z1280 121),Z4922,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5770,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7597,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z693,Z4194,Z693,Z693⟩,⟨Z1558,(R Z5089 u84 84),Z1558,Z1558⟩,⟨Z2270,Z6825,Z2270,Z2270⟩,⟨(R u126 Z3202 126),Z7777,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z868,Z4486,Z868,Z868⟩,⟨Z1726,Z5271,Z1726,Z1726⟩,⟨(R Z2480 u64 64),Z6973,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z4506,Z897,Z897⟩,⟨Z1746,Z5280,Z1746,Z1746⟩,⟨Z2486,Z6984,Z2486,Z2486⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3732,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z4806 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u109 Z1908 109),Z5546,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2655,Z7370,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z3975 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4930,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2136,Z5779,Z2136,Z2136⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7608,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z710 7),Z4207,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1569 63),(R Z5098 u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2279,Z6835,Z2279,Z2279⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7793,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4658,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1787,Z5425,Z1787,Z1787⟩,⟨Z2506,Z7011,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z302 7),Z3783,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R (R Z4829 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u38 Z1950 38),Z5596,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2740 u61 61),Z7461,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4003 u12 12) u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1377,Z4974,Z1377,Z1377⟩,⟨Z2189,Z6037,Z2189,Z2189⟩,⟨(R u121 Z2955 121),Z7682,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4315,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),(R Z5151 u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u109 Z2336 109),Z6859,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3333,Z7826,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3614,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1047,(R (R Z4744 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1820,Z5450,Z1820,Z1820⟩,⟨Z2560,Z7224,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),Z3833,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1194,(R (R Z4863 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u71 Z2018 71),Z5639,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2772,Z7513,Z2772,Z2772⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4042 u12 12) u76 76),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5014,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2225,Z6753,Z2225,Z2225⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7723,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z798,Z4388,Z798,Z798⟩,⟨Z1652,Z5216,Z1652,Z1652⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6906,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3671,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1081,(R (R Z4769 u12 12) u76 76),Z1081,Z1081⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨Z2632,Z7274,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z3876,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1251 57),(R (R Z4899 u12 12) u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u120 Z2076 120),Z5689,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z2843 63),(R Z7578 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z675 u10 10),Z4107,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R Z1499 u125 125),(R Z5059 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2245,Z6799,Z2245,Z2245⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7753 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4435,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5241,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u109 Z2440 109),Z6940,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,Z4566,Z909,Z909⟩,⟨Z1758,Z5296,Z1758,Z1758⟩,⟨Z2491,Z6988,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3756,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4811 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z1925 38),Z5566,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z2694 116),Z7419,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z3982 u12 12) u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1361,Z4935,Z1361,Z1361⟩,⟨(R Z2159 u10 10),Z5800,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7623,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z719 7),Z4226,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1580,(R Z5105 u84 84),Z1580,Z1580⟩,⟨(R Z2290 u76 76),(R Z6841 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3302 126),Z7800,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z4679,Z969,Z969⟩,⟨Z1796,Z5431,Z1796,Z1796⟩,⟨(R u57 Z2515 57),Z7019,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3792,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R Z4834 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z5612,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2745 u61 61),Z7467,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4014 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1386,Z4981,Z1386,Z1386⟩,⟨Z2200,Z6581,Z2200,Z2200⟩,⟨(R u121 Z2962 121),(R Z7690 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z761,Z4330,Z761,Z761⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5160 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6865,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3351,Z7843,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,(R (R Z4749 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1827,Z5468,Z1827,Z1827⟩,⟨Z2585,Z7241,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z332 71),Z3858,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R (R Z4870 u12 12) u76 76),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u71 Z2023 71),Z5665,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7534,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨Z631,Z4056,Z631,Z631⟩,⟨(R Z1470 u61 61),Z5019,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2232,Z6759,Z2232,Z2232⟩,⟨(R u57 Z3034 57),(R Z7734 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z805 u76 76),Z4399,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1656 u94 94),Z5223,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,Z3390⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3689,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1090,(R (R Z4774 u12 12) u76 76),Z1090,Z1090⟩,⟨Z1855,Z5516,Z1855,Z1855⟩,⟨(R Z2637 u52 52),Z7289,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z364 71),Z3880,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4908 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2093 57),Z5696,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 Z2855 120),(R Z7589 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4142 u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u62 Z1515 62),(R Z5064 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2253,Z6809,Z2253,Z2253⟩,⟨(R u116 Z3117 116),(R Z7760 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z849 65),Z4455,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5248,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z6955,Z2461,Z2461⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z4594,Z919,Z919⟩,⟨Z1762,Z5303,Z1762,Z1762⟩,⟨Z2498,(R Z6995 u28 28),Z2498,Z2498⟩⟩,⟨⟨Z268,Z3760,Z268,Z268⟩,⟨(R u7 Z1132 7),(R (R Z4817 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z1936 38),Z5573,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 Z2700 116),(R Z7445 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3991 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z4956,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2163,Z5812,Z2163,Z2163⟩,⟨(R u57 Z2935 57),Z7634,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4231,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,(R Z5120 u84 84),Z1585,Z1585⟩,⟨(R Z2294 u76 76),(R Z6847 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3306 126),Z7809,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R (R (R Z4733 u12 12) u76 76) u84 84),Z982,Z982⟩,⟨Z1808,Z5437,Z1808,Z1808⟩,⟨(R u121 Z2541 121),Z7035,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3806,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z4842 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z5619,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,Z7479,Z2758,Z2758⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4026 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1390,Z4986,Z1390,Z1390⟩,⟨Z2216,Z6717,Z2216,Z2216⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7700,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z778,Z4347,Z778,Z778⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5176 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),Z6874,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R (R (R Z4756 u12 12) u76 76) u84 84),Z1070,Z1070⟩,⟨Z1836,Z5479,Z1836,Z1836⟩,⟨(R u116 Z2590 116),(R Z7249 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z4883 u12 12) u76 76),Z1222,Z1222⟩,⟨(R u38 Z2045 38),Z5670,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u126 Z2803 126),Z7542,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u109 Z644 109),Z4071,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1484,Z5036,Z1484,Z1484⟩,⟨Z2237,(R Z6783 u28 28),Z2237,Z2237⟩,⟨(R u121 Z3058 121),(R Z7742 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z809 u76 76),Z4407,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1668 1),Z5229,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2420 63),Z6924,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3427⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3706,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1101,(R (R Z4779 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1859,Z5523,Z1859,Z1859⟩,⟨(R u116 Z2643 116),(R Z7333 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3884,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z4915 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5759,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2877 u127 127),(R Z7593 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z687,(R Z4167 u84 84),Z687,Z687⟩,⟨Z1554,(R Z5069 u84 84),Z1554,Z1554⟩,⟨(R Z2264 u12 12),Z6814,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 Z3193 62),Z7771,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z856 65),Z4477,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1718 38),Z5254,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2475 u64 64),Z6968,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z4650,Z940,Z940⟩,⟨Z1768,Z5419,Z1768,Z1768⟩,⟨Z2502,Z7003,Z2502,Z2502⟩⟩,⟨⟨(R Z295 u102 102),Z3776,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1141 7),(R (R Z4822 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u38 Z1942 38),Z5591,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7449 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z3998 u12 12) u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1372,Z4967,Z1372,Z1372⟩,⟨(R u74 Z2175 74),Z5855,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z2945 57),Z7656,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4239,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u127 127),(R Z5131 u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u109 Z2328 109),Z6852,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,Z7816,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z4738 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1816,Z5444,Z1816,Z1816⟩,⟨(R u121 Z2548 121),Z7204,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3823,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z4847 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z5633,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2767 u125 125),Z7497,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z545,(R (R Z4032 u12 12) u76 76),Z545,Z545⟩,⟨(R u90 Z1421 90),Z4996,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2221,Z6724,Z2221,Z2221⟩,⟨(R u57 Z3020 57),Z7708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z783 u12 12),Z4382,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1640,Z5209,Z1640,Z1640⟩,⟨(R u62 Z2367 62),Z6880,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,(R (R (R Z4762 u12 12) u76 76) u84 84),Z1075,Z1075⟩,⟨(R u116 Z1847 116),Z5494,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2602 116),Z7265,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R (R Z4889 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2064 120),Z5676,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z2816 126),Z7557,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z656,Z4087,Z656,Z656⟩,⟨(R (R Z1495 u94 94) u125 125),Z5042,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2241,Z6789,Z2241,Z2241⟩,⟨Z3071,(R Z7748 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z817 1),Z4423,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z5235,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2431 109),Z6928,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3713,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1108,(R (R Z4800 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u116 Z1864 116),Z5530,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2647 116),Z7342,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z387,Z3915,Z387,Z387⟩,⟨(R u90 Z1316 90),Z4923,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2123 121),Z5772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7600,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u74 Z696 74),Z4195,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u63 Z1560 63),(R Z5090 u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2271,(R Z6829 u28 28),Z2271,Z2271⟩,⟨(R u126 Z3207 126),Z7778,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z876,Z4490,Z876,Z876⟩,⟨(R u38 Z1729 38),Z5272,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2481,Z6975,Z2481,Z2481⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z899 90),Z4554,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1752,Z5283,Z1752,Z1752⟩,⟨Z2487,Z6985,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3750,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z4807 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u109 Z1911 109),Z5547,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2656,Z7372,Z2656,Z2656⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨Z2141,Z5781,Z2141,Z2141⟩,⟨(R u120 Z2920 120),Z7613,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z713 7),Z4214,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1571 63),(R Z5100 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2280,Z6838,Z2280,Z2280⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7797,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z4659,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1788,Z5426,Z1788,Z1788⟩,⟨Z2507,Z7012,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z308 7),Z3786,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R (R Z4831 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,Z5608,Z1977,Z1977⟩,⟨(R Z2741 u61 61),Z7463,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z493,(R (R Z4004 u12 12) u76 76),Z493,Z493⟩,⟨Z1378,Z4975,Z1378,Z1378⟩,⟨Z2194,(R Z6309 u28 28),Z2194,Z2194⟩,⟨(R u121 Z2956 121),Z7684,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4316,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z5153 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2339 109),Z6860,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3337,Z7827,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R (R Z4745 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨(R Z2581 u52 52),Z7227,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3835,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1199,(R (R Z4864 u12 12) u76 76),Z1199,Z1199⟩,⟨(R u71 Z2019 71),Z5641,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2777 62),Z7515,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4043 u12 12) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1447,Z5015,Z1447,Z1447⟩,⟨Z2226,(R Z6754 u28 28),Z2226,Z2226⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7727,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z799,Z4394,Z799,Z799⟩,⟨(R Z1653 u94 94),Z5217,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2386 126),Z6916,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3672,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R (R Z4770 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u116 Z1852 116),Z5512,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2633,Z7275,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z361 71),Z3877,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1253 57),(R Z4904 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2078 u102 102),Z5691,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2848 u56 56),Z7581,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z676,Z4115,Z676,Z676⟩,⟨(R u62 Z1504 62),(R Z5060 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2247,Z6801,Z2247,Z2247⟩,⟨(R u116 Z3105 116),(R Z7754 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z843 65),Z4442,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5242,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u127 127),Z6942,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),Z4567,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1759 u102 102),Z5298,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2493,(R Z6992 u28 28),Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3757,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z4813 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z1928 38),Z5567,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 Z2695 116),(R Z7434 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3983 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),Z4952,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2160 u10 10),Z5805,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u120 Z2924 120),Z7624,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z720 7),Z4227,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1581,(R Z5108 u84 84),Z1581,Z1581⟩,⟨(R Z2291 u76 76),(R Z6842 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3303 126),Z7802,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,Z4687,Z971,Z971⟩,⟨Z1799,Z5433,Z1799,Z1799⟩,⟨(R u57 Z2518 57),Z7021,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3801,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z4836 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z5613,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2748,Z7469,Z2748,Z2748⟩⟩,⟨⟨Z519,(R (R Z4022 u12 12) u76 76),Z519,Z519⟩,⟨Z1387,Z4982,Z1387,Z1387⟩,⟨Z2204,Z6609,Z2204,Z2204⟩,⟨(R u121 Z2963 121),(R Z7693 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z768,Z4331,Z768,Z768⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5172 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6866,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3352,Z7845,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,(R (R (R Z4751 u12 12) u76 76) u84 84),Z1058,Z1058⟩,⟨Z1829,Z5471,Z1829,Z1829⟩,⟨(R Z2586 u52 52),Z7244,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3859,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R Z4871 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2024,Z5666,Z2024,Z2024⟩,⟨(R u62 Z2790 62),Z7535,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u109 Z632 109),Z4064,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1471 u61 61),Z5023,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2233,Z6760,Z2233,Z2233⟩,⟨(R u121 Z3046 121),(R Z7736 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z806 u76 76),Z4400,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1658 u94 94),Z5225,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2407 63),Z6921,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3422⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3691,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1097,(R (R Z4775 u12 12) u76 76),Z1097,Z1097⟩,⟨(R u116 Z1856 116),Z5517,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2638 u52 52),Z7295,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4909 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2099 57),Z5698,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u120 Z2858 120),(R Z7590 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z682,(R Z4151 u84 84),Z682,Z682⟩,⟨(R u62 Z1516 62),(R Z5066 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2254,Z6810,Z2254,Z2254⟩,⟨(R Z3120 u122 122),(R Z7763 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z851 65),Z4463,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5249,Z1706,Z1706⟩,⟨Z2463,Z6959,Z2463,Z2463⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,Z4599,Z922,Z922⟩,⟨(R Z1763 u102 102),Z5305,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2499,(R Z6996 u28 28),Z2499,Z2499⟩⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z4819 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z1937 38),Z5577,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7446 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z3994 u12 12) u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1366 u28 28),Z4959,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u74 Z2166 74),Z5838,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z2939 57),Z7639,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4232,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,(R Z5121 u84 84),Z1590,Z1590⟩,⟨(R u109 Z2323 109),Z6848,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7811,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4734 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1813,Z5438,Z1813,Z1813⟩,⟨(R u121 Z2542 121),Z7176,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3808,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z4843 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z5620,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2761,Z7485,Z2761,Z2761⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4027 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1391,Z4987,Z1391,Z1391⟩,⟨Z2217,Z6720,Z2217,Z2217⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7701,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z779 u12 12),Z4362,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,(R Z5178 u84 84),Z1637,Z1637⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6875,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z1072,(R (R (R Z4758 u12 12) u76 76) u84 84),Z1072,Z1072⟩,⟨(R Z1839 u52 52),Z5488,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2596,(R Z7253 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z337 7),Z3863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R (R Z4884 u12 12) u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2055 u56 56),Z5673,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z2807 126),Z7547,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z646,Z4075,Z646,Z646⟩,⟨Z1485,Z5037,Z1485,Z1485⟩,⟨Z2238,Z6785,Z2238,Z2238⟩,⟨(R u121 Z3059 121),(R Z7743 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z810 u76 76),Z4408,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1672 1),Z5230,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u45 45),Z6925,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3428⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3708,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1102,(R (R Z4780 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u116 Z1860 116),Z5525,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2644 116),Z7334,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3885,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z4916 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z5768,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7594 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4182 u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1555,(R Z5071 u84 84),Z1555,Z1555⟩,⟨(R Z2267 u12 12),Z6821,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7772,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z859,Z4478,Z859,Z859⟩,⟨(R u38 Z1723 38),Z5256,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2477 u64 64),Z6971,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z4651,Z942,Z942⟩,⟨Z1770,Z5421,Z1770,Z1770⟩,⟨Z2503,Z7005,Z2503,Z2503⟩⟩,⟨⟨(R Z296 u102 102),Z3778,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1143 7),(R (R Z4824 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u38 Z1945 38),Z5592,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2719,Z7456,Z2719,Z2719⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z3999 u12 12) u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1373,Z4969,Z1373,Z1373⟩,⟨(R u74 Z2177 74),Z5858,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2946 57),Z7660,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4240,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u127 127),(R Z5132 u84 84),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u109 Z2330 109),Z6856,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3323,Z7818,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z4739 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1817,Z5445,Z1817,Z1817⟩,⟨(R u121 Z2550 121),(R Z7217 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3824,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1183,(R (R Z4859 u12 12) u76 76),Z1183,Z1183⟩,⟨(R u71 Z2010 71),Z5634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2769 u125 125),Z7503,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z599,(R (R Z4033 u12 12) u76 76),Z599,Z599⟩,⟨(R u90 Z1424 90),Z4997,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨(R u57 Z3021 57),Z7713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z787,Z4383,Z787,Z787⟩,⟨Z1642,Z5210,Z1642,Z1642⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6901,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R (R Z4763 u12 12) u76 76) u84 84),Z1076,Z1076⟩,⟨Z1848,Z5499,Z1848,Z1848⟩,⟨(R Z2611 u122 122),Z7267,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z3873,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R (R Z4890 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u120 Z2073 120),Z5678,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2825,Z7558,Z2825,Z2825⟩⟩,⟨⟨Z660,Z4094,Z660,Z660⟩,⟨(R (R Z1496 u94 94) u125 125),Z5043,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2242,Z6793,Z2242,Z2242⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7749 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4429,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5237,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z6929,Z2432,Z2432⟩,Z3445⟩⟩,⟨⟨⟨Z194,Z3716,Z194,Z194⟩,⟨Z1112,(R (R Z4801 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1866,Z5542,Z1866,Z1866⟩,⟨(R u116 Z2648 116),(R Z7356 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3939,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z4924,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2125 121),Z5774,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7601,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z702 u94 94),Z4199,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1562 63),(R Z5092 u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2273,Z6831,Z2273,Z2273⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7783,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z877,Z4494,Z877,Z877⟩,⟨(R u38 Z1731 38),Z5273,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨Z2482,Z6978,Z2482,Z2482⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35817 ok35817)
