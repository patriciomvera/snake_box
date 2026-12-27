import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s32507 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1035933476472012864) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 1008908583326662710) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 828750301493461000) (lf 14698586323) (lf 14698586323)) (lf 974931)) (node (node (lf 663561) (lf 7379517370382741323804) (lf 663561) (lf 663561)) (node (lf 12349489300) (lf 9150539925943575281722) (lf 12349489300) (lf 12349489300)) (node (lf 14564384969) (lf 720652911562194956) (lf 14564384969) (lf 14564384969)) (lf 25636552814)) (node (node (lf 12416360585) (lf 981879282806915112) (lf 12416360585) (lf 12416360585)) (node (lf 141300197695649) (lf 9150548940839411433544) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025179297) (lf 972878685319921696) (lf 123710025179297) (lf 123710025179297)) (lf 3547567)) (node (node (lf 10805829789) (lf 1117021358502264872) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 1117021365481701482) (lf 44535120453641) (lf 44535120453641)) (node (lf 8781695141208057757862) (lf 891820490707484740) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 1053958870366240852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 8486403093894271664182) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974708232082422267924) (lf 828753600028393480) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1126035161941164210)) (node (node (lf 7748434236364146507923) (lf 7822284264148849655836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388695) (lf 9150639005135377612858) (lf 16577388695) (lf 16577388695)) (node (lf 52232909840411) (lf 972854491232206860) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 1270064574820999186) (lf 981886979388424232) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1613893) (lf 8043744303011894837332) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 828759099465662500) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 15235063971) (lf 8633913990591875072044) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 1130484879725854732) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835916005) (lf 1044953873154637912) (lf 136904835916005) (lf 136904835916005)) (lf 954848891969896476))) (node (node (node (lf 1122439) (lf 136354475335800) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 9150566945342316298294) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 882806691161735176) (lf 52232641372183) (lf 52232641372183)) (lf 16712130743)) (node (node (lf 1745045) (lf 7896161312436369653788) (lf 1745045) (lf 1745045)) (node (lf 1414163272302936090) (lf 8043744292016778559552) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9224371956382669815962) (lf 891794095449096212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227943)) (node (node (lf 18143888236557) (lf 981894675969933352) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674949) (lf 8634103163766457532500) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076771388835266596) (lf 891813892429758502) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342687)) (node (node (lf 15369281669) (lf 8633977040986658373676) (lf 15369281669) (lf 15369281669)) (node (lf 13893198019) (lf 1130531063107223622) (lf 13893198019) (lf 13893198019)) (lf 13355938164705535475754) (lf 125353654517800))) (node (node (node (lf 1302667) (lf 1035913683047612444) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 8486367067296275890234) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076798002144061472918) (lf 8560181037701221892104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153058410315055288)) (node (node (lf 118208171532435) (lf 9150566931048665137180) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550856879) (lf 8634103152771341254720) (lf 12550856879) (lf 12550856879)) (node (lf 6376087639) (lf 828752501724708890) (lf 6376087639) (lf 6376087639)) (lf 3359031)) (node (node (lf 720662262378037388) (lf 1035945568885194792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023060679) (lf 9150621006130030886998) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214755541699262988326) (lf 891813892698193962) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342703)) (node (node (lf 57727649128487) (lf 8486484153190006341676) (lf 57727649128487) (lf 57727649128487)) (node (lf 120959836651660) (lf 7305577260705321746440) (lf 120959836651660) (lf 120959836651660)) (lf 16040943791) (lf 1035927978913873974)))) (node (node (node (node (lf 1204357) (lf 981894678989979720) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 7822284278442500816950) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134467) (lf 720650712538939400) (lf 14430134467) (lf 14430134467)) (lf 679987)) (node (node (lf 1543675923) (lf 9150404801462079504412) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1008926175781404730) (lf 1499191) (lf 1499191)) (node (lf 136903762026697) (lf 6494001588452941152268) (lf 136903762026697) (lf 136903762026697)) (lf 17249018081)) (node (node (lf 14563942537) (lf 837769590141796392) (lf 14563942537) (lf 14563942537)) (node (lf 5033730115) (lf 8634058121173113978952) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 891800692518862880) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342661)) (node (node (lf 12953329821) (lf 7822239236948668891180) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852101) (lf 1130480481410842632) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 108863999836230) (lf 1908841) (lf 1908841)) (lf 3473789))) (node (node (node (lf 2483200005) (lf 1026938372113596502) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 1008922876978036790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307415701) (lf 7969741112153366380552) (lf 119311307415701) (lf 119311307415701)) (lf 2023543)) (node (node (lf 10182981046450943836164) (lf 8412580074508629049372) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 1008916280579260480) (lf 1515703) (lf 1515703)) (node (lf 12765570287405265141786) (lf 738671708118220820) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326229)) (node (node (lf 120407060603027) (lf 1116994970222805032) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953868501719538221060) (lf 8634040113371674230868) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772442819) (lf 891813892295540772) (lf 15772442819) (lf 15772442819)) (lf 3539285)) (node (node (lf 12013887651) (lf 7896071249239915102252) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906181) (lf 1130491477332590612) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 891820483728162884) (lf 136904835915977) (lf 136904835915977)) (lf 123155772432412))) (node (node (node (lf 1122313) (lf 1117019160485757030) (lf 1122313) (lf 1122313)) (node (lf 1433771) (lf 1117015865104990262) (lf 1433771) (lf 1433771)) (node (lf 119311441748167) (lf 972878683709308936) (lf 119311441748167) (lf 119311441748167)) (lf 1117028512710705334)) (node (node (lf 14295408773) (lf 8634031075386093895708) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 8634040102376557953088) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 1044916484390387732) (lf 6241820701) (lf 6241820701)) (lf 3424553)) (node (node (lf 51129505521677) (lf 1053952271081603112) (lf 51129505521677) (lf 51129505521677)) (node (lf 8412670170696942895236) (lf 1008926177660452950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 999900283486847014) (lf 128108474179749) (lf 128108474179749)) (lf 3424613)) (node (node (lf 1324114368224616482) (lf 8412670155297269645356) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15772246211) (lf 6124949611188743929864) (lf 15772246211) (lf 15772246211)) (lf 1126030764498763978) (lf 900814492534374444))) (node (node (node (lf 1433735) (lf 7084324429206577840156) (lf 1433735) (lf 1433735)) (node (lf 1532083) (lf 7896107285733515526202) (lf 1532083) (lf 1532083)) (node (lf 66526426882133) (lf 999873890375827464) (lf 66526426882133) (lf 66526426882133)) (lf 2056411)) (node (node (lf 10805764245) (lf 1117015863360159772) (lf 10805764245) (lf 10805764245)) (node (lf 105565599940766) (lf 9150639008433912496192) (lf 105565599940766) (lf 105565599940766)) (node (lf 123710025162911) (lf 999900282681540634) (lf 123710025162911) (lf 123710025162911)) (lf 3522871)) (node (node (lf 990879889489035404) (lf 1026940568519524392) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7896134315035445444742) (lf 1053965472737607770) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608643239) (lf 999900283755282474) (lf 128108608643239) (lf 128108608643239)) (lf 3424627)) (node (node (lf 57727112224777) (lf 1035951071141085228) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 5903633718300100444168) (lf 16040714443) (lf 16040714443)) (lf 1076488969238724782) (lf 123157785665594)))) (node (node (node (node (lf 1335431) (lf 1035937874786959432) (lf 1335431) (lf 1335431)) (node (lf 8633913991695816810634) (lf 8412580088802280210486) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043744303020015894674) (lf 6272631650169745866760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023635)) (node (node (lf 10403094675) (lf 7896044218846057807900) (lf 10403094675) (lf 10403094675)) (node (lf 12416639143) (lf 9150566947541339553850) (lf 12416639143) (lf 12416639143)) (node (lf 15101272265) (lf 7969759128750899150860) (lf 15101272265) (lf 15101272265)) (lf 17248821441)) (node (node (lf 972865490509791368) (lf 123157516566568) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161584323) (lf 1053965471529648200) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214430691488) (lf 6494001601647080685604) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3342663)) (node (node (lf 1008911880453079196) (lf 9150404810258172526636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729259970569) (lf 1130496974085505032) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 111063023091786) (lf 66527500755017) (lf 66527500755017)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 123159933149274) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1008923976489680950) (lf 97318390292621) (lf 97318390292621)) (node (lf 990909030104334484) (lf 828755799051681800) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121147447)) (node (node (lf 10537312403) (lf 7822320292945868685340) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 9150485886046581620800) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 8560036929110215540756) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 120409073868947) (lf 981890277923356712) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295802051) (lf 8486484175180238897236) (lf 14295802051) (lf 14295802051)) (node (lf 59930430972003) (lf 972867685371740196) (lf 59930430972003) (lf 59930430972003)) (lf 3211609)) (node (node (lf 55528088969251) (lf 8486367059599694495788) (lf 55528088969251) (lf 55528088969251)) (node (lf 972888033719779464) (lf 138001058627616) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712016073) (lf 1044942872669454404) (lf 16712016073) (lf 16712016073)) (lf 102263909990440))) (node (node (node (lf 1269899) (lf 837755296490520604) (lf 1269899) (lf 1269899)) (node (lf 1958063) (lf 9150620988537844842550) (lf 1958063) (lf 1958063)) (node (lf 119311441649815) (lf 882780299124572168) (lf 119311441649815) (lf 119311441649815)) (lf 1693419988264583256)) (node (node (lf 1252047979033059346) (lf 8412679153700431380508) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4362575917) (lf 8486484164185122619456) (lf 4362575917) (lf 4362575917)) (node (lf 14832853149) (lf 828753600967917590) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 88521223397525) (lf 123159530078248) (lf 88521223397525) (lf 88521223397525)) (node (lf 1468220762355195970) (lf 1026943874704900182) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 127558718357668) (lf 7969885243834116915238) (lf 127558718357668) (lf 127558718357668)) (lf 3359079)) (node (node (lf 819750800901554310) (lf 8043744281021662281772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 7305541231908302716936) (lf 129207314768067) (lf 129207314768067)) (lf 7315742821) (lf 1035922481355735084))) (node (node (node (lf 1695919) (lf 8043555121041219354652) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8486403096093294919738) (lf 12282388643) (lf 12282388643)) (node (lf 1549304248486494280) (lf 8781623031379431981064) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 892989)) (node (node (lf 10805764233) (lf 9150620974244193681436) (lf 10805764233) (lf 10805764233)) (node (lf 175926223011888) (lf 8412670170690432434248) (lf 175926223011888) (lf 175926223011888)) (node (lf 8265145767599913156766) (lf 6494001599448057430048) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473723)) (node (node (lf 10671579287) (lf 125359358771240) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 9150612001129799385178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 891813893100847152) (lf 135805324288199) (lf 135805324288199)) (lf 3408249)) (node (node (lf 10920940892388331913224) (lf 8634103141776224976940) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1071978770998051014) (lf 675614716265152520) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17248886961) (lf 1035930178205564986)))) (node (node (node (node (lf 1597579) (lf 963886877550231636) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 7896107283534492270646) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076869) (lf 7969732104954111623176) (lf 51133264076869) (lf 51133264076869)) (lf 2056371)) (node (node (lf 12013723795) (lf 8486340029205837201436) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 1117015865373425722) (lf 12282388631) (lf 12282388631)) (node (lf 1794139) (lf 101164465651724) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 1269787) (lf 1116992771199516712) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 8560036937906308562980) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 2886000675) (lf 8043618180232095678508) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1130514566271811592) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 122058139484240) (lf 66527500738601) (lf 66527500738601)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 125359359058020) (lf 13221601413) (lf 13221601413)) (node (lf 96768634470540) (lf 1008926175512969270) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232775720983) (lf 7305703361494888349704) (lf 52232775720983) (lf 52232775720983)) (lf 7986798647)) (node (node (lf 1286293) (lf 8412616103305648078876) (lf 1286293) (lf 1286293)) (node (lf 16711688377) (lf 8412670166292385923136) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 101165002522644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773)) (node (node (lf 8043618171440365453450) (lf 1053947873035026472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369576645) (lf 1035951073825439828) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 7305703377987562766374) (lf 57731139018789) (lf 57731139018789)) (lf 3490139)) (node (node (lf 15369281699) (lf 7896107278036934131756) (lf 15369281699) (lf 15369281699)) (node (lf 1044953874296242312) (lf 138000521101360) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 61030211084331) (lf 8560262138778398425162) (lf 61030211084331) (lf 61030211084331)) (lf 117656804573224))) (node (node (node (lf 10537246853) (lf 963856087935942684) (lf 10537246853) (lf 10537246853)) (node (lf 4362477609) (lf 7896071256936496496698) (lf 4362477609) (lf 4362477609)) (node (lf 9076798002144061571270) (lf 7453376393276635529224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775325369)) (node (node (lf 14429642899) (lf 1008926173768138780) (lf 14429642899) (lf 14429642899)) (node (lf 12953542831) (lf 1035951072483262528) (lf 12953542831) (lf 12953542831)) (node (lf 1810645) (lf 891795194960723990) (lf 1810645) (lf 1810645)) (lf 3391789)) (node (node (lf 121506572230797) (lf 1117009263874179112) (lf 121506572230797) (lf 121506572230797)) (node (lf 118210990497987) (lf 8486529212276024311894) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 8560262118987189125158) (lf 57731273252903) (lf 57731273252903)) (lf 3391851)) (node (node (lf 26940786663461) (lf 8634040091381441675308) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832672909) (lf 6124985639985762959368) (lf 14832672909) (lf 14832672909)) (lf 7449960551) (lf 963870384875814966))) (node (node (node (lf 401421) (lf 8633850931400998748188) (lf 401421) (lf 401421)) (node (lf 12416606373) (lf 8043735281518988918842) (lf 12416606373) (lf 12416606373)) (node (lf 123709622509769) (lf 828744804203675660) (lf 123709622509769) (lf 123709622509769)) (lf 2056413)) (node (node (lf 14564139159) (lf 864785690750451752) (lf 14564139159) (lf 14564139159)) (node (lf 12953526449) (lf 1008923977697640520) (lf 12953526449) (lf 12953526449)) (node (lf 1004422578034032798) (lf 792721500716531744) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375425)) (node (node (lf 14966579351) (lf 1035953265466703912) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1035953273654001764) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 1071957878195994672) (lf 135805726941383) (lf 135805726941383)) (lf 3506553)) (node (node (lf 1342130966025822242) (lf 7084387493895012302902) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 5704933443) (lf 693629114774667272) (lf 5704933443) (lf 5704933443)) (lf 17181819056) (lf 963875882702389312))))) (node (node (node (node (node (lf 1161964990027153412) (lf 954873081225707592) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129204227498147) (lf 8412553067204515938358) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 7231844327605877866504) (lf 14295916739) (lf 14295916739)) (lf 974899)) (node (node (lf 401441) (lf 8043600157037493141532) (lf 401441) (lf 401441)) (node (lf 101167016476820) (lf 1008923976758116410) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711885015) (lf 7969714092754625363980) (lf 16711885015) (lf 16711885015)) (lf 25636552798)) (node (node (lf 14563844233) (lf 123156845396008) (lf 14563844233) (lf 14563844233)) (node (lf 1153027619828400288) (lf 1008926176720928840) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490593) (lf 1044936279357980704) (lf 141302345490593) (lf 141302345490593)) (lf 3178821)) (node (node (lf 12953329823) (lf 6863008545114027376684) (lf 12953329823) (lf 12953329823)) (node (lf 57730333745223) (lf 9150621013826612281444) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076843046387410583718) (lf 107764488208452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 981902375571374166) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8633977046484216512566) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726246480931749908) (lf 7231871349203642138632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 991349)) (node (node (lf 1220629) (lf 7896071240443822080028) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 7822320312737077985344) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955625001034) (lf 7969687075554907602964) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3383707)) (node (node (lf 1270064576834265106) (lf 123157785034792) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 55531042021443) (lf 1008923978502946900) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 7305703376888051138596) (lf 15772475619) (lf 15772475619)) (lf 3424597)) (node (node (lf 11476983971) (lf 9150422824656682041388) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906183) (lf 1130488178260787212) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608659657) (lf 1044957171689521246) (lf 128108608659657) (lf 128108608659657)) (lf 963856091224653852))) (node (node (node (lf 1237127) (lf 136354475368568) (lf 1237127) (lf 1237127)) (node (lf 1450159) (lf 1026943872557416502) (lf 1450159) (lf 1450159)) (node (lf 65427317907479) (lf 891813890416492552) (lf 65427317907479) (lf 65427317907479)) (lf 16577781975)) (node (node (lf 10537312389) (lf 8043735265026314502172) (lf 10537312389) (lf 10537312389)) (node (lf 12550824107) (lf 1008923977160769600) (lf 12550824107) (lf 12550824107)) (node (lf 1810525) (lf 7969885233938512265236) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 51129505521691) (lf 123158724673576) (lf 51129505521691) (lf 51129505521691)) (node (lf 14295801989) (lf 9150611997831264501844) (lf 14295801989) (lf 14295801989)) (node (lf 107598678076773038304034852) (lf 909828290939273254) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 9150485875051465343020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 1130525566756962392) (lf 14698537163) (lf 14698537163)) (lf 13355938164705535279146) (lf 126452897726504))) (node (node (node (lf 1433739) (lf 1116978477548240924) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 8633941019886220738618) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 909801896888844296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1121531562716496056)) (node (node (lf 118209782145171) (lf 1026943870812586012) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856863) (lf 9150611986836148224064) (lf 12550856863) (lf 12550856863)) (node (lf 192420910940246) (lf 828753601236353050) (lf 192420910940246) (lf 192420910940246)) (lf 3408183)) (node (node (lf 990879889489084564) (lf 1053959967663112232) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007486173379) (lf 9150639020528540401750) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118569510) (lf 909828291207708714) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3482023)) (node (node (lf 57727112241161) (lf 8634058105779951190060) (lf 57727112241161) (lf 57727112241161)) (node (lf 14765555852) (lf 666607517010395144) (lf 14765555852) (lf 14765555852)) (lf 16040911055) (lf 864793392365174842)))) (node (node (node (node (lf 1335429) (lf 981894679258415176) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 7896071254737473241142) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430134419) (lf 8560009900915381501960) (lf 14430134419) (lf 14430134419)) (lf 13651122103079349665842)) (node (node (lf 1812111379) (lf 7084387479601361141788) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 8412697184591615311930) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 828753600296828940) (lf 14564368585) (lf 14564368585)) (lf 17249018049)) (node (node (lf 14564139169) (lf 900819985864507432) (lf 14564139169) (lf 14564139169)) (node (lf 5033746499) (lf 9150566955237920948296) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005191840) (lf 7969885240535582031904) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162439)) (node (node (lf 15100813469) (lf 8043600165833586163756) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874309) (lf 1130484879457419272) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 972886383511928902) (lf 66527500755045) (lf 66527500755045)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 1035945571099918422) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 8412670160794827784246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510330671253) (lf 8560036922513145774088) (lf 121510330671253) (lf 121510330671253)) (lf 991351)) (node (node (lf 10537312403) (lf 8486367050803601473564) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 8412616123096857378880) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 6494001592850987663380) (lf 122610379350171) (lf 122610379350171)) (lf 3162391)) (node (node (lf 120409073885339) (lf 900825483422728232) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953940565910847266820) (lf 9150548947436481200212) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15772442787) (lf 1044936279626416164) (lf 15772442787) (lf 15772442787)) (lf 3359063)) (node (node (lf 15235113123) (lf 8043645201829859950636) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 1130491477735243802) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712016101) (lf 7969885260326791331908) (lf 16712016101) (lf 16712016101)) (lf 1026906486276390940))) (node (node (node (lf 4899282953) (lf 1117019160754192486) (lf 4899282953) (lf 4899282953)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 999900281473581064) (lf 122610110881991) (lf 122610110881991)) (lf 2039929)) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 9150548936441364922432) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 8560262109091584475156) (lf 15101305051) (lf 15101305051)) (lf 3457321)) (node (node (lf 85837127663781805736280084) (lf 1117002666804314152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 8412697199984778100822) (lf 1630279) (lf 1630279)) (node (lf 127558718603460) (lf 1044936279760633894) (lf 127558718603460) (lf 127558718603460)) (lf 3457381)) (node (node (lf 100617059360931) (lf 8486457131592242069548) (lf 100617059360931) (lf 100617059360931)) (node (lf 15772377291) (lf 6272523563778688778248) (lf 15772377291) (lf 15772377291)) (lf 1126030764498763946) (lf 900814492802809900))) (node (node (node (lf 1695879) (lf 7379472334386467536924) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 8043681238323460374586) (lf 1466531) (lf 1466531)) (node (lf 66526426882121) (lf 1044909887320621064) (lf 66526426882121) (lf 66526426882121)) (lf 2056379)) (node (node (lf 10134659209) (lf 8486529180390187106332) (lf 10134659209) (lf 10134659209)) (node (lf 105565331505310) (lf 7896161336625625464904) (lf 105565331505310) (lf 105565331505310)) (node (lf 122610245099727) (lf 1044936278955327514) (lf 122610245099727) (lf 122610245099727)) (lf 3359035)) (node (node (lf 10805829787) (lf 1035947767908483112) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 1117015867520909402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 1044936280029069354) (lf 135805726957799) (lf 135805726957799)) (lf 3506547)) (node (node (lf 57727649128457) (lf 1053965469650599980) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972615) (lf 6493929528659879837704) (lf 14966972615) (lf 14966972615)) (lf 17248936169) (lf 123157785698362)))) (node (node (node (node (lf 1597575) (lf 1053952273028038728) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 8486367065097252634678) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (lf 2023603)) (node (node (lf 12013707411) (lf 8043618171436002656284) (lf 12013707411) (lf 12013707411)) (node (lf 12416639127) (lf 1026943872825851962) (lf 12416639127) (lf 12416639127)) (node (lf 16711950553) (lf 7969786150348663422988) (lf 16711950553) (lf 16711950553)) (lf 3195139)) (node (node (lf 972878684649324680) (lf 1026920777309929512) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235326147) (lf 1117015866312949832) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 828753601907441700) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 1130500272620437512) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500754985) (lf 999910180299456586) (lf 66527500754985) (lf 66527500754985)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 123159933182042) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 8412679167994082541622) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573102740) (lf 7969759126551875895304) (lf 990910679573102740) (lf 990910679573102740)) (lf 974951)) (node (node (lf 117108525670547) (lf 7896107269240841109532) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581241) (lf 7896161332227578953792) (lf 1581241) (lf 1581241)) (node (lf 122610245066907) (lf 792714903646765076) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)) (node (node (lf 6862900449933387776138) (lf 123158187737128) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15369543875) (lf 8634058127770183745620) (lf 15369543875) (lf 15369543875)) (node (lf 57731139264581) (lf 8781695104366632828964) (lf 57731139264581) (lf 57731139264581)) (lf 3277145)) (node (node (lf 55528357437477) (lf 8633941012189639344172) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044945627757707400) (lf 137999447359520) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 972886377069412422) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 109960223064104))) (node (node (node (lf 1400971) (lf 864776894657396764) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 9150639002936354357302) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 7969876220142187741192) (lf 122609976631495) (lf 122609976631495)) (lf 1693419988130267224)) (node (node (lf 152837888065559) (lf 8486466129995403804700) (lf 152837888065559) (lf 152837888065559)) (node (lf 4362575901) (lf 8634058116775067467840) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 828755799991205910) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 88521223397517) (lf 1026937269984591912) (lf 88521223397517) (lf 88521223397517)) (node (lf 1468229558448218178) (lf 1035951073959657558) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1892455) (lf 8560181054193896308774) (lf 1892455) (lf 1892455)) (lf 3408231)) (node (node (lf 1035923583015338118) (lf 1008923975818592300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 630578719991365640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7315742765) (lf 1035922481624170540))) (node (node (node (lf 927837191354269830) (lf 1008900885000323100) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12282388627) (lf 8633977048683239768122) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 8781695088973470040072) (lf 123709622509781) (lf 123709622509781)) (lf 761917)) (node (node (lf 12416458903) (lf 9150638988642703196188) (lf 12416458903) (lf 12416458903)) (node (lf 175926223011872) (lf 8486457146985404858440) (lf 175926223011872) (lf 175926223011872)) (node (lf 1008928926708973726) (lf 828753601639006240) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3506491)) (node (node (lf 1302683) (lf 126458870415400) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 8634112174264247173210) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 101166881570864) (lf 135805324288167) (lf 135805324288167)) (lf 3424633)) (node (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7969669054559328321544) (lf 1728595) (lf 1728595)) (lf 17181819112) (lf 1053944576715079738)))) (node (node (node (node (lf 1335443) (lf 123159530496084) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8043681236124437119030) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 8560027915313891016712) (lf 48933972254741) (lf 48933972254741)) (lf 1859795)) (node (node (lf 14161207443) (lf 8633913981795782049820) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8634103149472806371386) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189259) (lf 972878683977744396) (lf 52233044189259) (lf 52233044189259)) (lf 3326211)) (node (node (lf 32437539397651) (lf 864793387331960872) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161633475) (lf 8634112164368642523208) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 8781397866791225835556) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 11208532131) (lf 1008908582655574060) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527523827993837576) (lf 137997836746760) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731139051561) (lf 127555697705040) (lf 57731139051561) (lf 57731139051561)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 125359359090788) (lf 11074183301) (lf 11074183301)) (node (lf 95119165653132) (lf 8412697182392592056374) (lf 95119165653132) (lf 95119165653132)) (node (lf 48934106488855) (lf 792708306576998408) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 14295474325) (lf 8486403079600620503068) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 8486457142587358347328) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 972878684514615316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490077)) (node (node (lf 8043618172539877081226) (lf 1116998268757737512) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13490495621) (lf 1053965472334954580) (lf 13490495621) (lf 13490495621)) (node (lf 107598678076773038304280644) (lf 7969786164642314584102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539291)) (node (node (lf 11611185285) (lf 1008916279237083180) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 138003608961118) (lf 1663051) (lf 1663051)) (node (lf 59930565173291) (lf 999917870841004112) (lf 59930565173291) (lf 59930565173291)) (lf 119856096297000))) (node (node (node (lf 11610988677) (lf 981870486713860124) (lf 11610988677) (lf 11610988677)) (node (lf 11879702701) (lf 8043645209526441345082) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 891787498379329544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136904835801273)) (node (node (lf 12282224791) (lf 8412697168098940895260) (lf 12282224791) (lf 12282224791)) (node (lf 12953542815) (lf 1053965470992777280) (lf 12953542815) (lf 12953542815)) (node (lf 14832803997) (lf 972859988790345750) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 88521223348365) (lf 981902372551442472) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007083520195) (lf 8634103164865969160278) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 8781695105466144456742) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 22542605918217) (lf 9150548925446248644652) (lf 22542605918217) (lf 22542605918217)) (node (lf 14765605060) (lf 6493920521460625080328) (lf 14765605060) (lf 14765605060)) (lf 201218077835366) (lf 123157517230134))) (node (node (node (lf 663565) (lf 9150359765465805717532) (lf 663565) (lf 663565)) (node (lf 12013838485) (lf 1008922877246472250) (lf 12013838485) (lf 12013838485)) (node (lf 136904298930391) (lf 828747003226963980) (lf 136904298930391) (lf 136904298930391)) (lf 2105565)) (node (node (lf 10805747849) (lf 900814488306286632) (lf 10805747849) (lf 10805747849)) (node (lf 12953526433) (lf 8412679177889687191624) (lf 12953526433) (lf 12953526433)) (node (lf 123710025212121) (lf 8560081971703559094304) (lf 123710025212121) (lf 123710025212121)) (lf 3408193)) (node (node (lf 1826975) (lf 1053967664244621352) (lf 1826975) (lf 1826975)) (node (lf 40136939708425) (lf 1053967672163516516) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 891809488611885104) (lf 131407143297191) (lf 131407143297191)) (lf 3539321)) (node (node (lf 1342130966965346338) (lf 7379535399074901999670) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5704933395) (lf 6051252706886319079432) (lf 5704933395) (lf 5704933395)) (lf 17181769904) (lf 981890281211904064))))) (node (node (node (node (node (lf 1106053) (lf 963880280480464968) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 9150422830154240180278) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 7305631303900850290696) (lf 14295916691) (lf 14295916691)) (lf 811091)) (node (node (lf 663585) (lf 1008906382558543900) (lf 663585) (lf 663585)) (node (lf 11946721428) (lf 8486466146488078221370) (lf 11946721428) (lf 11946721428)) (node (lf 123709622493385) (lf 828752500785184780) (lf 123709622493385) (lf 123709622493385)) (lf 210014640652382)) (node (node (lf 14564139157) (lf 1026915279751708712) (lf 14564139157) (lf 14564139157)) (node (lf 1597507) (lf 8412697192288196706376) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 7305793446681575456800) (lf 123709890961569) (lf 123709890961569)) (lf 3227973)) (node (node (lf 15100813471) (lf 7084369473998944649260) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964745) (lf 9150639028225121796196) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 972885284000301124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 123159664713814) (lf 1409392645) (lf 1409392645)) (node (lf 90671650296583557193433100) (lf 9150485880549023481910) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 102762974726248130400518164) (lf 7305658325498614562824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 958565)) (node (node (lf 46731190509587) (lf 8043645193033766928412) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 7896107289032050409536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625000986) (lf 720657309608706068) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178773)) (node (node (lf 87421711769747) (lf 1026922976333217832) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 8412679184486756958292) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 7969786163542802956324) (lf 15504007363) (lf 15504007363)) (lf 3473749)) (node (node (lf 12013854883) (lf 7379562415175108132908) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 1130491476795719692) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016103) (lf 1071978769453793374) (lf 16712016103) (lf 16712016103)) (lf 981870490002604060))) (node (node (node (lf 1368199) (lf 1117018061242564708) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1035951071812173878) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 909828288926007304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781943)) (node (node (lf 117108525670533) (lf 1008922875233206300) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550758555) (lf 8412679173491640680512) (lf 12550758555) (lf 12550758555)) (node (lf 6241869909) (lf 972858889278717972) (lf 6241869909) (lf 6241869909)) (lf 3309863)) (node (node (lf 15944730714125) (lf 1026930672914726952) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543813) (lf 9150621005030519259220) (lf 15369543813) (lf 15369543813)) (node (lf 128108474425541) (lf 101166210482214) (lf 128108474425541) (lf 128108474425541)) (lf 3375461)) (node (node (lf 1368103) (lf 8043735273822407524396) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 5903588682303826657288) (lf 15772278987) (lf 15772278987)) (lf 13355929156955920744490) (lf 128652189450280))) (node (node (node (lf 1695883) (lf 6715389547731715719196) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 9150449853951027707962) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 7969903241739952013320) (lf 1777753) (lf 1777753)) (lf 1153058409375531192)) (node (node (lf 118209782210711) (lf 1035951070067343388) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565600006318) (lf 8634112159970596012096) (lf 105565600006318) (lf 105565600006318)) (node (lf 123710025195735) (lf 828755800259641370) (lf 123710025195735) (lf 123710025195735)) (lf 3424567)) (node (node (lf 990879889489084556) (lf 1117010363385823272) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023044291) (lf 1026943874973335642) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777123) (lf 101166478917674) (lf 131407277777123) (lf 131407277777123)) (lf 3359091)) (node (node (lf 26940786647049) (lf 9150566939844758159404) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 7969660047360073564168) (lf 13893198023) (lf 13893198023)) (lf 16040911023) (lf 900822189384204346)))) (node (node (node (node (lf 1597573) (lf 123158725189704) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 8043645207327418089526) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 8781370829800298774536) (lf 14698569923) (lf 14698569923)) (lf 2056439)) (node (node (lf 1812127763) (lf 7379535384781250838556) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289702) (lf 8486484160886587736122) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16711885013) (lf 8560036924712169029644) (lf 16711885013) (lf 16711885013)) (lf 2105569)) (node (node (lf 14564139145) (lf 954863182198259752) (lf 14564139145) (lf 14564139145)) (node (lf 13356277955) (lf 1026943873765376072) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564941984) (lf 8560181050895361425440) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211591)) (node (node (lf 123708011454621) (lf 1008906383632285740) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120437257) (lf 1130488177992351752) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 999907981276201030) (lf 57731273498697) (lf 57731273498697)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 1053959969877868630) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 9150539923744552026166) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573217476) (lf 8781397851398063046664) (lf 990910679573217476) (lf 990910679573217476)) (lf 8121147495)) (node (node (lf 1220755) (lf 8633941003393546321948) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 8486403099391829803072) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 828753600833699860) (lf 121510733439179) (lf 121510733439179)) (lf 3211543)) (node (node (lf 102815008776339) (lf 954868679756480552) (lf 102815008776339) (lf 102815008776339)) (node (lf 13490495683) (lf 1008926177526235220) (lf 13490495683) (lf 13490495683)) (node (lf 8634112179769926238370) (lf 891802891542118436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424599)) (node (node (lf 8338730055520019054755) (lf 1008911881190506540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595131529) (lf 138001058578458) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 8560181070686570725444) (lf 15638241481) (lf 15638241481)) (lf 1035913685531148316))) (node (node (node (lf 109960357789828) (lf 774704900767809564) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433767) (lf 8634103147273783115830) (lf 1433767) (lf 1433767)) (node (lf 122610110881943) (lf 1044936277747367944) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466164312)) (node (node (lf 152835740327954) (lf 8043744272225569259548) (lf 152835740327954) (lf 152835740327954)) (node (lf 4094124077) (lf 1008926176184057920) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 720658409120333846) (lf 14832853205) (lf 14832853205)) (lf 3522857)) (node (node (lf 85837127663780156267462668) (lf 963886874261880872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56629748359235) (lf 8486484176279750525014) (lf 56629748359235) (lf 56629748359235)) (node (lf 127558718603428) (lf 1071957877524906022) (lf 127558718603428) (lf 127558718603428)) (lf 3506533)) (node (node (lf 127005875298467) (lf 8634031084182186917932) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509461699) (lf 6493884492663606050824) (lf 129206509461699) (lf 129206509461699)) (lf 1126030764498567338) (lf 123156846141484))) (node (node (node (lf 1433759) (lf 7822194192156302082076) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 1008916280176607290) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 1071931485487497224) (lf 66526426865737) (lf 66526426865737)) (lf 958573)) (node (node (lf 12416376981) (lf 8634103132980131954716) (lf 12416376981) (lf 12416376981)) (node (lf 102266796621982) (lf 8043735289215570313288) (lf 102266796621982) (lf 102266796621982)) (node (lf 122610245099679) (lf 8560262112390119358490) (lf 122610245099679) (lf 122610245099679)) (lf 3391803)) (node (node (lf 1319071) (lf 1053962166686400552) (lf 1319071) (lf 1319071)) (node (lf 8486466154191170060422) (lf 8486529214475047567450) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 1071957877793341482) (lf 131407277777095) (lf 131407277777095)) (lf 3252619)) (node (node (lf 10920940892388331929636) (lf 1117015864433901612) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714439) (lf 828744803935240200) (lf 16040714439) (lf 16040714439)) (lf 16040927409) (lf 1026922978950807610)))) (node (node (node (node (lf 1204363) (lf 1053952273296474184) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 9150449851752004452406) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369477) (lf 828752500516749320) (lf 48933972369477) (lf 48933972369477)) (lf 2056419)) (node (node (lf 14161191059) (lf 1008908581581832220) (lf 14161191059) (lf 14161191059)) (node (lf 16577405111) (lf 1035951072080609338) (lf 16577405111) (lf 16577405111)) (node (lf 16711885001) (lf 8560081960708442816524) (lf 16711885001) (lf 16711885001)) (lf 3227907)) (node (node (lf 972878685320429704) (lf 1035927976698888232) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13624729795) (lf 8486529204579442917448) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 7305658340891777351716) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 2617548835) (lf 7379535393577343860780) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 138001058430984) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273269289) (lf 1044946176573243466) (lf 57731273269289) (lf 57731273269289)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 1026940571136852058) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 8486466144289054965814) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 828759097586614280) (lf 1761367) (lf 1761367)) (lf 974935)) (node (node (lf 14295408787) (lf 8043681221830785957916) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 8043735284817523802176) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 8560081965106489327636) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 1026926274868150312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 9150566961834990714964) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162520133) (lf 828755801064947750) (lf 59930162520133) (lf 59930162520133)) (lf 3359067)) (node (node (lf 11611185315) (lf 9150449846254446313516) (lf 11611185315) (lf 11611185315)) (node (lf 8560262138234951729288) (lf 1044926380867649574) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1044943972181082182) (lf 1925227) (lf 1925227)) (lf 109960491499560))) (node (node (node (lf 1663115) (lf 900805692213231644) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 7379562422871689527354) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211661586583) (lf 8560172030501967134728) (lf 118211661586583) (lf 118211661586583)) (lf 141303956300009)) (node (node (lf 1252047979033059346) (lf 8634040082585348653084) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4094009373) (lf 9150566950839874437184) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 999900282413105174) (lf 1843421) (lf 1843421)) (lf 3326251)) (node (node (lf 86322065875085) (lf 1035944469373550632) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468229559387750471) (lf 1053965472469172310) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 61029942616135) (lf 972868784883367974) (lf 61029942616135) (lf 61029942616135)) (lf 3457383)) (node (node (lf 1035927981061849222) (lf 8412679162496524402732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624713357) (lf 8559919828922833928200) (lf 13624713357) (lf 13624713357)) (lf 7315693613) (lf 1116987274916986924))) (node (node (node (lf 106505) (lf 8412490002516081475612) (lf 106505) (lf 106505)) (node (lf 12550824099) (lf 9150485882748046737466) (lf 12550824099) (lf 12550824099)) (node (lf 119311441764553) (lf 666609716033650700) (lf 119311441764553) (lf 119311441764553)) (lf 1711431637323710524)) (node (node (lf 14563942551) (lf 819749693805658152) (lf 14563942551) (lf 14563942551)) (node (lf 1441187618913386528) (lf 8634031099575349706824) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926708908190) (lf 8560036935707285307424) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522875)) (node (node (lf 14966579355) (lf 128657893703720) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 9150621008329054142554) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 972878686393663536) (lf 128108608413863) (lf 128108608413863)) (lf 3449251)) (node (node (lf 58827831877675) (lf 9150620983040286703660) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 828747002958528520) (lf 5839167571) (lf 5839167571)) (lf 140753462165680) (lf 900825487650652224)))) (node (node (node (node (lf 1597587) (lf 123159530528852) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1008916279908171830) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632900) (lf 8781388844198808289288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1859763)) (node (node (lf 12013756563) (lf 9150422815860589019164) (lf 12013756563) (lf 12013756563)) (node (lf 12282290327) (lf 9150611983537613340730) (lf 12282290327) (lf 12282290327)) (node (lf 52233044189211) (lf 1044936278015803404) (lf 52233044189211) (lf 52233044189211)) (lf 3449251)) (node (node (lf 50031738724379) (lf 900822184887795752) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 9150620998433449492552) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 828755800930730020) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 11476967587) (lf 8412553061706957799468) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485877768) (lf 1130522262853320712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 130854232637520) (lf 66527500509225) (lf 66527500509225)) (lf 85771235426332))) (node (node (node (lf 13221666949) (lf 126458870685798) (lf 13221666949) (lf 13221666949)) (node (lf 96768634421388) (lf 8486484158687564480566) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641470535) (lf 7969786148149640167432) (lf 52232641470535) (lf 52232641470535)) (lf 16712130791)) (node (node (lf 1220741) (lf 8633977032190565351452) (lf 1220741) (lf 1220741)) (node (lf 1414163272303001642) (lf 8634031095177303195712) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 9224371956933029609626) (lf 7305793440084505690132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522845)) (node (node (lf 1286173) (lf 954873077803057192) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1117015867118256212) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 8560081975002093977638) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244383)) (node (node (lf 15369347237) (lf 8412616112101741101100) (lf 15369347237) (lf 15369347237)) (node (lf 181425458995266) (lf 138004280049768) (lf 181425458995266) (lf 181425458995266)) (node (lf 61030076604459) (lf 1044953867785797712) (lf 61030076604459) (lf 61030076604459)) (lf 15033491496))) (node (node (node (lf 11611119757) (lf 123155771621404) (lf 11611119757) (lf 11611119757)) (node (lf 12953460911) (lf 1008911882130030650) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002144061571222) (lf 7969885227341442498568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153058410315186392)) (node (node (lf 14429708439) (lf 8486484144393913319452) (lf 14429708439) (lf 14429708439)) (node (lf 12953510063) (lf 1117015865776078912) (lf 12953510063) (lf 12953510063)) (node (lf 1810589) (lf 8560262110191096102934) (lf 1810589) (lf 1810589)) (lf 3457325)) (node (node (lf 121506840682637) (lf 123159664312360) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393167559) (lf 9150611998930776129622) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 828759099868315690) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457387)) (node (node (lf 57727112241189) (lf 1008926174841880620) (lf 57727112241189) (lf 57727112241189)) (node (lf 13557596300) (lf 828743704423596040) (lf 13557596300) (lf 13557596300)) (lf 16040943847) (lf 123157517262902))) (node (node (node (lf 270345) (lf 6863008536317934354460) (lf 270345) (lf 270345)) (node (lf 12416491669) (lf 8412670162993851039802) (lf 12416491669) (lf 12416491669)) (node (lf 15101272279) (lf 7969687071156861091852) (lf 15101272279) (lf 15101272279)) (lf 17181917404)) (node (node (lf 12416458901) (lf 954857684640038952) (lf 12416458901) (lf 12416458901)) (node (lf 12953460897) (lf 8486466154184659615816) (lf 12953460897) (lf 12953460897)) (node (lf 123710025212065) (lf 891813892027105312) (lf 123710025212065) (lf 123710025212065)) (lf 3440961)) (node (node (lf 1318945) (lf 1117018059967332392) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 1117018066946818148) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394310) (lf 7969885249331675054128) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3187075)) (node (node (lf 102816082665643) (lf 7822257256844736544822) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 6125039683181291503624) (lf 6107619411) (lf 6107619411)) (lf 958515) (lf 123158188318784))))) (node (node (node (node (node (lf 1138821) (lf 963880280748900424) (lf 1138821) (lf 1138821)) (node (lf 102816082649251) (lf 7379562420672666271798) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698602707) (lf 7453205256490795139080) (lf 14698602707) (lf 14698602707)) (lf 811059)) (node (node (lf 663601) (lf 8412535038512355262492) (lf 663601) (lf 663601)) (node (lf 12349374612) (lf 9150548933142830039098) (lf 12349374612) (lf 12349374612)) (node (lf 15101272277) (lf 7969732107153134878732) (lf 15101272277) (lf 15101272277)) (lf 2105593)) (node (node (lf 12416458889) (lf 1116987273641295912) (lf 12416458889) (lf 12416458889)) (node (lf 4765294659) (lf 8486484168583169130568) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942040) (lf 882793493264105504) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260741)) (node (node (lf 123708011454623) (lf 7379517379178834346028) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259986953) (lf 9150639029324633423974) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 1044942878038360132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 123159664746582) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 8043735279319965663286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307530437) (lf 747672310303211528) (lf 119311307530437) (lf 119311307530437)) (lf 958549)) (node (node (lf 46731190509573) (lf 1008911880116764700) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526455) (lf 8043681241621995257920) (lf 12953526455) (lf 12953526455)) (node (lf 12765561280206010400794) (lf 7969714097152671875092) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195157)) (node (node (lf 102814874558611) (lf 1053944574500093992) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021381) (lf 8486466160781729382484) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 8560081973902582349860) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 15235080355) (lf 7822284272944942678060) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147913) (lf 1130488178797658132) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 1071984267011932264) (lf 15638257865) (lf 15638257865)) (lf 123155772399644))) (node (node (node (lf 1630343) (lf 1053968765702455398) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 1053965470321688630) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 101164197216264) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577650871)) (node (node (lf 14295474325) (lf 8412670146501176623132) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 8486466149786613104704) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 999880487445594132) (lf 6241869853) (lf 6241869853)) (lf 3408169)) (node (node (lf 18143888187405) (lf 1035937872303685672) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 9150639019429028773972) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425509) (lf 972878685722574886) (lf 128108474425509) (lf 128108474425509)) (lf 3391845)) (node (node (lf 56628540153895) (lf 1008922876306948140) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 6051162634893771505672) (lf 14698504387) (lf 14698504387)) (lf 13355938164155175485482) (lf 864785695783780396))) (node (node (node (lf 1302663) (lf 6862963500321660567580) (lf 1302663) (lf 1302663)) (node (lf 1499315) (lf 7822320309438543102010) (lf 1499315) (lf 1499315)) (node (lf 48934106603593) (lf 972852292208951304) (lf 48934106603593) (lf 48934106603593)) (lf 2056427)) (node (node (lf 7896026205551422750854) (lf 1053965468576858140) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565600006302) (lf 9150620994035402981440) (lf 105565600006302) (lf 105565600006302)) (node (lf 123710025162959) (lf 972878684917268506) (lf 123710025162959) (lf 123710025162959)) (lf 3473719)) (node (node (lf 990878240020267148) (lf 123159932780584) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023109831) (lf 1035951074228093018) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643271) (lf 972878685991010346) (lf 128108608643271) (lf 128108608643271)) (lf 3391859)) (node (node (lf 57727649128485) (lf 1026943871886327852) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 8559955857719852957704) (lf 14966972619) (lf 14966972619)) (lf 131407411994831) (lf 981886982677020730)))) (node (node (node (node (lf 1204359) (lf 123158725222472) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1008911881861595190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 6125057697579801018376) (lf 14698569875) (lf 14698569875)) (lf 2023651)) (node (node (lf 10134659219) (lf 7822257242551085383708) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289686) (lf 8634058113476532584506) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136904298930377) (lf 828755799320117260) (lf 136904298930377) (lf 136904298930377)) (lf 2105537)) (node (node (lf 828750302433935496) (lf 981884780365135912) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13624713411) (lf 1035951073020133448) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909216) (lf 1044923081460154400) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3260743)) (node (node (lf 15101075617) (lf 8412535047308448284716) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 1130491476527284232) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498665) (lf 1044943977549987910) (lf 57731273498665) (lf 57731273498665)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 1117010364392734806) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 8043744286519220420662) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573217428) (lf 6494019600652427411464) (lf 990910679573217428) (lf 990910679573217428)) (lf 8121147479)) (node (node (lf 14295408787) (lf 9150449837458353291292) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 8633977051981774651456) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 747678907372978196) (lf 121510733439131) (lf 121510733439131)) (lf 3227927)) (node (node (lf 120409073901723) (lf 963875879145439272) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907571876035) (lf 8412697198885266473044) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 7969885242734605287460) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258756) (lf 1130500274231050272) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835899593) (lf 972885277557784644) (lf 136904835899593) (lf 136904835899593)) (lf 94567328481320))) (node (node (node (lf 1155211) (lf 819740897712603164) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 9150611981338590085174) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 7305793433487435923464) (lf 135804250415303) (lf 135804250415303)) (lf 1693419988264583272)) (node (node (lf 152837887811602) (lf 1008923974744850460) (lf 152837887811602) (lf 152837887811602)) (node (lf 4094124061) (lf 8412697187890150195264) (lf 4094124061) (lf 4094124061)) (node (lf 1810651) (lf 828752501456273430) (lf 1810651) (lf 1810651)) (lf 3162411)) (node (node (lf 85837127663781805736230924) (lf 981901273039798312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687899719) (lf 8634058128869695373398) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 891803991053746214) (lf 125909249589412) (lf 125909249589412)) (lf 3539301)) (node (node (lf 127005875364007) (lf 9150539918246993887276) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 828739306377019400) (lf 129207314800843) (lf 129207314800843)) (lf 1126029114627145898) (lf 1026915282369413164))) (node (node (node (lf 1695903) (lf 7895981168451274506268) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 8412616119798322495546) (lf 12550856883) (lf 12550856883)) (node (lf 1549287205854937160) (lf 8560262102494514708488) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 893021)) (node (node (lf 14563860629) (lf 9150611967044938924060) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1008922878185996360) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973774) (lf 828752502127362080) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440955)) (node (node (lf 14966595743) (lf 1117012562409111592) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489772093574) (lf 8634103167064992415834) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 882806693846089776) (lf 131407277777063) (lf 131407277777063)) (lf 3375481)) (node (node (lf 10920940888539839889416) (lf 8486529189186280128556) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040845519) (lf 7305586267904576503816) (lf 16040845519) (lf 16040845519)) (lf 17248936113) (lf 1035930177937129530)))) (node (node (node (node (lf 1335435) (lf 1117002667811340360) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 7822320307239519846454) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 7305649318299359805448) (lf 51132995625029) (lf 51132995625029)) (lf 2056403)) (node (node (lf 10403111059) (lf 8412553052910864777244) (lf 10403111059) (lf 10403111059)) (node (lf 12282388647) (lf 1053965470590124090) (lf 12282388647) (lf 12282388647)) (node (lf 9150593986187843240136) (lf 891813890684928012) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3260675)) (node (node (lf 972878685320413320) (lf 1053942375476805672) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161600707) (lf 8634103157169387765832) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 7969741127546529169444) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 2885984291) (lf 7822257251347178405932) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 1130512367248523272) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 118759604551760) (lf 66527500738633) (lf 66527500738633)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 1117012563684425818) (lf 11074117765) (lf 11074117765)) (node (lf 96768634470564) (lf 9150548930943806783542) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232775721031) (lf 7231916385199915925512) (lf 52232775721031) (lf 52232775721031)) (lf 974903)) (node (node (lf 10537312389) (lf 1008916278163341340) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 1008922877649125440) (lf 2039993) (lf 2039993)) (node (lf 120410684874907) (lf 891813891221798932) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 8043618172539944263818) (lf 1035933474257109032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14295834821) (lf 1026943874570682452) (lf 14295834821) (lf 14295834821)) (node (lf 59930430971973) (lf 828759099599880230) (lf 59930430971973) (lf 59930430971973)) (lf 3391835)) (node (node (lf 125905692565667) (lf 7822320301741961707564) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874296258696) (lf 138001058709546) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 61030211084363) (lf 8560262136579375169606) (lf 61030211084363) (lf 61030211084363)) (lf 116557292929064))) (node (node (node (lf 1155085) (lf 954848888546983964) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 7822284280641524072506) (lf 4362477613) (lf 4362477613)) (node (lf 135804653068487) (lf 8781532959386884407304) (lf 135804653068487) (lf 135804653068487)) (lf 136905775456473)) (node (node (lf 12282159251) (lf 9150548916650155622428) (lf 12282159251) (lf 12282159251)) (node (lf 12953542839) (lf 1026943873228505152) (lf 12953542839) (lf 12953542839)) (node (lf 15101304989) (lf 1044936278686892054) (lf 15101304989) (lf 15101304989)) (lf 3375405)) (node (node (lf 121506572230805) (lf 1053958868151468072) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468229559387742274) (lf 1117015867252473942) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 61029942616103) (lf 1044926379995037734) (lf 61029942616103) (lf 61029942616103)) (lf 3359083)) (node (node (lf 1035927981531652230) (lf 8486466138791496826924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832722061) (lf 5903624711100845686792) (lf 14832722061) (lf 14832722061)) (lf 1957999) (lf 900819990092513334))) (node (node (node (lf 270349) (lf 8486276978811053899804) (lf 270349) (lf 270349)) (node (lf 12550824083) (lf 7896161328929044070458) (lf 12550824083) (lf 12550824083)) (node (lf 14564384981) (lf 7969660049559096819724) (lf 14564384981) (lf 14564384981)) (lf 2105595)) (node (node (lf 12416376969) (lf 837764092583575592) (lf 12416376969) (lf 12416376969)) (node (lf 1441187618913386528) (lf 9150539933640156676168) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926440472734) (lf 7305703374689027883040) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3350935)) (node (node (lf 1302679) (lf 136354475212840) (lf 1302679) (lf 1302679)) (node (lf 48933166964805) (lf 9150639022727563657306) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 1044936280431722544) (lf 127008828350631) (lf 127008828350631)) (lf 3473785)) (node (node (lf 1342104577746755618) (lf 9150638997438796218412) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (lf 15973810352) (lf 954868683447631936)))) (node (node (node (node (lf 1597603) (lf 1026937272601968724) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 8412616117599299239990) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632852) (lf 6494001586253917896712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1728691)) (node (node (lf 14161240211) (lf 7379562406379015110684) (lf 14161240211) (lf 14161240211)) (node (lf 16577388711) (lf 9150620990736868098106) (lf 16577388711) (lf 16577388711)) (node (lf 52232909905947) (lf 1071957875780075532) (lf 52232909905947) (lf 52232909905947)) (lf 3514795)) (node (node (lf 1270046982634954770) (lf 954865381221548072) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8338874188302428700867) (lf 9150639012831959007304) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 7969759141945038684196) (lf 15369789635) (lf 15369789635)) (lf 3375445)) (node (node (lf 12013838499) (lf 8486340038001930223660) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147973) (lf 1130525561388253192) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257893) (lf 999917876880851032) (lf 15638257893) (lf 15638257893)) (lf 900805696709787676))) (node (node (node (lf 13221798021) (lf 128657893941354) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 8634058111277509328950) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470487) (lf 8560081958509419560968) (lf 52232641470487) (lf 52232641470487)) (lf 16712130775)) (node (node (lf 14295408773) (lf 9150485866255372320796) (lf 14295408773) (lf 14295408773)) (node (lf 1414163272303001626) (lf 9150539929242110165056) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 9224362949183415074970) (lf 882786896194338836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211559)) (node (node (lf 18143888236565) (lf 963880277192015912) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 8486529211176512684116) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678058756990325784612) (lf 882806693175001126) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3318163)) (node (node (lf 125905692565637) (lf 8486403088396713525292) (lf 125905692565637) (lf 125905692565637)) (node (lf 181426532737090) (lf 138004682702958) (lf 181426532737090) (lf 181426532737090)) (lf 13355938164705535475786) (lf 125353386082344))) (node (node (node (lf 774704907278172292) (lf 1026906483658653724) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460909) (lf 8412580091001303466042) (lf 12953460909) (lf 12953460909)) (node (lf 9076770979996205891734) (lf 8191246156226359771144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153058410315186360)) (node (node (lf 14429905047) (lf 8634058096983858167836) (lf 14429905047) (lf 14429905047)) (node (lf 12953510047) (lf 8486529200181396406336) (lf 12953510047) (lf 12953510047)) (node (lf 1826911) (lf 7969714100451206758426) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 121506572181645) (lf 1026938369496236072) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486189767) (lf 8634112172065223917654) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 7969786166841337839658) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3285391)) (node (node (lf 26940786663433) (lf 8412697176895033917484) (lf 26940786663433) (lf 26940786663433)) (node (lf 14765605004) (lf 7231790284410349322248) (lf 14765605004) (lf 14765605004)) (lf 16040943823) (lf 1026920779927552054))) (node (node (node (lf 401417) (lf 7084369465202851627036) (lf 401417) (lf 401417)) (node (lf 12349489316) (lf 8486457139288823463994) (lf 12349489316) (lf 12349489316)) (node (lf 136903762043081) (lf 7305631306099873546252) (lf 136903762043081) (lf 136903762043081)) (lf 210014640652382)) (node (node (lf 14563942549) (lf 963864884028997672) (lf 14563942549) (lf 14563942549)) (node (lf 106115288670369) (lf 8634040106774604464200) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490649) (lf 101165807829024) (lf 141302345490649) (lf 141302345490649)) (lf 3522881)) (node (node (lf 4362346525) (lf 1117019159478976552) (lf 4362346525) (lf 4362346525)) (node (lf 57729796874311) (lf 1117019166458445926) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 972874282441506864) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3219847)) (node (node (lf 129204361732267) (lf 8043618185729653817398) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430150867) (lf 6493974564656153624584) (lf 14430150867) (lf 14430150867)) (lf 974947) (lf 1026926277485690944))))))
set_option maxRecDepth 524288 in
private def p32507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a643624b95975e2e5278bc19b03853c561d083da9e27037422f4f1186c2117a787c04100620132786c5a700993c2e24885109e130e9c026421184223bee33c83de9de32ebc5c7808517352eee2508bba97733bc477d82f905492ebe03f8081177201f45d74f07809e01541ef4bb18cd219ac54442e78c460b9a5d7cbaf048619ac17482f91d4e2ec2782c6790cd219dc333850d16d217645b347198efe1c62781c053047e01ca780c1db1bc93aae334866707a701541e94bb38c2a18343338bb28eb31d643c287930cfd2ece12285e90bda160a108c23f04212ebe0b6807f00fa2ecc5d78eab17613bfe199854e976705dc5d94e9984be3a625d9c06d1d162eca77ec0c708611d9e3c287670c152ece03e808117653bee335824317553be635786b685270a4c76d4ef7848a17a2382c76d0e091c4637b87108423013c333866b0462084277ac2450be53bce1978df09d5b066c75640cd811a0332778c66b1de13a460228e909de305cc777c24305d13bb676c81ed0d961dda76cc6231db10bde168825505ed393e15482808d93393c3644eeb85960bc2774c46502213b9e3c986ed8f0a1bb2772c23504c11b4602782350da13b8e3b986fc8e7f06bc14246998e7e1a62770c24103a13b7e3278edd8cea1dc43c287828d971d8c36540f588c603d422c469f8d3e1c9a748c2411d213b6e33582f905c93b66315864e9daf0acc13f4ed58cd60b92769c7930e6f1e1439b4ed18d5e1b4a73fc5d70be91bae5d286eb0f2239fa767c2510bf11dce3ba87729d97028c14047218f0a1c82750cea11d953b3605c82809d97186414086c317593b261788e679cce1baa5d5c17305d92ea62c58de4974f056c181413b82e204ea5d2c265057d2e361fb8de889e713cc5c64ba387de13d2361c0910d852e865d28ba7174204fc5d14ba7828e05045d34ba597522eac0a28ba49d8b19ac76282ec9d8f0aa417246cf8efa1b3a750c66b05523a82762c2a705d13b0e17782e48d831db43604ec18f221baa75fc06f05d93af6041807f171d3a2e33586190c1a05b474582a505d937a630586751bd21d9275dc78f0d053ae63118e770f1f19d46f4878e9d6f1d14351c6a30f1e1a0a75ac53d1d3f182c74f87448da300dc02f46bf83323a5c0fc86bf0efe1b42759c18d06053ac6027802d00bd3abe1f384f89d2f06640e4413b80a204ea357c76d0d5d056e027815b1d2d1aae3be86aa9d5b0934022829103a13aae33582f905220b92754c24d05491ad63bf86b48e171df43854ea782da19ac1218ea585fa0ba209bc051026d3a8e176824306053a2e335816d05f60ba2361c1731d151ac6358875f0d853a8615982e48d4f1dfc3534bbf9d420acc5df4ea18cd60b941548bbe9d3f1e443b24e998cd6199c0298e989c2701547094e9d8f263a6e3c28758827719ac334813a9d330924108413b812e04ea74bc03500bd3a56335806700d20bb2749c045049a3a460cd81d09d1f0114126819b03a53a3631586811bae1932745c66b0cd23a26028813a9bb70fac27c42e78c56376a172c2e700da0b92743c66b0cce09442f48e8580de0ba2741c3370dd3136421646a18d421ba2740c1a5034e188234fc69f0ef139fe37c82f29cfb037c1524e7b8c5a16443264e79823a052a73bc62b0d0538fe71f86ea8d3b1dcc34e8e758dfa0bc2739c25305e139c613382809cb705ec72d82e89cdf190415586609cdb190434582af0cc139ae06f845e9cd3385c0104e678d461be2732c19d006e070a731c6370d05398605c8e589cbf0bcc1478e5d8df21b863c886e09cb701c427b4e5984d2395e15b82809cab16c42f94e5387fe11dc728c4db017610ba727c69d0df9392e1598e4a9c9b09a4725c0c10501194631186509c93133c33e4e478c7e120c722c68b056a19823b4c7690c151c8e3ba87229c8700ec0e14e418e721d0c37947358f221cd271fc7910edd38f62d8865c8e571e443954e3b84ba01ca71cc01b003a14b271bc6151bdd38d6123820e9c6713641a083da9c63133c1e583da9c5f18dc1464e2d8c4e119c1fa841c833f067c0ce82c89c570b24029819d0492083a714c05507ca0c541e94e259c4a319c1bf8c5c9c4f1a243324e25872631ac1c18c5a859319ac164439387260df46304e238e1e38863af86b09c3f0dac2b8c5670ae2188270ec26904fd386e032806b0041386633a87490eea1e1a70bc19f0342188222dc64308b6011c1f2836a9c2b011c1f283689c270f9c1e94e118c7e13ba707c5f30bf60914706c3ef00e5382e04a84109c1313541ef4e078c1e186c22e4e0582de13c2701c68b0cc9380631e86629bff13541f14dfd80ce06426fdc06d032137e6020804c9bef01041d6804c973f02b40da802088c31184308845a89e72e642508b9e89df13cc03784ee9beb1024205861f1be209fa6f9c67505e21e0c3c286fa9be307040dc80209bdf137433e4ded894637ae33a87351bd31e443c04de7834608326f2c6230c9e14f46f1c7710e8f1e143a34de18c2e377e26a867c9bbb188c31585830b0e16242eb8ddb8c9e37663408dd78ede37563c8878e9ba71a2415884930cc1374604f81349b9f186c30885830afa093c0e84dcd8c4618c43284dcb880610140104dc984ca371e16582bc9b8b0ff42514dc3958611ac5544dc1946211ac50e4dbf838e07b2326c6230c99) (ReplayFast.packedGroup 6 0xfc0104ff78a4a3fd632286209fe705c404b80e69fe30fac1b74fc187ca3f02351c6a31b993fbe26e805d02d13fb612182ec9fd7124c7134fe9911e0b4c52b4fe78a2a14f27f2c7510e893ad628a8eb49fc7124c26b850a9fc3132c7d94fdf856e3b327eec2b3031e1a447e54fdb89ae062c7cb4fd989a619f27ebc4d31e913f56269842c9fa719042d58fd18d0e197a7e7c40709753f3604881329f97097c1814fc98c26395a741c4011d053f1e12482ea9f8b10042164fc385960b027e0c31506d53efe3a1875a9f7b1a1c7d74fbb8d0e19f27dcc61d0a9d3ede39387869f6b05f42854fb38d1219f27d8c4cd080210ba7d7c6670cf93eb627084a89f57175c3404fa9880210c27d3c1bd05093e962d6854a9f4709a41424fa180ba0f8a7cfc2b3050d3e76267805d0256059a7cac4cf0c5614741e584b91f2a17227cdc34108613e6606f864708c53e5e34685109f2b175c26f867e9f271dac3ae85c49f230ffc2174f8f84ce0a0a7c6c4df1ced3e2e1a0854e9f131a443358dde9f0f08141644f8589be12ea7c1c4cb0cd23e06346867c9eff1e4c3414f7d8a3a17227bdc4cf079612e27bcc4d11eef04ac25d4f758a4200827b9c7270ef21942391c723083d3dc631586511edf18ac351c6a30edd3db631586509ed709241744f698d1e19f27b3c0c508613d96290851f00413d8e3ab87809ec3100425c4f5f84b601ca7a3c4c51e8d3d7677182f29eb7031c1424f5985660c0a7abc2050b953d56261867c9ea704140b146bd8d7a19d27a8c51d0a993b7676e864c891312245db4f4f833a083a7a6c7730ca13d2e28b85c49e931a4433e4f4787ee129a5d5c249058a2eaa7a2c4cf097d3d0e1e9830f1bfd3d0629185c89e7f135c0b44f3d89d6101c25c4f3b82e2025c0994f3989662eb279bc4910a1f143c33d8508813b027413481329e6b380c71381909bef00cc6fb4f33880e132c27284b882a302440b5815102653cc60e1826b05011a660998137013e12e20e4c69903913cbe0bd84f68dbb14ac36e4f2d809e059a795c319062e1882794c4d507b53c9e1fb84a29e4b099c13f4f23873e0daa790c04302ee01ca78fc5f10cf93c762f7867c9e3739741784f198a3a152a78ac4d90cf93c3614482ea9e130bac782c26f05913bee16d80729c1b05ec7064ef18a46173a23ac47507fe3a0a770c30706a13b6e2ef80729d4f0c4c1a44e0d84a2383274cc51d0b9d3a561f583689c7b05ec27c4e35819e388434b4e259d821e0270fce170385385606786ab0d49379e20d80a89ba30c341494bbf84d20b225cfc3ed061a0daa3c8c6ff0ce91e3670c85408f1715241a447898cea1bfc179478589aa0642189c313062218823c1c25105d51dfe281867c8efb1a1c3324775874e3c3a3b6c0471c3d116e22d845c8ed302f45cf47638b1238923b0c0411e191d7e0238f0887270e541c9453f8c4a14fa2a0c6250a8110863138420884b189c21244238c4e108a20fc627083d193e311864e8ca7188c329441d8c4e10722a1c6250a8514ee312853a8a7b189429e47498eea1da2396c7750e591b963ba86e48e871dd43a447178f0a1e0a36cc7850db11ae63c286b88d2b1db434a47018efa1c5a37fc7010dfd1bd638086f48dbf1c0436f46cd8e021b3235ec7010d791ce63a187388e4f1d0c39347158e861c5235dc7430d751d763b1875c8eab1d8c3aa47138ec61c4a3a5c7630e951a6e3c8869a8eaf1e443ab47518f221d4237bc6f70ec11d0637b87408e131bdc38447338ebe1cca349c77f0d2519d63c686748f0f1e2c33a47838f0619d23c0c7810ce91dae3c486748ecb1e1c33a460b8ed6182a34dc7650c15000e34d80028d2f1a5c00146958d2a000a349c69300052eee0228ee09773014c71a4bb78d0e38f20e8c04503a1172e33385ca83ab01140ea41d3808a074a0ebc04503ad08560298214841b014c106420f80a6083a5d8c0531bcd084e0298212897719a425d45cf8cce173a25ec669097912fe33484be897319a425c436b808e0daa073c04301cd017e027805e8b9b199c2e645c98cce17225d6c0511ba104d6028813482670144099413980a204e2260c66909810db6023836c86df011c1b74369808e0da2026c3bb00992e8618a8e14973b2ebc5ce4b9b975e2e6a5cccbaf17312e5e5d78b9697272ebc5c94b91975e2e425c5cbaf17152e265d78b888dbb14a401046c58ec61b72279c63f0cb90dc63488dde8527011c1b8421182de13e209dc4f509ee101c25f404d8c321834026813b17710136335821105ca3a6410884f305263b6c121866b05da2e54016817b1d2a3a9c0268bb1177e3c1430a860d0afe3c242c342939d42090c3358211052513ce5d68ea1048619ac10882ed02f63b6c75386790cd219dc333816509e61b1446f8ba10206142c5b446c58cd60bb40bd8bba89e72ebc27986c49763090c33582ed00de19e478a8bb2975b084476d8bad042219e47538ef11db6090c33582ed02f60b9433b8bb70a1a097c3348bb103ea2772778c2430cd60a4e176817b1db62eea108c2930c1a186410882a50c323b9607582808e3b1bdc38e4293972a0846108866b04860be4174806700c20a4c33c86190c2a185c5c78efb005a3b940268101035a0284010832d07b52e3e7538ef08d8b2ebc5c78ea10cf219a433381651712050446f46998006)) (q (ReplayFast.packedGroup 6 0xe346d94db7808e01040828c432186438a696c59121f934a65f28db71a5e201442080470082206c2368d291a5a331a694c373008e01140208105188635041cb8d8f0f1634a43de4db7900a21045f28d2f103611b46db810521c536de023804118ba362c022827d1a9f43b43de4d2f81822f92696cc5d1b1632be13e90ff195d331e02380451aa2431c6a74caf9a5e0e546964ca999520e541cb8db6995336cc1cc8db497cb2f940238ca580822f840408cc097cb2f941c0838719922f941c08ca5198e0dcc1bd8385070232fc662806b00ce32bc65490cf0f1532be0228caf21ff076c3de4ca597ca0e141c08cc7198a140403e8ca4a1fb165c41e90db10712f960208bdd17c60df45f28bd7821602145eb50fb97ca0df45f150f989f643de27f867c8d3f1a7c32650f586f23142879c5170ba214f2878c51b0a9930fe30d860f08bd1de661f8c2a8e2b1c543bc50ef8a2a14ea876cd3103b635522c2c68f213516062c2860f0b0143ae26c8f90a1d343a41c8837b1b1d43a66c083871b0d439e6c490e586f6360a3c5c013000a1e2a871c0471b1135866b0821b1ae143862a482350385437e3048603088943761ec867c9f3713647cd50db8b3e190c85550d98c5619fa86bc3cb0b91435625a84f4a1a7180434150cf88ee13da85dc4db1df93356266867c900b201466a90bb0cb6433c2468373008e0104009800521a6310c86590c2a1a70dcc0208013000a0e041ba90cb188143468618c42a19f335424a880ca19b011c0208c4306fe3132860c0470082302c1bf8c04a15b1ef441e882b215942ee860806900ce0adc85d82eaa1830ad486050718baa41c2865c5ab06914306860808110094326035806709ed430666a806b00ce010424190c097bf011c5ef8381071a32f25efc04700822f841ba8bde8fb316943ec50c387020e346c042af8c820abc83c4d3987ea107266ac7bd21860ad434586610c7a42bc66a8d38a187010c02082b7022a044c05c8dfca15f190415590ae9a7301148618d489a2b34540f28d38a18f011c022804106fa0e5461250c5901a119c41250bd83b2076c61e4cd58fb6071c41e482b8fb620f40e387bc900b0adc85e80412186312c85e90c30086011c23080451b3e363466a8d49070a10ec4028bb70c7a19043ecc82b0fb2071c3dc50c380d6019c023804309ee13d431f840708bd430627b8c4aa17f19a472450bd890642f4033806b09ee196c6cc50bd856e42ec033806905d6019c035848309ee42f424a90790c7a203441e834f104942f60238d8ca17701a4033804500861904152907904de0ba285cce63216f0bc485ac6ff0f3530fe0ec8c3ea1672ff40f08bfe99e3078c0f58cf0996b08bc1304bdb996a2f6c0f18caaa1633ee413f50af808a010c13382a4a15b011c0228595069e354a855c047008a42a628d85829a53011c0208c4303b634a238dc61b0c3e06b2382c30706ee0d421dec3bd06521c1438d4cfb87da0daa67accfb03be33d2013c027032e087434a86d303f112ce2598e88a14f3a040e850a59bde017a091c4a10245035604680d4a1470c7431050a1893204f415d811d026e2fe237bc4cf07863cf22edc1f90daa1bdc2ed509f8ed61d742df509d8ee21d1c29d509b8cd619f284cc3ff212f191c3105095864a424e28b853aa1230aa473847598eb216fa847c3cb07c141d628d9074a11b191c22c508b8cf60f141ef508984da02d4142508780ba08e2842c32f067e0082841c5d505a206cc12a822ca103121c7d84ef180aa014c778507f8bb2157a6a6cd351a8616f46a6507d838e352a83dc63d20f31a2c32f507780aa014c30785cea0eb168c2a550738a9a187413f4c8f8446323a838c1b30a8541be051841ea0db015402884d1097941ae30f828088f711ec8144ce189aa3c1a63dcc7b043a3382834c18f0605419e6ea8680a0cb182c831c7270839418626e83dea0bf04745d2505d8e2e1dc4329505b8902117281bd0370ce940fe0278053207d4166242842c8fe7013c02884db018e059a3f6c05500a6174c2ea87f31d321fb282bc4d308e63e4282acf4d0ec9414e032806100aa014481884f70979414628b853ca09f018c03082eca09b0fdc20f504b80aa01442668401097d15962b28620a093137c73150478906411634390288de31d7437850438ed61d2c29d50418eba170281fc1bd04753d8e7b185c08f1f1e3c340503d809e014c12f8238a03f0b3480f503b823a07d467250358c6240d281cc6ed0dc540de37a8ba4a06b0a3c32890338d421dea818c05500a240be20384be9cbf0b2c31882651cbd40b605c8160a0571a7c20f50298c7e19827dbc28f04c60a02391c7230ec93b767db841c99cf188c76e4c83828a320a65dccbb19ce051464d5027848e068c0e950258482406a811c5d32043176438b87932025407e2e981f50f023b0415e41a9835206ac310501d8c4206ac164501b8336074a791c30d1e45406617f8260a02f0c2c2ad8356a02b02f414350138c661a02808c16d00e5403e0b78072a01b36141c68d96a0170fb41b75009847e08bc0ce820ca00f378c327500585a20bca22bc40908ae0c643104fff80863ffa7bbc4071eed400e28b8540a00300fc7534ed39da612927ffc04708c13ff612182609ff7090c1754de78056379a77cc053049201ca08fc089028a047c77c80ce9ff3) (ReplayFast.packedGroup 6 0x48c1c08d7300ea048c1c08041172a011c8738c9907b23c7a35acda51b2616f46b442ff8882033a091c12305fe011c0408d8885ff1ad4091804705fe1e843dc8d7d072a35ea3d0c10b0d691e163c2838d072236d23c2cda9072e36b217fc2ff008e01045cb87851e3e011c0858ca88f0b019c26e87848d6b048c02386b50f7233dc5e8804700822e5c3d08d0d1e3e0f645c54bd1808e01d463f4b8b9a0a0e3468447b980fe048a3d0c3971a111ad603e81228737133c1ef430186f2028c0218041021d05760ed8d2282470104023837918860e6c0918c05010a316a091c0470082048c0858c5c8247019c232812308da05745c5830109aa064415c8840860301040238b970cfa0c046fe85030d123ffc417415d89ba011c0208b9718b60e4c78f80871871048e0208047008611940518067001e1f843dc8bd102462fdc09a81530221048e020804700862fbc05187e10f722f442328089172e01ac06786ad0d6a05745c587a117ae30f440c8823086604741ea8c59024619f462f85031c0930f6023804308c219f418085031bf92f5e023804107b2316c1c48c4e8f431e8c87587a0971701040218465014604420aec041008e010c5f78089019e1ab435386b50f722f4423280a3027a02a4090802b189e0f5462c84a118be04440208047172e01ac033815d0cfa140c27a47b98082011c0218bef01122e2c5fb8e150f712e2e0128041008e010c5f7808900ce003c09a813d1c2a02a23f0c465008e010c7d8881908c2139440d47b9804a0514054439b873601040238b970e2b1a346ef46598a96142630d843088870d045c5439b8082011c621804317de142462e8373002600141cd865b0cb212341588bfd069242ac856439b8082011c1bc804317de142462e8715088610d40518373092e21041cd832109b210c420087b887370e6c2ce87bc8e2b011c020843500d6019c27b8c5e8737193438a839a8a1310e4235880510810de61bc8509008e01043f08db718851f8628483790fc22f5a61bc5eb0cf9300e0238041180630241ba8c0497fb011c0208bfd189e316c1c58c6097fb2f7462a837518d52f961ba8c2697c730dc1ba8c3a97c31a342864bdf808e0114321858297bb0dfc87a4bd780822f7c5f147ef89ba10c21bccbd7071a1fbc1bc80471b1204146604bd78fde14241bc80471b02041465e4b8b8a36152a3f7c3810a12011c87383790a120dec1c08105197d14262848379020a1fba400c0450082309c0428bfc8fdf20040208b8b0fde2f5c1c38cc900ea31d41ec8f1f00fe32ca5ebc04117c5211e085816890031fbc1c0850906f201045eb47ef808e329428487e1820a0de23e8c7d110021fbc42387e1106307d46e447b989c220c2284c04106f2142465c8c4701fe01f467f45098a1201041bc838117ba03fc0428c008a130de40238cb701fe01040238c4300fa33f21bcc50906f2137c0238d8d17c230f43dc8be5195e331a3dcc4df187a3ffc1b980410f7243141c2837d086e0ddc40c842b18a11ee626f8fff008a010c6de83811aaa336c13e84411a62076c3dc4c3d81fa143a284c3790082431c6c68be11986142461e808718cd142666284df1ffe10dc2844cc5808e010426f8fff008631745f784390a1314244124cc39b1a137c7ff8047008633146638d0b072a33646bd84391985342e02380fd00fa342a284c0fd0a11331626f8fff008a010c1c283811aaa336c6bf84411987077c3dc47d985621f625f0c04717c233146618395198133161c2838119892f86023804121f62f826c6c0471b1a434c1c283811b2d434e6c590cf872a3622863c0470082431c2f8854519521d8c6304545808e010421087630a8a0df463550c79a5e19f2210c385084136f626f8fff008601045f9844110492f9626f8fff008e010c0208c5d17de10e44124545808e01043b18c6e88430e041c38dbc86f30de426a842106f21a342a2442188420de45f28d8d1b331a346cc504d9ede3b626ccc4d501fa14426c6c0470082310c624837d188d13fe0208d2f172510862108be5008213fc0828c4a89ff2f941bc804109f613fc0828b950cf934be03580450082004c7558b99809a2e62696c4c5209910865d7837917ca43e42104d2999fe0e0467e4d079a0a0e046834421808e10840828d8c88430e042104545975e19f2210c1051b310de65f28805108234a4210846506f220f41a785910c5a209432687710e4215141bd846508ee206c21284c901721e9a2a2c42117ca0414402884106f220f42c8842108ca18b4326876f1baa34a402280411842156c33f437988421194694880510822f941b98047008a004c00283790b1234b421484970692190c2a285870bae3a32696cbe51a52108469780411a5a36de6208375188d34b65f2810508410de66978805008234b40828c4d06f23102696c84106e601040828429189a34b424b4d2f900a0dcc0238013000a34bc08290e90852125c86d83489a5f0dcc00980051a5e10a42cf83489a5f0e04023810521cd10866978d29100a2104020881b08da36dc2108c5306ea319a210c8051082206c23680411b6e011c19087630ca61dc43b787211baa434c2104db7900a210440d846d1a520dcc1c083871b6e36f46a7c78b008a353a6dbc37b1b670e046d74d29900a21045f28047008234a4697881b08da36dc6d5cc5d1b56))) (q (q (ReplayFast.packedGroup 6 0x2fda664c6370d01331e0c0807280d701ac1e94cc58a3218b43b38cb6998737ac7a345018a021e52660c40b004132fe2368b10997b0ce483a417182e2025c09a4cb98642153a65bc7710c9d2e2e3158b8b0eb532ce1908422995f008413b8421881618821c9c421072532a6454859910a532968068c489933174456b4c8387d21c423c8c01100d2085217ac79105e9171e28c85d90b8d32061928e2c98ff16c42fd469f8d3e107263ec03f07c531d63ae87970d0131be7ae8dcc98db0d140df854e98d316b419c83b298c705ac0394c5f84be1c4262ec34507c5316638b8c578ee23b62622c62b1bc930f612585f69007000c4014c278c4a309a61dc5d91529309e2e885171f25308e3159054904719ac85246a38c6e1a8a1ccc3991045047e2c5811e877b0c241de4c0d99e233d2604c59320f9111e31784468f170b3c3c54bdd870e2f72603c5d121293016267908e9807062c7f14bff848640425fec3fd1f592fee34685fa97f3134c82c4bd789a22f5a2a2c1750a8913c60ba84f097ef13747d04bf38d1e3f2a5f8c5d120052fbe2688f7689ff01a4021804109fe01147458ebc896705d4259447b8d1211ea5f4c0b921212f960168df897c705d479c4bb1848e2ec25ebc12b09792f4e0958bd18976187c1644bc587de092c0394bb9890a141a5c5c7730c9d08a636c822890931204230482f8b1e06cc2ea8fe6848309040eb46c78b1e06cc2ea81ef1fce1d1c3634823872a355a40cc19b03a9201630f82a490030fbc3f0c17b09e91f667f482cb059e22823e1c2cb059e228a223c46907ea111a180c3011906337a3dfc4d3085d1ee6323864506d91d8e1c08784884310843b14393884231ac1c98c6e88431084654445388a6376a259c09f09651ede0ce81c28f47100425d47a182ea3f323c5c4c71cf11dfe31083130e3b149c01047118d1e17e2359c2c905d91a5e2b68cfa8ab7068c5dc415d9a2a077c0ae454587ce435227dc68707070adc32f43798a520f242e4435789ae3e020e4c205046d065612081d2824700e402f411f8c5a145484e864e804b206c23488248007010c0918003004a047c1c2838119b5047e021804117e60df45f840a989ba05a2012c025000602a4021804117e2010c020810b010a2fa2054c1230006010c0128381021601f4666402989b210c2002c4c507ee1072001c025000a02a4085880106f2048c01280050152047c27d854507060dcc085808900820d5c24384d50ab6301c860800306161e2c78f834f17f62ffc014819503b207222adc11f000a0de40918025015213ec042854486af048c1bc8025000a02a408f84fb0a8a042c2ad843508ee0214001c373011201ac0348041180e4304185878b17f600a40ca80030e221c7480b8357077e30342a985b50bd1156e09188250882048c1bc8025000a02a408f84fb0a8a0dfc3dc4545821601042a2838302160224022804118c6309c6048bd306160f640418c3b0ab6033c359871106ae156478f8c6a8ab701041c18435088231a486483d921ed13ee002811f01520094085804107aa13ec03d854580ee302227dc0a9000a0094085804117a602145e244f1896a04d21c1c06900ce3b1208fc1230152010408f8be3000a009408580831805047e02080a9004a00140858c0309e2048c02080a906f200940028bfd0bda1a5c1c1855b0cb62f74697825301120c1c78f85450b3e047c22082ff1c460d5a08fc12306ea02a4002804118d213ec08f87bf064a13643db411f86f2048c054811f10811a5e636837518ad151609180a906f20094002838317fa196c0858c0300822f74129855b0f86212408f84f1810a314208fc089060e00ac76c87770d9607c40ca86971c42047a1c1c04500822f9461140a982460014012810b015201f41c083871a1e2ebc78f807f19f102a60918025000a0e041bd810b008e01f468383d900ea3202002c123000a0e141c080a90a8a13541c1807f1afd0e0e5d78f1e8603051c09f8c7c823f0bfc82640a986f20014091838106f60e1405183730a8a36bc0548d4f0086011c230806b00ce047a054c123000a0e041c2837b1b5e01146aa854506f2028c1b9806b00ce20942208dbb09e23ec43c590ff1a6100160918379014602a421d80050602209208fcfb109e9001609180a906ee0df40208c51008a309c2a28379087600940518373023e0e0c3ec8013000a415c865438389aa01045cd80a3008e010c41781110efe118208fc12301520ddc1be804118a213541bc83830876028c023804308da1f8408f84610a07137c826411f8146019c0218041001e20644118111031610bc3d1813521422fe408f8bd307aa318c2508de10a0631a2356c2f30d271bf4280c7731db10c06023804308c243ac26f8805103611b442040a986f2028c021804102220c0426a80a88603019c01282fb00d23c3401282a90fb502a60208b9d1f01009609183790082001400887a1188e0dd48668c41010e30d4054802500522f3c8708c14815301043d0837306f2010c5f680891b1a311c09183751882021c61a85010d5a1a9c18090cd008a3084054878b182a0654349830b188a0f5403d8bce815301040218bed0112019c20980a9027a121c17e81908a030c043d080410246311c1bf8d8d06f2010c5f6808905fe312c28087b9900a413442047a182460e041c38d9b00fe) (ReplayFast.packedGroup 6 0x378e0d98de30ca5456e1348e7aa2b3162c2cc8972a2af16648a851558ba2278a8a9c5d50ba227328a8c64d1bc7378c8284bb78e8e1c848288bb7083d453e31a83fd09c23b4e76986828153030c02c80a8816f134409583c7016d0ae62d882b8a29b09dc87b514b89ba3eea7b3c6870c820aac7b34bb781461cfa23fc63f08fe2eda8a4c32107c1451e0d7827ea28b11fc331477f824e01443358269018e1dfc2184c7598ea450e28b85c0816f02dc88e501d8cd6407487b512189a204ac7bc84bf02f6448270cce19212502de05b805902cd1b1e0e386c6a0831dac28b9040a283071c2af513f866e445289ec6fb0db2089a89dcacf05a2277a691c6251a45444622e845f07d613d283ec24f214d3bce0958ef29f43174c83e4013802604ac1348ef39c5639ee05c82849bb337643284cb3898a0fdc142854f014632ca6dbc4091be132fe18e8ada95e710241ac831e863b0acc7664013863a137419c85ad07b6004c1348efd1c062bcc7d08fa50a9a049c7794b8b881218822e3c3bb07b50c7618e849b8d1e428218ece61063a171c59e89c716762cb455b8aef0c4644f42e982d10b3e2ce424d8b8a8b8f39842e38b8115b627ac3158cbf0d3f0b447a689750dfa44a22e3ce610b8e2c0c5b5913b0b3e44445b345c7898a189c26e91410c5636dc89685890b3e171c5548ad908da3d343ca91168b8f18ac1fb84c50c4e44fc2e989bb13d211b473d8771198a171c89c869ea27f1314313914308da44fc4dd51438c5613146738f4d05a21e5488b89e89b6f131431387fd0f9a203416885d31b6d45064f68add1082174c168912d0f02167c6ea911716fd44fe1688c58a27b200c896513b800644b6134912d024e380c77e8af30a9615341998df0a2730eec19083daa26f1cd42524e038186070414242b9892a0ae470151358562198a7e3cfc7059144ce3198afc9ea7042c7a951318336160a897c51b1b0143e608c90f89f4316b48968fa104ea09dc8424695849e07420fbc361076d065e0cb86950da607da6c0c3611b0144b68968e2b0a993fd628d8ff4a23f137c84e495592aa16442c9893c95e7148428f911e8d3f1824301869e92ab2bcc2ce895498bb137402c8c5ca25b187429090f6a25713145b5512984aa0bc2893ca2908da2872892c4c51599448e1e183daa2430f9c27b4011802206b410380729c67448c8908e32a2472c8c59e846b15dd4486234846d15f141561b485809dfb014400b90f69c672c4c2338b56863b0d0418e4d0d8c46415218ec4db063a100477e431d89b638cc18e8f8b04d206e40e080c71c563434218511fa23a008409390f6a23b09d413b80209e5b0144796511b8c6218bc50551198572199288bc5d92025445626d80bb091610ca85bd0b70d013e862a58fa10aa1444e27090d8a22317642c882e68937164476c8c590ede375424d909ca21f160c2bf910d87da0da218ec61b0639442e08c84a6a1f305f40b14e01892a380218ec4d9068210c4009861d0a420c7487b83d3012201bc87c8134a21323b42ea8878a13319ac84c510784aa3bb2882c5191705440e32285270c41440601a805ea1ff13845ab50fd96d6131c47450fb89b201641a183e2a1f3136402a8cff00420c3c1f18155086143de1648249041d43d62cb892aa13309bc84c50ed89c22d42874c3210861439e1909006a1c7378c3264b8b8b222e2c6f550e18a36167c2a550db8c86188286ac5d10ba621d280bc5d1202d434e1f485f6a19b0bcc85a8e62a197133420090c9807e00ec21850c784aa37ca862cb37138e20bc4a84e9d8bb237ac74e9012a1832cb426388c4a15b1a7432750638bae094c2fc4cf199e21162803c5d1200e424a603c5d50e2d1d361928c0720c61d3246cc4c911b142960e885868a6714cc6f450a3898a2da246cc4c511b142863358deea13f1d0c37e4fff82fa143a2e3c51907ee189c39b8e9b0ece3d1c7ff85c6a13b1764319867ea12b0fdc76e508f8366379283ec2d10f0d41662cc89669fff07cc7ff50178ba626ba6bdcef51af540361f485f2a00713542834fff8232098c1644fe98b6212543324fe38ea21dba7e5c7550ab92ea628a862d17513dd62a8854d068a3dd277acef50bf53eb685b8cc89def3bdc2fd4fa18c3a38aa7c0c645054913ce24184f29eef12dc3104edd8c4e3b727b3c5a50cbd3d2e190805707c53ce62d385fa9e1b165c6034f098b4e17ca762c48f176d36363168d8c9d7b175c2fc4e8b84a617da73cc5d719912f4e2688bd29c5b0fd420f4e238636428a70ac6870b5617ca702c67b17a137f62348b509b7b01c46de4deb8a3217642df4ddb8b123eac2f94dbd84c2365a6ddc253046d36de23690549b5f378c3294dad8b4e16026d2c51b0b3e15326cbc3e90bf1364e2078131097536362c5864e9b03190c2be4d7f8cd609bc7fb4d7d875e00cc1db4d7b87d217a26b9c1351e11355623488ce9a9f18ac3198b829a6311a45aa4d2f82e604d2691c5170ba2345670c853c9a1f145c2e8909e9a1b0c6c04f8e1b07a5342e31e85869a1316742c889789a0f047445c4d058c6a138475d4cff89b20d0c7b3475b8eb61d0c8494cfd82a2142a67cc46b16a9205e001881699ef000c3fa48138006204a67ac17305d101ae19c8bf68027004c0354cf18c3615f266fc4090041336e2e88f4a99b3037c4244ccd8642)) (q (ReplayFast.packedGroup 6 0x3b340d78013041607cc1ea8f7d007209f419985d7009e015c8e3917b0006205c3d987f50c560b4412a822520ce1b5a0afc549239a057c14251ef800620328f3cdf1239e479a8f6c64504e618828f5c5fb23d33bd413051e781620a028f2c30d239d478e8eb8f7ca3c3095411251df84aa07b28eec37f072e310a8edc647084147665f482e4a3af173c2f0820ca3ab153430e851f0a420a148e9c0b10041474673d91cf84d609b40104c238c46308a139c27104e547362f58e870cf9472e8e5810f01ba3a228e5c0d9021d46762a48e7a998b188c6624beb880e4672139c2730041110661c844117d51ece00187b2a393093c0e94dd98c56376278fcf1f0a99471e0108073030204940b151c5866a02ec8e1d089050a09ac01051c19542176454f51bf859631ba8dec0c7050d35de6268d7703be352a8ddc647081609cc31051b989b6372c01080b3085d46de0b4816703023a228dac4df0a0146ce0de823c9cfb191c73e51b180ba41828d7c0b9050d46b656e8ab708da2aa28d5c18b0a1d29463198a50a3532c8c2708b2ca34f1b943ca51a589ae3eca049c093012a1882595c62b1655468e26d8847085d46860b682e8a323464469b81e31869467e26e83e0a33b134425c519b8f7a164c41e519984ca071c717519792ee071c5bf5195881e12ea8c9c4e901ca118a8c8c1e103d630828c7c1bd0a9d140628090d89df70b6477d518d8c5610663129007083231628c5c3eb076d461e8c38e08a3130f7c8c3cf430782384a8c2d18508da11a457f518595ea11ac5945183954611ac5595181864a38628bfc6430afd45f67f98162a2f7000c3e4515f83e6457a8b9c0fb076145ae3198b60a2bf0eec2e25151861a0db289bc5170b7d376e31587710f26376c32651218b4e11e489e50c78c8a15fa837c3f707ea2b02828c4911f2d3e8623c8f969d8b19047624ef3a26e1e025f7c01310771a3441d4b2b8c6a18dc51b483b89ae426a275d0b50d01095e26f8be0816f0fdc1fe8b2a8027004c730825716fa13ac05b877f8efe394c5a8477f88d63e8205bc4eb1de6095c0098839107639845be8b371bfa13145b2812b080e3d1405b905089d709a412b80131de62fbc2758b6509862dec41c8e6116fa031c1428e2b0c5619443b78dd5222e2de48378b5107fe190c67f877ea0df375431584e10d052fbe134825700263bcc59b84c516ca04ac164855b21ee06ac7308b7d0c562dec328876f1baa445c341868116f2137c2eb8f7917ae2fbc308915f1bba169c5d04ef384d23bca82cc4db085d3e8689f8b0c9de7095c0098b7b13ce174c7308b7d0c460c7456b89711ceb0b4486344eb89d63bca12bc26904ad32fe51484c514712ff632186210e3b149438e469f866e0f6a12bc2570c5639d45fe89eb197e031c26d869f08ca3e442198cf9066e2c42275c4eb22413bf688180209de710040958fa122412ff612b8e75018e174428b862b050a06bc6f285990b2e136c5fe87710ca21194219833712852ff612b8e75018e174428b862b050a06bc6f285991c5604ac08c84db0e8e1cdc5f8832108620ffc4b3895d0b8e2ff273ac31d1cea27ac2ea8b3b04ae189456d82d11de611a45aa8ecd1dfa25d4851859918b13bce4f58adb05a22cec6118ef3214539d618e8ecd20b239d423285170ba2095c31580b9050a06bc6f285890b2e16648ac89431266254448182d1098a11a44ae8eb906c20edc26f80f71091416628b85d104ae18ac05c8285035e38ac6f2812b20b13bf6335812b080e3bf487b82c9052a06a273ac49b09ba39d412b85d10c56189432887710e8e1c8439b906f01720a140d78e2b17e20464190915112a2131461182d1120545468b58ab6a0df17442cc915722a2271c0d784c507ee41bc1424e7584ae45cc3158e74a2f313844e9517789c23dba73ace7513b945ce315812b09a20b240f99172a2df18c48b650df866210c2828c12b080e13ac7d0ce2b203a3bf414a827e9ceb455c4b3472d803e070a12bce6104ae031c1428e2b02562dac0d784db1702145c8b1917716ae43fc31a872d08ca10cc1908eb70a811cb6730849b15ba095c06382851c5604ac73081af02322dac5c0916322ee3e843398b570c6a0ff487f84db0a2e27b4312801312ee45bc12a86110c3639d43a1872d0e9241445f8882f21be16241908b7f06960f8c2c180591e2d45de0638285035e136c28b884107fe10c4190803f0a821d146ea911716fe190c3bf4fa184ae136c0638e61170227b48b190ff1f42126c56e51758c1212928abc5d10366455a8b6c5170ba245b26d7cdaf0a7945ce32887710ede3a6c6ea8cdb1cee0eec26f84bc9dfb04ac8b98bee89d73bf40958e2b21ee0b242ad84eaa2e713b47e35121880244828b8c5d122a145be0d7866b08620c8401f8bf103861d1470b8dd50c521a0a7d0c62505a23e843b287390e8612945f883f321d145b62cc908ea2d7171c7a3516185d60944126858084af095c730801316f913ae09582c903560b6c5f784eb002144f61b083ae84af126c73089ed22c645843128add227a44ac16882571be544f673089ed15ba0b44134916302560b240f989770366095489e82f0a2d31b6437d51678812149486d516588123fda8b1c5d50ba227da8b0ce611679457e134901d0592186c2ad857ea05740ac329515d8b3224323adc75b2285) (q (ReplayFast.packedGroup 6 0x3f1a04fc19b1cf9003e26e800f08ca204c8708da50b3e00fc04f81b9018e10bc79686112156372a04fc81321c2369401f851b0b3e003c23284dd007206e46478e330c862f7c19980b9108e1514796912d013e48a46f8409f8172347c0c08167013e44422a2c16902ca02c42a248479b4a3bc44238c911be134761338ff69027003c23284dd1026031c217861706ae47bc6ae4813801e119426e86c30072323c4098fb6991f1a341ab86670cd246242834813801e13743618039235a255476c877b0dfe204c8f78ed90ef61bfc3b886ed0a3a0f8c1998c8f23c247c4173817d0bae05942e581192455323e1348c911a3a323a7dbd1ad13da0b4405c8be902ce05a4524811902fa18dc80286fb0dfa1be437686e51baa2e945288cc909be175c7db91f31f823df400991c09f6f032c0798fb69027004c409817d23e247828dcc1f51f8546762f0921d0bf1460e0fa82269c13460c234846d154936f62728fce9a5734ac64e821d1ad5003e007868d0d8600e46ff8e09066636f47558deea2f70d3c4b24e0383e604641604d5f8cce0d5a3ebc21905e1003e00786c309ba00e406381690fae357626e80c71e5a33dc40b80391aba05a267bc4310c3633da6aec347238a06e48f3810b237133de40b84310a9e10146f84817866a100c21847d782fa33dc8bd881700060b446378be90fad34a62ee85ca9007180c34144218c861082007c4dd0072003c1f1454580a20082007c545001e205c36184dd007234a41ef8803244248b2694c3450666137401c854907be01548e84545801e205c26e80391aba211c2a283e2908f14746d2859f0bba475c2e58bb1244515166ae84dd007234a41ef83450cce147401c8055239e211c8ce854d1be2479c05881670a8a027c04b845b0c420a543244d5d89ba00e41348c911c0635748708da50bba06e40928f7c9abb09a468e80390d8613746489225191d347602880530591323e1348e030a3a37c401091d5041647342e547d19aba323c68e400f8072137490f800f0fa21b0c7b6877b0dfe480c1ef8803a1a648b23e8c03909ba1f44401854907c1204e05c81689007003c00986c31cf6099c17247d189ba00e43e8854907c51f461dd86c30b12194c3b88e9b0dda167c00780131cf61874135826d04ce153c62e8125102645ec8fb87d0824b0154903400f8a3a487c26e80391eda1dc43908d5f0a9a48dc8eb805510060f1400780b10bee059c2f0812500e548de7b687710e4232441ef88038a3a152c190854d00aa0c3c1e588031be1357e7b687710e421374333867d0a3a00e42f585cb1efa014c1f18c5d06f20f2c19085491006474268fc0b9236d211e05c88471d99324609380b102cd20263348808990f321c6af8c93043a3492643cc870432088c6484c87990e086c68f522b83e63f0a404c273212d200e4018003000a202290fc4dd0d8600e490f92212456489c1ef52358172059a919c06304c1489e913922da45a48c628f922f8666152a916c05507a648a46f88f74a45701a41305229816204a40b352278be219f4755922586660f8a911c58122fe2e828cac1292329425e2039096a0ab45fc82a522180e2098290fc6c30a3a098490ec23f048a172a90dc6671bdd486611f820ca42f07d415e5215838e2b42909c2691d9925564aa846d161e164c4a1521180da0982905c6ed238d1b0e3478039241619f40c486c2a41f067410946c382ca1b0c0b4520b8312482a906c2690501482e24d84d100720c7405c826d02c248260b98e88a40f0c3c0105205856646ba8f0ca6d08da29ea888c097222147664a881c71671208e04480ce807300e43d9c68f09ba19f430c831c82bf092410a4039809e00e40af84db018e10c430b861b080610141ab854f23de37c20afd1d9104609a40af87b2904709a40a992068f6700e48ec866b06ae004c28e854f037247844118e3308ca09a47018be5009e1ecc40b8db70172044406e80d91f8e00840ac867d0bd60de23d9c03923b219ac1ab80130a3a153c8f085891db21dc436c87b29b6f36dc8f147b3837206bc3358357002614741348e03009e015c85085eb0b960de40f987b31be2049c90251e18cd60d5c2a5805d0a3a004a411d1d904d2057c2c491d90cd60d5c01c804f002614742a78823024e056433e85eb0b9607cc904881723c1482600981af009e015c32987710db21ecc8f0c3791be11ece8bd87b319ee0b448f04823a3b209a4411920782da2fa47e34823807247643358357002614742a782691c06481c40b88229b6f476c6db5207807247643358357002614742a782690b12380c329877b0dfe480c411d2070bd6208a903c1b91c06013c902c4dd06f2474c0b15203a2f61ecc67b920185a244a28ffc237059217c40ac909a94a31a0c7318a509aeb31246ba81df1a8d127e3768767093e0afa8b5c63522d547f62088095050147ee73e91f9849a074a2f4c2510bd147de2e98deaa3eb0fac1b54e8580e23a128f9c46508c238ca82ec62320b947c616582f2a3af14747be85cf033a475a8f5c2cb1749478e1339096a38f0b345d25067878e0f6a694c51f003e0f248f147f59a5230020afc1bd1cf500e68ec866b06ae0f5401c8da502be08cc00985dd1ef9057e1ea866b06ae3a6402e801280730f548ec866b06ae0174009851d1efa177c2f085cf04d2057c2a691eb0cf6) (ReplayFast.packedGroup 6 0x154027833907b9451615b91449957078c0f58caaa4fb132c33e4d0f8c4a343a7e8c6130c3a15f26b0c04f00a608e23c2c589070e1e125e5d27d17963584030806305d53c1631e8fd09ac31624157927e9a23078c0f581e91a21325e031806125052f1e02980511e09088e6b08c968433088c9438bc704322f32943c21b043a304a942c495056e1992941cbbf05d14a060e18822979719045e5519b8c82466a93fcbbf209d30be02a80530b9d30462148348979716248cd4bbf80a601445df4223979630441118c2ea4fb3384421527b8c2609fa284c4d9068214247c55279912a132453d4133803a10347a28133097149de8719092a48b165c92252758462090c164817300e529e653c84c7098a223a53cc893099229e2939ca89098e2252938c8a7098e2b32937c66b0cd22a3a936c05300aa3a620dbc521036e3e2a935c8e7098e2da2275c4eb23e149a670e920d0076495a933c47909ca141a932c18f092d034604480d0a4c706342854e9f9d3e14ea930c70b0e05410e28a90429c33174470c525f8c623d72122c2450be549762f285f4860f00ac183525b8c6e0b3c3c752598a46172a92bc2050416070a8a0c639228149560eb82410be9494e1558fd29ce739cc11b4dbb8596372417881f31b7549461658df2a49f06cc879524d849a429a258c31b09620f4a3d0cf450f4212e28c1c2cd23050a5e31085871d020a5a925c20105910a5e126829703a1492616882f0a1e306bc6f250ab84d609fa819c1bd21e134f626c83410859349e8558020848b0fbc1224d1987962f5a60dc6310b26306c8198ed89837071c8ed4a6193622b940fa8a608ef334643bc8c1a9a3334640ef81db1a4d346668c81e51a7939ae3238e6a99ab19a466a5247890e10ca922cf0d08da438a921c03d0859490613282bc9eef19ac7bb82c89a53148c694523f8122025425d523d8bba3d02653cec91b91328e26c843298ef189c2648716828331dc6518141194d32360ef8c8ca47709f41815239811a033a91bc1a9041948b60b982c50d3148ae24c813486a70c2c1a95229877612e2099c1750265489e0be8691244b134c1f2c4870a21091e36882310359068e0d1824703a10a4e1f283150525487e78b920784ce0a9c01d8280a407162c2b051ff87963d120ebc24f03ad47de2648d0ca3df037c08a51e781820a1a8a2c63f228947468e791d100414756269868d177147460568280a3370aac7e850af8a4a0d942c1502b87ea11a4815409f8552099c04f87e8a11f031c73850418c5a176433f4f018cd213447dd4ea585a60bca720c0c71f6136c626c83e2996f148c2bf48419b2e177c2e4483f8eaa1e5a41ec491235520e61538e709057131c412c2cf0e2d208e1538f24901b145c3a5875d196e14f23fec03f02491fa615491fa8fb7390425247cd8c4a41023dec46923aa3db20b5c16b02651e9e0b68ea48f47055409a47059d0207522b1c4391045140e21d870486a30c2c1a844f1812e13c2183c30706ee106c19444418a3a172a08fc4cd0f4501a60e3856280cf148c7ab404386f636c2012c2630d35000e3de8025108242bc001806900ce0baa001c0251082000c15c880c804b474441e862d233600943e6908f0ffa193c3bb876f0ef61b2c37086ff0086094c08f87db105636fc0d78502823f18b4327877b0dfe000c40685ad1072145417385d905e220fc33882d3059637943d387e904ce06bc10291ff0475010e8e8883d23ce466c316908f0c9e1dec37f876f1baa1ff4001880d004a16b441c8515008e010c020868309be047c412825905e211043388f00a3cf000c40680250b5a20e43e691d1233620f4316908f0c9e1ddc3aa86cb0ffa14542af91e70bb220fc0e481af04b207b28f3d08f00d2019c17451db84ca0a32847d1d12336473484751d78ba21d1c74d8fe7196f32dc860508f98be1f3265bc1af03e608da3e6d1d1107a000c40680250b5a20e428a862d23361f342ea908e804b474441e862d2336009465b450385e20a3416982631cf61e9a012d1d123360094281811e90371a3c12f85f4823f000c406804700862122012c003101a00948eb8838804b2094001880d23a220f4325881b023e0cdc012481b8006203402380410765047e3908003101a0c8408f866f1a720cdc40d51d7808e010463451d1808e010400191d1101a16646348838a3ab1dc43908d38a3a3011c0228003101a169c2c091cd8bae0b9a8e2c33d20e9009621a8025108117be2f7823ca33f1344914514380ba467a89bc5d1226d43062e891428d3f136434f48d991b2430263fc68718fd424e2e8909298071a246014dbd899636f28cac4d123293f162668fc49ba719046e951c1806239a2603c625180d46263128716a2d7039c1368280a25b121c3df4f5d9eba193a122c245201d3bde77b85f2a24f013c02a83e0a223014402a84bea15709cc8ed4295852a18825efd11d004202ac093840b17bd425628f83350a95418626290949f6f18ac8b54f1f87ee108a68fc17b05d11e468d0810e8d8719142c14039a24e2922007c0390d86003c78f81bd047a137468f823b0f224184913806f1ed53c7e00781bd22b53bc629081b70a993a260b58e889abb43fc5b5416182da058268fc6670a3a3c7a647c409063d2f7e06c80a09717191c5c54847847608f412d8214902707048f3418182da))))) (q (q (q (ReplayFast.packedGroup 6 0xd846784c598c463162931c4d724c5450628a9140a5f70b543b252f99dc647c2286c68d09aa143297bc34121c1380628a858d0ab935e62ca81c71aa535b62d48e00993f19a420090cb1c3d086e6b68c9f043635e297ac5d10baa26ca979c2a923a202f4738507f8a3241fa978c6250c4e2bc2977c51d001e4bb619c8fa4848b09142fd4c11807a3042975c20b0359319e2d5854c8c174b9430547c9854a0934633460b856e182c82389b88c17261c70e899504ca1a1c06089b701461f241fa863b04fe186430986610cbe11942d585a5137a26fc28a860b0e4e107c974c4c31f754b9e0d182c9049a05cc17552e585563c9267bc2b50f9709fc30986608f931f243e58625137a189c4db80c119ed36de1338db69cbb397414652e3813e3c92970c0b9022d4b7e1328766a5bb06bc76b52db880e3dea96cc1af1e494b5e303828ca5ab027c4114fab8a2617fc7d585caa5a73a0430d91fea053120c81452d18dba173a967c68f1f5d4b3620083cb0f4210c28c0c5d123014b2e28e8e8118a6301401b823300bd075e2b781d6a5930ce42a851759cee1e4c376873722ea0afa963d2c710d20b2c43352c785a20b3444552c585aa0b4c4d6529385aa0b3c4d151e587ce4a4a023c04723c94b0e02b821b0fa14b067958368a57f006c00f8f7506914af601e8ea6a5770f8c26783d307b94ae62d68f50a56f16b42a6518f8566483266fc0610321025604a8cde8de3170437882bc9dfb099c68e8efc8f173d948c746bd859e1af43c552b5812204d27dccf2b06d910ae0de842b1f720a1267bc4d9068233da959c40f081a37c2958c68d1f5d3c462408f10a1c7173c1ea823a9fb318347a44d5b9fb2165c8714213803e0834109824b06f134ce2958e809a37006c00481c298e70b3c6864c2d840a08ea3f2c1c11f451f362e887cc83d307a46ad8d3303b631ca0f4c7e5185a07a468d528d81864a32957c5dd00cd4ab6347825f0bf53b6e2f08edaa557473c14252a9868600a2953c67b07c5481e90388228507099c15480bd05054a960618284a53f037c23e9299039a4a8c94f840906ca117a951c2a91e494a7e154929f25394a8629283650af94a7e01d803102254a76010929b815a424294cc267055239f294bc36121514a56133851b1b6e3692949c30f07a54a360dd8fa2a407134c288500f85a60b2c44948b5899222d2653c05507ce403a022c045194d470e1ff8d3c9f2311dc7c8442b866a0d1c21591c2a32309b40588fa6a2670cdc651512b8bae1102859c28f0872398a81dc5a7103540460fa8265059a0af27c2d1c702323e147b84ff98b322572745c5d71d160bc27f1d20112a13f662cb85429f7b0b446034fb3840a173a770c0210a56082c740c3cb0b9d38f60dd80c90509384647484c9167936ce0108dcb06621fba6bbd12b1679344633d83da996f094480847a381221e8a65ac67b02d105860b9816099630f7471484cf07c532ae1e28f40994f066c60644ab895604d264ac2791819323611f8cb499134094748859f243d319e74081d298ab1a342f94c538a3a153a60fc3d3099e12ea60ec3751dc108561658ca6835306a410a429b89a610c2073c17701cd026e022829b0c420c4c04d8dcb0821304e18483be8d2f094434b83ed003201ca607c04100e530361898ff889630f9c2584c0b87421eb25f3c4b51c512f6e129856b8b1217da2b2c56b0ac92f665ec8db318a52f661ba837b18cd2f366c68fe317992f5622784490c412f3628a920281cb0394323845c979713741ed40d38876034a5b0cb610b3225825e4c63d102b177465b48118482068c694480b82e60b220f5c1850a1d078640581eb179a07845e441eb83c607ac644480b992a32345ea47f1a32235da3f6cc0d2166302a3f2c1dd03c630723f1c4f520a601ca3e9cbdb0fa62f9c0ef8cb08fa732ac0f08bd88ef31de43f18d110fa61de43f18d1118251f8e3bc81e703d2077460f47d383c2303a3cfc5e10be9197634386670cfa17cc3cf865d0c7e177c3e984cb1c791f4e34386670cfa1e7c32e84cf1c211f1616982cb11191eee0a490828f6b18d489947b185a20b4c435479f8f3e133c7de47af87020dd462a47ad806637e23cfc493090613ba3cec4d51f65001e003879d0f3e1eb41688bcb0f76188c5df87ed0f62167412a880b1be51eb65df87e28f3f1e7415d87f0800f001c7ec8bcb0b3a1ed4003879f207e4a4a3cfd28310211e763da8007179640f43ce87af0fa61674949479d800e2efc8278be9055a14bc3dd805300a21e7c3e2879d20761ec23cfc007177e1ed45e5859d0f5a1e7c3f247ad800e49b494188148f3f2f2c2ce81f5000e2efc8278be9055a1eec029805119ca04743cf87ac8f6b2f2c2c980070b224a0c3da528b89ae062c828480b80aa1314945869f2519001e64b8007002e202a3f8c06300c20ba23f2c7e5197a1fc23cfccbd0f3d4a4e65e87caa52302e47965281835e3e3e1548f8e901749fc81e92808f772f2c40587ba904f207423488269017133c67090528f774a4441a9283101616743dd5291979616643dd47ad97961e742c987aca51f0fd4234841e9fb340fc3d74e3f9b9a38fc6e443018d1a3f620a0c30102811ea63d484c9251b338440e47a999c21ea2945cce1101d1f163e2926d0f814a2626c8341224d0bd616582f4a50f11dc06090eaa507) (ReplayFast.packedGroup 6 0x2f4e0018bd31ef208048b946e986621ba2631c0030186474a423c00300ba08ec9b3825b09ba3fbc0b38c6323620f141e18e891f46211a744c01b04023a22863c1cd218d4df634785faa6f719ec181526f8c3e49ba759c6911d65498e26f9262a6db4db41425379818e3d6c30f87ee9de70b3c77947db859e1f6a9bbc58f21dd4dd626592b0a6e7176463a4fa9899a3ea29b8c67b0bf14dbe37f9200a6db187c21847d785a21f5c6e4536b8c623b7a9b3c05d04791a7634e8dcc9853132461445338a663b72835c0c720d61fba9b2c4c90f79420634685f89d973b2c6964bb989a62ee25dbc5d1176d41f686b861b1ef530a62348d3883cb079461444ff81824202001c00309fe1c52725c20b059136d616682cf10f531ae83e936b1c9609b430f936501823e7c15984d9086200fc01088171e611d8e3b18c6b1706166c58e4c6b8b2a163c58c4763929625f42c6897e80871d8c63580431b6941f69b58e4b04da187c9b280c11f3e06ec9b347a79e1e1e9c0874fd18c3a184c30c861f0b0641f47e8536b81820acc7388e4d209d4da601f8f3098c30b34167886a849717242e7824b246d06a612481a88f5f01c417647638ec61ebc630487d93060b5443e5367a1be00829b2c26b1c9519661a084d90cb14d8e2c78dbea6b3136c21951a78a42066c2a64fbf93a611a44e34eefa1263efc89b4d039a0601f4626402f805e37e2631c05118c5104626584d308211b7e1418df886ab38cc6d041958dbe460a066d1a71cc5010601880411bf1018644f811d154d0106020819b0b4e47e2020c19506aa4d64066819b006201040568eef00c24d8a777c03106aa066c06680ad26b20104777936380420d6c1d74eef86aa03ec0188cbd1e2e04045f98bbf1dde35829b0c8e109c2235a9afc11d229d4d66081835586aa4d629aec6250c4e2d0a9adc48526af134c21947619b9610c21aac19b0b4e1d8415483549a4f2e2c693476180621d840cd803100820a0413381d100c6093c9ab5359a12220629abcfd106b6473a9aac04f00aa0f720cac19b03294d4e0759090a6a30ff455a534f85a6348a904c0551b724bca8e4c6690c4245ce207917299833c442048cc0a2e710340104db9863634720cac195239217da5e0c46912b9033606683ad015a2f02066c19b00620eb4066800700824d4a676c2d30f112f060cd909106ab3a440e8824f0bed034e1f784f8819b3a4c84880ad26a23a4c14483ab07420dcc0cd80410ffa034c3358669178248248fc85530199034e020819b0ffa4d44749828907560e841b9935522e60144031901b0aa6034c0668db481a702149a740cd86aa1c3c71080d3019a33b21aac35506a610ec6dc53559d2600c4020819b0c8a074c0319353865a00829a8c0eb04fa335a9a7c0fb0202340a8b9c27b1819141e288816f0a0d3e5e8b98f9683f306640fc534d8a56080c2e5534b840a08e276fc6231dbd4d2620780a09c0f381c8bf4bc580a62f1204ec17301394d1e65b83029baf37346eb8cc8a68b11b44dd534380623cc29a0c2e5223a3f1a14ac27305294cfe3688286a67b0cb4785533b89aa4cd20dfc5ad037e3bc48425339840a110299bc6130c3a15fa99ac3df02460f6a8b1d16313e6174c5c25333840606b2998c3cb1e814cbe69e861b1f154cb624591329cbb3974179532b83e60b0278dcf1b233140e65d29039233138663128e18a65305d409b5317a62e1dc2993c5dd1e114c9645b84c716054c8e2408110a64318b42c9864ea63f22ec2c9885490071cec39c86f50f32200a767c2e904863b3a0dfc1bf0a954c760ff85cca633174462c50f5a63243d298dc1f31a514c662cc859d155543d687a8934837f3d940df85508fb7132408e83f70fb62e928bac11d098e45d2754c06304e6191c75453178e4234b267ec47319fa415a15fc603057d200e40182be979b18b45e653159baa404a989c61d0f91116e203845aa6232adc26488a6a61f16e40fc530d966e174459d530b9576176455e52f9a5f23db264ccc9915b5116e22d84b8a613137c7b852a189ca400a22dc4071f9e3cec22d526f8c26117a67ecdbd09ca33f20d4c6130c32187c0d446b1974a0af491c86b11d2d026604c80e6888b0ff42708444815f02bc05f8020a0ff18cc83f4f118c863c423d7c37f0f5d04ce1e38132a307174c8c152638d22498a7ecc4d51fb1470632192a09ccb08cc7324bc98b4a2f2286fc4d921bd468e12f82368f4f090c3d350af8c8642ba7b0c4cd1ec1464e333926ea31b19dc78451238ba24632881c0412381004613a8010a0cb189c832509787ce1f82528ce7714a131d62e88c74a0cf02ec8d142bf85960afa785c4cf20cd39a633490969cab191c8c94dab89aa3c2a3adc5d10eb536a626791229a1309c48814c518d0e3952268c4d121352f662cb8d08900b2e841ef44ab807639a20abc1750122055c2554395896a384a1c7c61110090dde1c78bd9070a0df41bb8c50871f36ac1ca838f0712316a1cacda9072a313a868d0d11b114c1e19c83daa0071a348014cf78d1633da39fc73f0a853e460608f9080d3165403453058b3618ec1a78515038e1582981c5ab055d37461dc8dd1076d16a62d4907a89e71a1c2795301839a06b2034c63b069e01a297fc2630ecd1c8e3138722a5fb1a4426b85109ca3121c7284ef3898e04747794cf18c86)) (q (ReplayFast.packedGroup 6 0x22ec70388b298df3fb437592f11a0d018634686991eda3dc43b8876f09be1bb46de9069174a01847b884df09a61a346374dbd89a61a6452a8c6f98de121c7da455793f6281c50e855708ca36f47f691f09b7b1be4358cdd51d6639da2abcf7125f2137c0be8a1d090e1a34269850a88b7498c34c8dbd08ca116c2ab91e11c662c3445b8aef09921ac42e88b111d2e1bd4376879b1f193a5e9208ba503e6046408e92d316051ac631188251d72137c6c6455788ca1a6450d86b10aae3a5c70490032542137c8ba8aa69d2f11947f6873d84ca18c417986ad219a397c3758e5d0df6162c2cc8439023a1bb427192410e7a1b063608e968aaf11945788aab08d22bec7f682650c621ab486684eb1cbe39742c4855709be175c06581c51c0e2c52358c465116222e444f84690d623fb60be8ed18d1a3fb2358c2650c620bcc3568e5f1cba1bec2c585990dda1ac250dc68d0d32295450d817d1fd939fe346862318b21c5c6f985890f26094c73f8cc894373acc866445b9b7a1194931869913f6220450b8a1d08d2116c50d91751d67137c8014dbda4c61a6475986311b7a19443b8876f0dda1b846ec8a6d04ca2e949209035051a06649df93b30c6219443b88623113e4c445518c73180e14cc9878ed1247136f675986991eda3dc43b884df0dda4e4c5d293bf27660464311889f154604742648aa70a6636f455253bf91722aac0bf8c6ea7271a6452a8c6f02fa14327f6c4d50a213ace4fd8a071ee24be426f817d0a1a28720c6c18d1d663fb40bd850ca4c70b9493184652687062405c82b31f3e2fcc9a18116a4c70b949c9926304ca40d406593bd831202e41598f9f17e64d0c0875263a4c629b2406c5d110194e4e9318a1ca5fb0b34603526385ca498c34784b2a4c70b949de926325fa099481a80cb01720acc7cf87a71d65498e53793bf2726498a9dfc18d27723dc29dec2e5143e06344858599277241329d6cb0309c22be27c6cf8d1b1b099431886e30ee21e4c8ed828f1db2363434081c5019616249d68b0ea77716644a153b3a7663732816c05d20594ee626f850ca76f13fc58950699baa3b0473184df20d22e92978d0cd0dd6137c834c119023d40de08e84c7206d3cee0d1922299a701746694de984ca18dc58c8af725e20fdc2628de90e2e1e0428b87931d822c7c92081f31f553cce348906888b7119401c8a19099636f42728f3308b63cec18a8460a76b3734637877b0dfe020c77553b398de1dec37f808305e14ec62eb84df20f94bf623292fca75f06249ca53ab8cce377a9c4c5d727114bf60c692fca4c711948f092632099442e26e910a9a0f341c58248b5916a4eac45853ad8bae381a3b0c76111614eae26484c715d941968328f408edb3cac3b653a983662ea29d3d3631c554e76154939ca74b164c58a50c183ea43029d1c7450eae43029d0cdcb085d4e7e7448b02a50303049404f8f81823e3a9cec0c11ce11f1605092a9004110c6218936d080a100c0dd81b500411a663e2869914a9479e8f38281037606d430f90df23a1334e26d8fb1085e10148db4ccf979e30c410e8c1498f331e4667821d19a536ce26d805d02ce049c796928d1f4606d46d9539b83ea0852728c27926d112ce26d8e510176121c0c5850b0966058a9b1c135256a346c7d14761917e11a445946cd836620bc12a874f0d9a4d8a001c0030ec12f160018bc4a393000c8e45173800645ca693c0031a4d482600192089983000c660534780064d1a635c00318d512ae00184aa815f000c05741bf800606fa14ac00305293aa60018ea8a683000c9a052f380064bca122c00304894b4600192d08857000c215529f80064a7a94ac00325294aae00192aaa567000c959478b80061e2a94ec0032539329e0018ca6a57f000c95f40958006025238ec0030e392ff60018bfc9dfb000c77e4edb80063b6a34bc0030d2d30360018c0c992b000c64a47fd80061ff265bc003196d36ce0018db2a4eb000c93a51ed800647b27b2c0031ec91f8e00187e2995f000c65751d1800647425efc00317bd331e0018cc6824b000c0924809800620222a2c0030a89204e00188129b6f000c6db4efb80063bea8e7c003239d09ce0018272a23b000c88e4f7580063dd2842c00321093c0e0018f029df3000c77c4bff80062ffa7afc0031ebd38360018e0c9c77000c71d4e0f8006383a3b4c0030ed137c60018df09beb000c6fa4073800601ca010c0030041372e0018dca9b9f000c6e753998dba3d5a7a6c62f08d23d329cbc7b1113e0b544d250659742161a34cc2cb059e227a29bc4c9116d14d634c84bc8a6718bc1fa82650a6a14cc298853720c914d631783f519ce19343b8872125be14d469c4edd9dba1804686539581723fba9c9c59912394e4613392c0a71f478453a538d877648f2885c05d2286059c1dd910aa5c70aa4971538ba66a384e02f800d1c2527062ea85d1138122d626288b4a71307cc2e54195832a43ca9c3c05d047506560ca874ea42f0b3490b538584ca18c43a453838b32162c4a34e49800614741e585cf21ae082c9c091731c920d142f58f189dc30d0c7705381800647fc7bd83cb058a38342e64035806a00dc7d1413b87de04ea9bfc12b23fd474e0608fa29dc3000c8ff81311dc11b7600186dca25711947d88e0897a74a345e94f7983e644aa744c0c11f61) (q (ReplayFast.packedGroup 6 0x1c8708da50666146c2c486450afa37746db86778cd619dc33c8eab1d9e17ec1ef8235242137766ee90e11b4a00fc28d8645000e16241a08333092e38cc88781cd008200845ce8093107137762c486450a3615f48708da5007e0ccc15680df1d520b7c6ee43e589a61a340c583e4a2570b441698874a1d719ac38a4d7b8d1a31546bd933aa1b726bc1668a5ea1b317543b2506385521f22072d06301ca2f64847c49118e5418e0728fcfa2b23f3a56fcadf0b2624d26ded2c71b7a0b3c16a8992a0af007c00681c29f9f3f3c4b85035a1da2d927fcc68f0be53f3e2c98b7897b32f649c18bd9274a25127c6c9b915fe24fc8ab8afa9bb7376c48e4e13890e063c9014ddd800e01ca3d0c401099a1e822bec5e306ce15f2581ce1326752be62ee85f281cb4e7407244e985a622420f5c85d0b32238a072c0e503d605ec00384e90bc62c0a274c17b0b1213a41af8f8d15f113a60038073039e37720f5c0e509d207ac7e780e509d207ac3a08ddd8c8a001c2c48ddd0afd3f3e7e787411f1b073432285891f1a15f27e7c1cd06b63f3a7f6c3c700413f7608083b683d71624576868d03d6178c2f94aed95da25442cc8b369faf46a486c4aed9bfa11a47fc41eb800e162434684910be607ac58144e98c8a16241b080df09d22bb27a4c2e105c601ca72fc2d11335393e01f8bc3807a3e8a072c26701ca030472740e581ca2f0c2eb8de91bb137762938f48978703946ee8e5f0cd213bc5e14e5f84ce19142c48e5f039a3f3c2928f2b0af93f3e00392f29cbf099c32280070b1216042bf8f2b0a4e4bca5e1c64b092e37a43348e5f17853ed62328c729bbb37747d8c48718e537760728de90e8237727c6c0071e931494979442d89b23acc217842d066202ba759c4d90806372c0578343086513de27b8175097d3a5e3d681109cbf4eb472ec59d0b2e25c26f4ccd91bd21664703cafb08d22bc26f4c93f08d224f26eec58918a9376e2cb89249b7b0b4c96340e581ca1d042c491c1000e4a640e692f29b1b1314544457798c605a21ffc61b0aee118a072c00708ca36f46838ddb0bc617941ff826701ca20042668fb11cd2363405a871c81cb0ffc07280729bb736f468384650b1247040038ddb21d602d438e90c70041376e06490ea9b7b1914003929e9b1b490c2174d0799b233f69dd8b0c99b316742cb846d12a531ce34680070b1231be80182451da1318633d85f4960717940394af98bc60d7c2c04aed89023c4466c8c3f080e20042be4139812204e2512c0c126591b0e153908e89d3037c00385891e220d8430d8cd90d8613a427381cf00e5286e0519090911b095477548818d22063c6d5486b898e4d7a3cac4c9098a236a3a4c1cd0d8504a609493488e83175c6ec46f3a2e63bf236ac2df00e51b4e26488e28d7f099c84882a90ed209fa357ccc920c60bc2351c2d318ed176e04a90da8aaf10245fe45379b961ba2299c8fb0e7a2152298c3d11f65142e1348ed689d743cc271c321035e4de225dc269251a3e1c093939883f306bc8ad418d825609a45e9817b1f8d046e0308a2503f2063408d8b1289671a3c85f411b963229d408d88bf09662c2c3348fd689670b3c263811d174a1bcc35d84b3229e2c02259d0570146155a08dc8bf15ee046c16782650c4a18dc08e83f7174a1bbc37987490e72145428b84b31e8d0636030818d162512ce58e938d163d06360fc82b3031907e603081f91625116e0dd802083f3018458c868d09662ac453a82cb0c4a28940fc88bf206e116c58593b715ed12ce2e893ab163d116e26482cb0c4a18dc6768ebb087f05f49dc41f98d1a01845588a75144a135c7d78b1f09662c642e882cb1bd2046e7c18b0a819f1a346ed406180c231ac28580610d1e498c067811b03f213ac5868aef087e42fc581443f859e188c1fb811d206e2e943778773270a14c476c41f988ca116c9c7411b88ca116c45b40cf8a1618c403092631eda1dc43b786ed0dc21afc3ca82650d460b3c6ec9035051a2e94920811b09762c3406781998a6e2bba067c1990c62188c63992fd0ba207e42ed86d30a2a1abc96f843f019d12ee7b687710dda0b3c92081f3174a047408c82650ede1b84318828d038a1a8c26f8dd50c4621ac27184cb1f9e12f425d8ba107e6184430d92df1bba145428b8fab1635138e16786310c4622d45768c7325fa14cc2e881f909c61d0436a486b9a0e19a42658f488f2b498c030850b0d7e3db43b88a6f14ce132439e89951fba29b239ec2d5180d1afe7b68771117222346ec85d718be1bb4630886b174a49040fa8c07023207cc45e92d31169155e913814a8a1701849318a1f18d628744408a17099218ac4fd868f09d631cc2e893ab144513ae232845b831e3b42030d2630d32116c2ab806109d629b42328b0d116e142c26f9175273d142e13284650c62142c5d286ef0dea1bb4372879b1b1a42cc57c450b8232047408f8b0289d71a647b68a6d0ee21dbc3769069174a22dc08e8b0280c3155c34c868d09a601842328a1b09d6227c80184df22ea2a9c67e80c1225513ae132846509a61a343188c6f09d61cf40be850b09be4134341858b0b321e4c3ca86ed0dca49045d2828d028639fc60385d10d7d13ae23284eb02fa142c26f8083217113ae13284650c621ab486684eb1cbe39742c4858b09be175c0658439038a) (ReplayFast.packedGroup 6 0x23d247fc4c910b923d676e8d3911fe174c4b145978136165c48847d39c5605cc8b0476185aa0b4c47c4147819e3694003809b0c461624347814712121d8450b8f0f0fa626dc57a8a67241e23d2484cc3d019d1d8634780070b121d843e9c5f30bc63bea3b0c1470d1e033c325800f0136188c2c4890908d21f4c3b091850be628644dc8a690992175c2e9925a8fa7162404d80cf1b4a1a3c0dc87d321c200fc00390af05664742484c5890d1e24163a085f2828f033c2c49033120a19ac0a3859d0e2a2542482c1470b3a033c6d2809b241e1a3c3118f0f121a255c47e891f11eb07d41328b911eaa407a45cc4c91109051e2ce846d028e1a3c0678da521c2192c04d85891e1e06e43e990a91fb21a3c24b83930af217ca3e9ce9124ba07420a3c589255a033c6d290e10136051c3358643007e146c00381b925f215f61898cae828f1624067851b0c8615f43478da521c200fc190864b000e003c04d81470b2e06e497c91c906660f4c99d4597800e033c3218da521c200fc190864b001e146c04d81b925f2472446c89750c62165c2ed8d0d0ba6240a2edc2cf059a21322cbc8f710a224842e982d520c1051e48b88f51212174c1669061217e243a067c1471bd2033a268c46b08da2c92067c09b028e18ac3258589019e165c2ed8afb00c2287c9638aab0ca21dec7b886ff09c22c344858b050d1a0b4c26888b88bb7051c06785970b3a4b1c87a895f270a19ac7b884e112e225a4346927c8b2f176c067c09b0c56192c2c48597019e01845788a1f137a2c5c2e987d31172004c6eb85d718a91f4e16a91f68aef0b2c168899c819f16742cb8577019e19ac38a8970819f1f4c37680cf12e11f4e482897b2022376a3bcc1f51c7d165e04d81470c96165c2cc89c100c22fbc315862311f624f47c6885509923d3497d41e1833234320a3c1e1028e026c32580070b12176c3e98061143e4b1c5558f6d1bae1dec2eb86ff2382242c16987791171242e6eb85d705e2094c586868d0be91f4e2ce81470bb6001c2c492c70aee43d49c28dd70bae47049d982d310be1de605c928d1f4606d45ef45db8136192c2cb859900c24b1c33590f5127a242c4a48dcd0ba21dc4351885506ae250a2bbc09b1226167450f42078e3a15fa0a3c14703c311946398d06828f1624325809b040e3a4c9cc90af1a36190c003857700c219ac1348efb1c5643d40b98f0f1eda376417587710ef6175c12186ff0afe318430d85270e3a12ac01b81e1028d15de2ce859712e211f463942078c56190c04d80070b1215dc17290f50cd609a470e8fa3020202b405c80bd0e3a2ff42ed84070fa606b4103857f04c2175c3bc8dd90d0233649cf87928fa70b940d1824d059205cc6b945779f3e3b5c05e92f883c3004c0c58576828f16249cf859903c21f4c4de88b9028e40129cfc945127a21544e086a2a70b026c32580610b3a33646ed938505964ed29ccc5e306ce16029c2c09b1216165c48952f9800e16247e88365239d48a60de8550998f271c26289dc82d3331c0b450a98a3642a4186910ea1a74bb419c851f21a5489e1a0854aa3770c843de514fa2e612e2743c3b305262f2c02f83dc9cab174c68646779b9619da6bfcdeb09be48a25e0ce29075d102628f922681cb2f044a8409b81ca001c204809b037e007435f409b8b12026c5fd868d1dea09840728409240e20e441181b9015a4e4a33bc0af2259102604d840901ca162433b4c3d8b1240ca33bc68d18aa17ec33b825f15f33a1c38a46778d1a17ec12f8c5521c236942f183330cee1c52204c0e50136192c007840915f2162426a92b11af52be6870833321c2369401f851b0c8a1a340038589221e09cc0e68c550bf64cec8e485dd0bc61b447a1440981be192c072800f0136001c2c484091af6199c7a88c3d25f11026323868d000e162428d857d270617ec57c8365081235fc72a84631c76347a57ccda50b121a342fd86d115f2438401f86470a3615f400388091e864cea61ec6670a3a46ea04dd38501ca453c04d423f841e08fc61e5393800e16249c9514f800e16241549399038206e48a7854b065e47429ccc2a90b121534141914ea72742149c7cf650a95445619e9114a29f001c2c4914f01ae3d929c2c0e5013641d41978da5000e4bc29c1c6450bca073c2bf5195958611a455b4d559aaa2312225ce2908964652869c3dd25764884869514f8c3a453a917c0070b1248ba606c0070b123d94606854aa61f023c14248598f7a21628a7c60f229d48be0108f65245d4be66f8851f1b6d470e458859d10ad418e95d900da01a0f7204dc2a9000e03948318333068a09cc04d91c30c96490c24b930f25f2035c6f852f9800e09cc98792f9269302b46f8530f800e16242a68f750c36185430780d70f914be67878112a5e306e497952c78b124ab28a7d14f0549418e04d80e50b12152c307861d0c2a186c00392c71eca035c83152c781ca16240e08550a487001c2c48659a12a0d0432c854b244f148405751c381ca489c23bc4772385489e04d809f0136001c072922706660d141398589257e1fa2913c0e50b12154404d809ea40716748bac59112e5453e8d391f89bbb01bc0c8409b81ca43846d2803f0666001c32285890a36377488781cd004209cc32583411c66125c0208b9d0126472404d8ea98552044a6eec64b01ca)))) (q (q (ReplayFast.packedGroup 6 0x375a62ec6150cf904b608a812d01cd24de49b8a2898b72ce426488e4989f0b3c81b4bdd918e4a3c4684a338c5e18c4519412d822e023c08a40618b120184096848b121507ae13481ea8f070304142454582e61e0a0c3c61f0c26429c99b412d80c204b40c38bf706760cb48d8858900ba137400391cf1cf606d409289830a8a467c08581071c520eda576c80b05d524de2348a30825b061c2c4812d255a026c48dc06f00e20baa2b5c12f02f612f2117c12f097d07ae7af822f101504b60c38061000e06fc030908f1f9e04b40c392c700c207ac2b585d715da37622b5c56b076609a496380070b123d7c4058201191a38741428105015a0404010835b076d07ae576858903d6094c6ec85d70bed07ae0f58937059e0b4c48d493795da18ac328877b0dfe018449b82f119322f72096c18700c2001c09681bf837e06f445c80ad050904b62c48061030e026c963812d189e3f3a1d9c1bb017a3e8a096c4810b120d8409683b322c104b67e88dcf036a0a147ee827e81c309dc20580e1025a0282627c68d1ded30f6964833925da17ec368851f257515de2bb90da95bf37f459b493785e24c4245cc61d04d609b41d7d0851f49061e49b88b9030e0184003858909ba0ce49768c5d260e18747b2812981563b3456f83b9075e03dc0948e2895bf12040868e86926f061c45c806125163f3a45cc589030e35ec45c4147a256051c454489995be162c2cc893690ef226443b82cf133d226616a82cd11311d863b0885305a221324d8c9b110ee0b4445549b185a60b544d84bdb826243da58bc13122992c1670e8269274d27264f385d316f522e645c818700c216247e78957a1a64b2448bc03700bd22e60c38061000e16247e782b320e607040dc895727251a7e04e81731f9a0a020fbc6d107b9061e0308187251601840fb85890d3e119448547b3859a297234fc1f7030e0184315869f0ca21dec37f876f1baa1dc43768013238a1a0458285d711722f6c17841f783ee32f403041f7830e0184945818700c21ecc232858915da0d846be81f701363f4405c8ecd050a03dc78b89c88f6701840c3928b0f66061c00989170ce616246ec8f6d0ee21dec37686ff1d162c1604d891b162e283c8088ada93f305dc0bd84628f67061c3d9928b00c1030e13f82870186473a4d7cc630509260e63191cf0501258e0bd817708c1245e04d818700c20c749de93430902026247cc8f905a20b2c4c148f993f20b344c247b38d3e018465e818700261ecc45c891b059a23e245cc2d105962c123d9c061197a2f7458b85d30baa2dea34fc7b3030d0ece32183611e25066645c8a28830f26bc2618061030e162419b869f07c63ac41d98e291f52032402f418780c232f44d7818700c2245c23284910ce61624988869d0331245e03089170b32258a0ccc09b117206620c3cc6b135e018434780070b123c242fd90bf0bc638ec0c388d8935f018465e89ae98470b4c5c8c2d110e52bc657889a68d3b37343b78dd50d3a094c73c85f695e3295c8088abc935f2bc44d78bc1172232a46118e7f03d5308e168912b0b3221324d7c589187a2fec5788c3d00c228944d780610b1218ac5ee85f70bae1a043cd86ff162e326490085d512e12f762c48bdd18463ae42eb846515da137c6784c3d95e2001c9109211048601ca4d7c2d505a61d842cc89ae97bf4bd480b8ae097bb188c315878e9237246c2cc8a5e978343548844b918136213c2cc8886962f240c2cc89e695e331ac5784b0591ee16644ce4af185661624030868f1e12178c2fd90bf1dea001c03981870bae026c57881771d2227246ec4b03a262373a578c09b000e162413f82871fa20d6c50bc0bd239d061e99d81871e862c0c28649c98b121194576864306c230fc2c149c1a2a627242e98b40937b190c94b49638b12242c63986d38da62cda48bc58918e6242c486c8ff12a123e64d7859911f1242e19b869f1d062f020ccc09b22ba28aa030c0610c9624340cc48fb8c962fbc0079262833301844de85891af601844de89631216490c587862d0b26066447d931f122e255416a8e5492c701844de89630c9624324dec0070b122f644dbc1bd1de215342a8861d0a3e3e9c01e80ad0041258e4b180610b1235ea4b1c0612405255e00e91d0922f01844a48593163524360078bd8921701845ec490995ca174c4d84905818e36ca0f0c1b91b95033e2028df080c3033c2c4844303c2241404d864b21d60182482c1e119f91e163c28bdd189e0e2c62d48f5a3ba311c1c38d8890b302447e341e183c2033c2c484428b2f26bc570901114bd15f656b93b5152507860678fb11cb9051e16a89ae819f033c2c49033028e033c325809b03c211942be8c731c650786067814703c2192c00791c30c5619443bd86ff0b2e4e5c2ce87608b2f026c2cb859d154644a44db4597925a24349da891f21d625420f0c147019e026c325857d03c23ed471941e18136033c0a3857d21c20c84325800f03c219cc9cb859d0ec221620f0c58903c21a3448241e18136033c0a3857d0c564384190864b001e165c328859d0ee206640f087211a7226e42e98afe8afb36940dc90e1007e001c97c857d05c9165e00380cf0c9636940dc90e10642003c47f859704d223d42bec66b1b4a438401f851b0c8615f22cbc64b019e003c47f90e10642165c47ac62b1ee6) (ReplayFast.packedGroup 6 0x30a4261886911163e14452428b8c623824030864d0eee1d543b888ab0f8e0a2c4d485d31bad0a2e31880610c9a1dbc39587770eaa0d1c264890919ce4e5c14589b0921301842e98909051626923e3c6311c1219343b887211f062a8c3e38ab3158e132420f8cc50146098c7d347c7837a1ddc3aa87710e4218c41a384c90f8d370e0df8dc29cf3033c6fec4870f7f03043df86170601370e34685ad23d22fea455c85321aa22aa6b9c5170e8e1d9c8798263228d1ffe6b98ac50ffe2ae40f080610c6211a43268771019e1bb44548f83159e43ac67e905f14bd366626a868d092236ac1ed900307ce0842149c293076135ce3188061200e033c3258d7306423ca46ff871521d62e845f28b9b172e0dd408d4d738c62145c03085d11bca06bc32787710ffe033c3118d73050a098c3b38f83154535ce318851700c217446f281af0c9e1dc43ff80cf0922145c3118f8315461d9c1318d9904fd2a8e8378d728fff033c0f084870182134c217843309fe18c419084030182018480387ff1bfa0d0c759895717be051c76f4957836a4aaa40bc5171d3d033e4ab8dc303c218c4030864d0eee1dbc3aa872b1e1a033c988881715863c4c76f85d310d2269c4d2936505160c848708908902f18c44ab80611b86193478687770eaa205c0de8da5158e4354497489f86421e2a40bcf0d037a0784318895700c2370c3268771019e4c443b7872b0eee1d543908da5113e0d1c3e3d36508574a3c19080a30a9e18747d3434795462aec863892c819f03041a380cf00c210ac73c4347a4e20d047d440cf868e174c3e38029868210247ee80cf005110ae7898347885640fc0de90371f4e205c1a391ce9e1b018431889571b86454c32687710e8e45345528ac51e1a2aca8a6c1e122a601844ab86311b862b5c988914ca2a718c44ab81e119330184060915d1b86454c64c515da4e23ea4190900715ad32660308c991cf1454e0608ad7179b19c428b90071b5e0c840d784d926d9255e5e681e1037e16b44ab41bfa07e06fa5e6c1e10c620184311864f0ee228949888bcd19321c5a5e6c631144a4c448ca864f0ee21d1c8a98ac5156613a484990f304d20c840d78bb704fe3e8c5e6906ea2a7289456b9311232a18c48a6c64f0ee21dbc3118025156d2f360828101099e0ee41ed83b10b4e0a4a451c1c71799227e44f88a311420a2c455514384ea0804898c2c910164ad252cd01114b144be9188df11ee907860f0910ba1d60b9274bc18b090e3a5c9ac5109a516003a0f0c1e12212192c00741e1a212018431881e1232a19343b88623156e2b0c1fa8cbd15b2146496f8a5d0172442c00947b38f6626b2885d03f037a46447d3861d04d642142a7510983c2018431891950c9a1dc474d87470c462adc5618ad719320fd428b909321e64b7c19081af14ba3d345f741e183c244fc6e144eb9bb60a020f0c1e100c218c432687710e8e2b5c275909283c30d040f044e3a2e2138c80350f580c218c4327877121d64182874c01314f502d6944932f1a7a0d0405a8ca2919f233c2638b48a1bf16b496450db8d1a1aba853c3331e15204e40990a69bc7174c6f1406b80d6003a835c1bd0811204e83587f3066a204a86ac1c720fd434e9008872a18f14640e3834f0ac103162d6800e816703140598f64a16742849b3800f0be24b22857cbf7024a46c2853d1bd018e4da483550a38026165a847d11715a1422665488e4a0db445c4d84a6197960eec89b8cdb0bb22982830c6ed15e140e62e8903885170fd4318828aa07345c428b92771f1706bc1908f4c9deb0b4c168886c9baf3bd46eb428b8a3233141a785610516111a432c2d305a22192204cf8b25121024284499fa1d6267a448d0eb112140de844878b0a9e187471e4ddb8c3e376a25dcbbf09750ffe30783fe97b30b2c81c4bd3a0da2f4a3b1cbd90ec5111631a84449ee3005c7b84c8984be32227bad2311ee907863f981e0937b168c4de4e138d22384a80bc66706e10b0e29390c68267133c09942998c464d720d4c2c30351026614c80989fbb100c86f4fcd8c6a42ca7dac643253d3ec63128764995f19ac6574f8d809e49d2008c01700213dce12992c29ee3002c95f4f55899e4b323f4c2670fd13ae675c89ec885740fc215478ba07e1e2a409c81301853d369c3915f22853d0e346909a9d734d144e347c38f860b54166889a930b0b3c43247c393420b3c43c44e98f8613a475c487f90fe0b544c24f13a58a229a77ac9a905aa228a012c51700493b7645382cf14b93ae63e18a58804b0fd40128bb69d0f3a1c4d982cd14c53a1e16882cb134139fe73f89b305aa22b273fc2d105a621e25eec67317b931be6708c6e9cf3339c9b58dc08d370c8484944178c46145c80384170d3539760d79170964319a4818840717f9150e0d7827d21d2150a460c8c1098e2c8272ac61f21be376a6fec8a9098e2b3a6f4d0a31675376e13580af2552473a6ebcab318ee228a6e7cac9115a4d9455e4d73a6a22aca47bc06126d5176e2ed885105aa23da5eecbdd05a635ca6d9c321221535f647182d513cd35ee6bd889705aa26726bdc2cd059e21d267eccfd112e0b4c52f4d73958a4a3c55c4d0d802615da683c8e305a62b5a67ec2cb059e22a238dc1f30e3533664de8695225d02d605a84031be1078606393790fde07040f04ca98bb2)) (q (ReplayFast.packedGroup 6 0x1843278edf0ee21dbc376859721ea132420b8265111520f687587b3882a08bc01292870c624c445ef80611e263b7a20ac415004a13941178bef0c62018432787710dda3a6c8519245200e23ec190848114c2169c89e4415804a08bc5f7928700c2418462b422f804a4a1c03087b3045e40fc0de88b30fee02f4056878b0666473c13f833901fa041476881bd0c62192c98891ad0c9a1dc439087fb1b4a10523fbc1bd050a1fdc30e8efe8ff7028c05e80ad113e10923fbc1bd207e0a14955861d18d9105652b892d18362aea0f0c4c903c108be8858061004a1ecc94393110c620184311864f0ee21dbc6ea87f715ae18c4327876f1baa1dc43a392872622192c31185d1200e4914879871706420c9c19181af045e11948d684151dba35cc7d18101222e0ec41b08ad8845f4a1c98885d10e2e08bc44883f70ff620f443748918a2e4bfc5db486f914a209452d483d8e8e43cc0d7866b04d20ecc7d19143176e02b404a83f717fa423a117c74721e606bc74d86f7080e133c85f9031045e04cc34c848107c60f6c02d83bb2556473c66d827f03e6040411b85f1077108be267874721e606bc74d8217057609a45db83fb032e0eec25c822f0fc63d7c0fe82368fef1d1c94387f7157217448798717035e1f64335826907663e8c05691171576155c5fe8021080e450a3d9c28b01721eca3e2c64f0ee23a6c3a387c48f6718c442381bd0f651f1628b90071f1643ca3dfc47d09aa4a84801938b230d1ece327877115ae1d1c666909289cb11f47ed44e38b463362215c47d09ca46aa20ccdbd20da19ac5df82690c8643846d2851b062600fc0dc8cae81f3271c41890e8819f1ecc1658e5e816b174420c4025819e009403080b501f210ac3e284e30f7d1f1603080cf004a02d426a84650c62193c3b78dd5031602e479f81631fe604445f29049107910ae145842b0f7f18c43bcc64f0ef61bfc3b78dd521b510ae16982cb085611a4448442ba1d61f62145c18b272903e605a84650f7d02d6232863100c2193c3bd86ff051603e405a8fbf24020392145c28b15be10ac318828b15be145c2e88de5035e401c19088270c9638cc327877b0dfe1dc474d86ed1e9a36ec6aa82d30d464dac53d88d907663e8c73980ad04024cf4010428b88ca18c406091331946439c14544e385a60b4477a846910dd10ae7df916f01c903e6835864b037e38ca012d10b01f218c406780610c9e1dc437687c5004a10ac5338dbd09c649e43bc91eb237e050c43944e38c62193c3b88edf0ba6271c2e989d313360fd42714a6780c2033c07c87c5004a10ac5338aa315e31324318864f0ef61bfc86988fe95470094030842b0c6229de327877b0dfe3f8c4e34a6780c2033c07c87c5004a10ac318864f0ee21c845338edf0ba6271c53b81af13a618c476f85d30c9e1ddc36587710e4234e419090e1120627a412c8dbe94ef2efc7d180a3017a02b42128f651971299e61180ce885718c4327877b0dfe1ddc3aa87710e421bb40de8dbb116649e4533842b037a36946548a84885706f42154a67837a29dc0df8da514ce247c8638a7e916706f481f83b31f4602b4897878b066600841009143046e17c485f4025916600924d2c14310d9009601286d3134a23fc264916f10e526964a8916f138d00963188061004a44ac0a08ede804b18c4327876f0ee2188c2e88fbd26d60b4c77a802510dd22ce03088b3134a18c4327877b0dfe1dc437686d324f245c452cc1af1b75269631880610c9e1dc44d28cfd1dbe4c345a883f51526138e318862309c52696318864f0ede1dc431185d126d61f6401284e8916718c4030864f0ef61bfc5df83b3116619cc36988d924ee45c419081af1f4639cc05682011e160082459c3b3177e18c403088b3035e06d48b88b510c62193c3b78dd51cc645dc26f8b65099e45cc6c98fed0971242611983dc916718c4030864f0ee21c847d18e1d0146040408288b31dbe1744986928f16a122ce318864f0ede1dc4390862305a62f7493b8321118a491401288b3077232a42d388e48fff39ec3e9c61d04da09ac2a78333068a00823e2c061019e1f1400982e48f8b02e4318864f0ee23a6c7f7903902fa46fc3c18a93037a211a3c1c05d09ba4a348ad8c910b7706d4857457d966e13145b2442b885634e2271ce3f0b764b7a0cbc19719b503e66fe80f8884f134c060818b22fa3a5a07cc0c101f2102494484d9068206e40e080028283174c4f340f980c2033c06084e30afa1f4c07c80610c62193c3bd86ff13ce44a44b840f9818213642be8fdd0fa603e4651842f0686187c2028783036a0084028804f0f56337c0a040f9818215f43e986310c9e03047ee84d90ef61bfc3b886ed0ffe0bc41298d610862376c8f38343084e03e44ab87c5115704648f58a928fff03047ee84d9177e393413483b3086203e44ab84270f8a00840988b5122ee2d923e9c6310ba249dc8b8936b064206bc261936c8afb18c45e68d0689c718c403084e309a23434009857c8f8f48044f344d18fe603047ee8ddb1d9a24147f7810b19a50d1e2688e0685172d442358b0c83c3131445241d1a51206dc7598d3c819f18c473c80cf0ffe370c70480610c9a1dc4376868d03c20a2c8708da50b3e17cc19081b9037a17940e890a90c22184c2bc87d315e20d1c52c89a8868f1c8400286ed1a72) (q (ReplayFast.packedGroup 6 0x24440d9825503290486030802500d202d4521898d1bc6244205ac0b501e60664521862b082903ce94380c1265a370205ac4c30ca602d43b880c10e8e290c3ee9093064210c205ac6530ee23a6c3a3866f0332290c28b8daf1f16424a034c02500c2192c05a802901e601a40a08039197a291431681211dbd05060128061016a03cc034905d0243174c4c640f38052192c3fb80a3015a02f43c58321067200e432987710e42109451440b5816a00940309319148502d601280610c9619c403480b50242290c49b8039141e1f7416982cb110a280405c8fef0f8a0ecc8ad920d01e618b40da8cc11489048632987710e8e283c52182d3059643cc44281f9140101a603480f8816b4a1c26880b481f3219443f40b5804a02d41698884816b446c5128c9880d3004c47c40258c6201a4030864f0ef61bfc3b78dd501f2059c012868d21d63a1c3574069828218c4030864f0eee1d543b881210052009407c81670d1a1efc8758dc312722b246e78a63155e0c8405a8dff21c21b4457285f90bae01a20a1cb3b0992239a07cc167004a03e431880610c9e1dec37f89eb240225d2014d289005102d655e86310c462b246e783f5064202d496f4029818200a20a0c167028204860b38025028639fc0908327082d050e318841700c2193c3bd86ff02ce00940a189f1240225ea0a1c4170c62018432787710dda02e4090818b09ae058c08c91eb1e7e015c36c8167004a2fbc20c4121882e059c012847716f639fc31880610c9e1dec37f876f0dc21dc4376854308560fec9358499152e09948f58dc923b60bcc1478143011a21e409087d724021adc5d486c087f739fc31883fa8a8739fc31880610c9e1dc43a3842b2312130c935854316761a8c47345438182393420085431f4511de0b38025082e004c05c863100c2193c3bd86ff0ee21bb426e89eb152e47ac87c9004885717544f543fb80c20fea20cc9a12106249a20bc02515c2059c5ef89b301f2106473f88ad0c62105c55e84c9037d1066012863102ce26cc20b8abd09aa01845f7818b0172298c0b1811908321314569842b159211a4326920b0ee1106601281671d0e23da20bc0c1250e121c9968ac9194624e45578321036611ac6ad43fb8c9e1dcc7d843278c6201843bc4167a21603e4012816711ce18c4030864f0ef61bfc117c17f1d4906fe0308c58832f137c7ff4167804a18c403081970c9e1dc437680b909ba01747f7816702fa04648f581bf0ce2497a0dfc4d11fde062c59d81bf1f3a2a5a0dfc7f70ee21cdc3a3877300c237a45b483f71b662dec7d8873f059609a454b41978c9603e40c59109251601746ff8fef1da246c41878c1081f3009456d40b58a26153a035c0b90fed0096318822f00c2193c3b78dd50ee21bb401280b508ee03e403581971b7a1efc0df89c710e6266c2cb86a2837f18c432787710dda174c418927926d5065e03580b50283192c094406b81f2009405a84770c6208bc030864f0ef61bfc3b887210dda192c0358141037e1fdc81f81bd017a02b46dd878b0666473c13f810501fa3b448f092790ff5050623b86310c9e1dec37f87770eaa1dc437681bd1b76369453f90d5123d03e605a8631045e0184327877b0dfe1dbc6ea80250c9603e40a087bf032e2bc420c8edf0ba60c8e41e8902832f192c07c87bf08ee18c40308a768283192c05a88b301f32fbc0de90b2816b08bc012863100c21ecc05a80f90f7e36f4943819702823b7a0cbc6310c9e1dc4376876f0da649e413291eb1062105c4d2925e81f3009411787b3016a18c4030864f0ede37543b886ed01f217442e98597133903e605c802509ca137411787b3016a18c4030864f0ee21bb407c87b10c62193c3b787711d361d1c3118517200e43cc1908327064606bc142826307b6105c3b383bb1dbe3ef41fd82cb032d1ec6549883113cd03e601284e51ca608bc3d9863100c2193c3b886ed01f102d603087d90f7e02d40a0c5d1028102d694387ff016a44ac369936a816b18c432787710d461d1c80390f3248a0c840d78e1d1f46040408287b126d602d447f915710e51ec616887b1109a0ec41a58361114626c23ffc2690c62193c3b887471dea4dac26186d311b243cc0d78fa3017a02b459090c518b51f6627280128f67442c3ff8061004a08bc3d986310c9e1dec37f876f1baa1dc43768747250e22443ec888b0ba22a4c2cbc5971b91222e318864f0ee21d1c376877b0dfe4a1c448888a8fb301843ec930d1dbd2246369927914b243ca445c6310c9e1dc4351936b10df0b2c44a47ffa2160184012822f0f6618c4327877b0dfe1ffc33885d1107a25c23ffc7ff076609a45df92870cd618c4030864f0ee21d1c351886f26d61b4c46c90f3016a101c0d7908917fa02b47d1486f9a0e18c432787710d461dbc6ea874721e649140d78e1d1f4603b40828e63222e137c23088b706c223923ffc061250e18c4327877b0dfe1ffc1698951107b096417847ffa50e23123d9c6310c9e1dc437684dd00ba139420a8783017222ac0b345978b72332220ac5d10f8908be17284150b2e08bc01280610c624a1c87593110f663b7c2e989ac8f6718c4327876f1baa10622cbc22f0c961054094c4dd01723cb43ff81c109ba02e4796800f197a0ce42d688b9225e04a49834415845e009494384150f6620f46de8bdf0c62) (ReplayFast.packedGroup 6 0xb0e159827f04d606a405e88231c3a413c8e8861d0a9a184c27d86190c3e0d543b18fd106c6493465b9336813b186404e812c81cf009c07381a985660a0430984fb0132060c0c7849702250266159809881cf009c0d480e68543001c897876283530bf49be40e784f602b401d802705661a3c91d80e70efa045409681a9054238cc7fc85e907de143a150c2a10efa2e746d08763037230320d4c25d1da20a8414e8e33173a06a42f181db1e420e4c40741a98b020b0c3e240e781ce06a418784ab07d217a2255c2b317e64cea187c0e7004e31520d4c027015a0acc5f9868f2476039c0d4827b0be6178c0ed8bb30e29076e5d0910d0af22e6479541a98076409478b90e10f664cea073c68f056648ec3688027092e41ec81280e71286340c03e8c0100ee2f3a03ec1e300fa33ca073c68f0566009c83d875100ff402c2f940278566009c017cf0f005d009e159802700fe208c13f82870c3e186430980bd01ce3ccc7198497249a06a46ba91a300be321c48140e7856601fc411827f04da039c0ed82fd0229076e159807f04fe1864013809d8e2a125a03fc02705661a3c04e8f330606125c0c1807f022739c4089407f804e0acc04e8f33092e38cc01d81db1aea01fc03c8ca5128501fe34782b3060606f403f85b30bc6317a0edc19b23f2167c2b78c5f03850276159809d1ce24834140826d0fad027604e825f04ba3d3c64485ed004e0acc0ed80ef01d204b4150830f17422e649c883eb0a1e38cc58885bd01021e2a187c25f03b603bc15980e9025a0a8404e803b00f202b436880271bfe097c01d807904f6322436885ed1c66203c5ce81f70c36161c2d987851be107de01d8e170c4212ac28f81c283b70bf412f803b00f21b4401382b3022a37fc24b409d84be00ec03c809d174207da0b5ce331949027612f803b00f20acc1ba40798a921cb2013c2b30d1e150c2d28079104609fc70e828719ee187c30c861304da09ac82780bd01fe03bc382802117e60c0c0d4809d0bda017c187816b16220c143fa807d17da30c45e78bf5182a0234013416b861e05ac3058943095a333c0ed807d19dd12b66898c8b043a34d2187c6b706dd05ae1ba830f0fea02143c540798a8601e458885a50b5612b4159854300f214240b5868f060612bc798800d06da395c7288374895f00ec07f8f171aea25d2256c0790a1216943d784ae82d7150c03c85ab0b4a0acc12f816b1cae3cc4728800d06da0dd4588416b84be150c03c85ab0b4a00ec0e1872d003e0db458885ab04be00ec0e1801f002e346c1bb86570fb207dc0b5866b0d6e3aaa0b5cf69095612b470540798b560acc347807908ca39143098e5700761abc181816b03861cb40ad80170e2232dc1f483dc82d71a3c15984651c8a184c72b83030306183c3088e6f0b5616942a18589207a1da403f80711b2e05ac0f98c5f0bae402c18f83210eb61de458646af88ca0acc3478e6f05fa04b203cc5ab0a860acc34780791cde391474986131cae00ec257812d0e5a0bf43578d7512851abe1598ca4895f39143098e5705661a3c73785ab17e6060c03f807102d639946248075193505ae3d886b280ff40f465b8c5e80f316ac2d2854305661a3c32b87af1a361f642578e591cae3cc4907861f1ca2003401b836d0ff60c0c0c1816b0d5e0bb435b8c1f04a2130403c93ad0d6901e63ff807f00f22f3a3ffcd711ade0dec61a47fb8b4a16ac3d782b3095e396432b87d91a361f5a257c2b30d1e195c2d585a50f5e1f6401d80ff04f6070c396923b003e068436887fb0cd6161416d8e2b160a12bc31047fb8d6e4aea3d7c2b30d1e097c81e8bf3036a06ec07f91d11cae187c30c861d03523eec3d7823907ae317c805831e8fef46145b18b4708ce2c7a089d16b02251f7657a902b163d1cb639683488fb30acc41c8267243e03bc15247d781ce1e9a1aac18f01fe0d52017c02f050d1f167958e1b25811ece3fe830f03720d223d8d0bf256902661408099021d1ebe33e83d904711e1618d83dc8b7b30cc63885bd18c9010e3c28042872300f401f8286871b186c3088b0287170e441c68397071631021c6cc4d071a361a3cacb5d09c22dc23a8c8f50ea10dd6868837521ca311a275c429066213aa3c5cd9d1b2216f46b247798ef2311c1be8c428ef30e148674751989a366c1c08d8e8e3f1d4438f473f8992131447046c184c64b722a1c2b30d22374c24987cb1e1e150a14bc587052e3a4430f827e86eb430c1ba8c408d6f01c475f46af82f61ebc79745978c4a4602284c46518d6391c7368cf71e1e150c2848b108a870acc0c7812c8a132cec2338b5488ef047475043919b36311c1c88d82836f1424944834109b20f8c01b8003036e017a229c4d50d1a400c79485071d5d091634690031da2169c122442b8a32176484e84370ab9105e20b8ab88833134c2198fd50d1a47547cb850708a5105e2348ac4882b216c262885687f722842638ab4864f1d1c74d9093227244da0fcc795165e131c4634195964a13244684167a0961eac2638834828323942638b66825321742638966824309bc099827280d33fdc38e91ec804b442c0128a47221601a205ac061263101a605a8069004a192c014819901721fdc09440f3910a131c51c40b580d219cc0128061016a0484521912300d2009407981990026283c030898913fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c165889c8eb709a47d18f8702aa30b229bcc93010e3282064c0c90a6e02ba39fcedb0b951cb63968c2e8bff17fc1b3455f8a2a157a33ac6750992131c4e2472d8c364442149c29307b51c162518dc507ee2c92357d1eb0b7e372234bca7b08d22a0a33ac86d098a21c2305c5dd0a4636022dfc1f302324b4a1fdd09d0bb2475c3c9439187220fec4da45bd963e176458e457b8c4a410a22bcfc11ec247d422b8ff08af343dc10792b48aaf4dc41ed43fb87220fea2a1c3371b61083e036820f1015044e28e81ad0225142616587170cea1bec37a8dba89eb0c84718415782f6055c7e344eb9e9e2bb2273cfc1173e1722257c4d91f5d117e231845e895b131426488cc891b2a740fa89f288c70b341688a6488bf268c16589b488b32d1c2ec8b44889b14542ae8fe50a790c7e308860f063d084e294821304b910be104825c87f70b4c43d43e98e7e2cd426388ca83c307841fd43cd8baa2cda1e0c48d085e19ec330439185aa0b4445742c384d2473c10982c286cf189468a42c38c3a09748e742978266133c8298020850f44dc88285be84bb0f242e741f787ce17320b0c3590769010e309861f005f11741d18462804f00bc0138be90085009e01393af0085011e06181b50376260a013c0430566009c023800f0b5607da023c043063a011c93f80430566009c1348189017246bc161810f060632d4226867b006e058c8e791cb078e2faa023c043063a011c82b927f008609a413d91cf006e1adc0b08e3a83ef18fc83c40f5859a38948e34047a40a010e021818f008e010c159802708fa47ba023c04305663ccc021818f24fe097402182b3004e11f408a8f2109ce143a021c2b3172a009c72380270086208c9038047036a06f481e92ad0b66099c8b2929c808f009c0218823013e010c013920710461a3c78a90bf05be011c94a859f00ca17cc27a929901be175c2bd91f31086001c74640479e2e4a62021c2b300861a3c023830302da4df434b85f8813b36d4949889c808f010c159927f013a3f0407a828705021b4402340f5813a097c347804318d6440407a803b1f820f7403c850881eb097c880809d00863f0493f82b304fe011e02383dc813b49fc02182b3004e0d9c71d8177095e0acc12f927f0086009c1b38e3b02ee190c880809d007609ec0fb81c3030612b408a409d804e0d941b3864304be49fc12e8e1d04fe187c02392371a524aea021c2b3004e1a3c85f8043060603d434788010bf1010e93f82b3004e010c90682810c3e184c35b809c84d715242d9409d93f238ea021cc6b24fe0a5c7b484c307d2183c05682b30d1e42fc12f802708b200ec368804303724744897922f066617b4647837907760f041358e3b02ee05ec8f98375128602741e685d307210fa61598c6b0d1e42fc93f829704be009c22c803b0da2010c0fbc27b1bea02b40fb40438d1e16cc39685f300860f7408d83e91df511660138e1d050e09fc30f861308b227e435b84f484d709ac37b8efa852f009c32182b30d1e42fc14b828104fe00ec74984eb003606842a185830bda178c9a34297804e190c30f861d052e117c0c180f5050e3a4c5d18586852f3f4430e868f060617b414b44eb84f602540568bfc87270e4c275804288b31164231445f81fe03a422f445981de116207ac5570502187c30980f48aaf03a407f84608a87190c38e8586895f0a1c90687a687232c4c74e84ae808f0e440234509973e17ca257c87720b912b60d08bd4895700fc39643cd9636288c58f8c1b14e50d5671582db26c50c3e3338523013310842ab8020804f0acc04c80271e1e46ba176c8231c3a0bb204cc099004d0b0e159818925c102660c480b90131009e6358026855f177491e8f3b1a5109ae13490f705b64ad20f2cba120163df20edc1a303ae11020d4c6d1174d05ce27783548227314c0928e98804f009c017c2b3005d01f669484410b65009e01382b3022601f441182c303be0c3c096407d822606a405680bd004e01f40c192ad02e63b6c00b926d038501f608981a9015a02f4159868f004e2fcc181807d02e6177c2ee836f03ca076c02a87b31db63bec78c804305be046a0f2c0531df640220edc5cf1d3214ac0e1417385fa014c89787b680fb1a3c1598303022606a413d80ad017a009c32e82af0a8641e4749860f20ee17cc2ef81db1db63bec0b990090b9e1ecc021894300fa4b4c9d6407d9b4601f462541138566009c08988231dae3e7c70e826d04d602f482791d103ca060c76d837883cb1a3c5f983030bda486417e411383ca0acc34784ab03064994089803b015a0f3425685b324da151c76d85cb10823be2256c5dd0e210f36159825f0bda0bf4029819d0f6e3c0c1e691d089570acc347809917e60c0c01d80ad0bda0bf4029819d20121edc8e88efb079b0f347be41e5856612ac76b8f9f1c3a33dc30e826b01fe07945f985ed2432172a255c5ab05661a3c2558183095e03fc330860f20ee3b6c2e59269095912be41c8e571cb2413c30e8edb0b9612b68048710895716ac15981e501322fcc2f6803b015a0d8e3db82fc83b7076c8054355a75a367a187d017092d0bf62e585cd00aa1b720f2c2b50d160c0a0efc2b524f641e2073c0e7217a30640ef8d2481cf34ec0f28d16813b261c4e189bf18362652013c2b3005e009c15980e7104609fc30984fb013a) (ReplayFast.packedGroup 6 0x214610281c9185a0974027805b223a246c7c647e38796133c82984070dee40bc7bd81750fc63b6c98e480d99924ec473144459426282c1a7846b08891f0e1028aec8e7b3b8471840f381e6018480b80270a5e1a3c9938fce8a233b5c50b8f9e83db0cdc0f6415b89aa0cdc5dc848517f24d6c28884b102b60f722edc05b047915962eb832688ef097c4064371899e414c47e435589aa4ac20f6c6911bc22fe2079c6c103da3b643b886ed0c4a14bc259835510a20dc423b80f3104a1cf445544779db21dc4939873d13350dc629781ed06aa214425980270d1e3b643b886ed0e8e18ac31283710bb60b3c23b882b104a31dc2b287c3109b19d420cc33708311f0e8b6907116660c8420c44778ba2175423b89e28bb7135476c87770eaa1dc447287c305aa176c42690d5064e26144cf4355896609a41aa8ed690a312cc0f68ed90ee21bb43158851113603cc97e887281e749ac41a901101e5226e440802690a3226c433916d10a126162eb8f0891cb3b643b886ed0c5623942638c0718b217444d048e593322a3c8b6856483db07b4360d1cd18bd07b636086670d1e3c540139327202e3b6493f88e505aa26344c281ed138d261676c901709661b043478027264e239416a82cf0a5e29aa472c7710e8e21cc42e882f11c923f61e58fb30c364e0241ac9dd098e21ca360d0170cce3b643b8868f1ed2009c2618c07264e1b0481e825f106a317a360ced90ee212cc3338f6909b2263493f87470a5e1b0447e89cb148e2612360ca7303db29dc12983f71db21ddc36587710c5618944f489030a2a071c3b386c103d929de3478711106b177c41a4a738a5e27844808c1b14d72664523ca4710ed299e86b8f7b0bae46d2531ced90ee21bb417393892481298678992c5172129661028faa8bc7177481d435f8bc60d7c6d64a47856649a247fc32511fd218644c82d310c11066242841886ab09a41aa49fda41a49a4134913093f73f9c98a874493f3169c95649f1813631624abc27512ad274e2eb86f50f3633224d9d2a3004926be98b8652849307cc6e3406d80da092439f469b8d363ea24cbd26d132d26962c7914092af14ac975424599c20912374c00b12ad132e34684ca84e3149c138460b8b4e182a217c529085d0976294825c8807100c37441699e5a05a213dc27b1ca106365df818c932f199c72441eb977e07aa4cacbbf1df5262606091e6901b317c2eb880c8163007405892aa8bff17fc76f44199f8a10624c2c82f1312306c4cb4983931e306c4ce497b80a2015425e44cb8996499a4bcc669209610048f647ef824a453a071c0e30f91076667c8b1082bb05740ec8c168167186c05987ee92eb186c30a9312929b19ec25c427184e24c0249ccc5d0a9924de1568f328d672a240028a7a85b30b643594927927a11ac4a6491f831e3cda47dc4d30f5a37e424380bf08651f4e10290e28f4f190c65741db87761e9a0abc157207e1f4c0ed47a78bae3df20edc7a704fe23ec0ab827f03b6314a47dc2a90049076e19982a91ea21474142903f03b64ccc43f424b90fe0a120abc15717d202e48d782b324fe3e8c14280250c32092a47bd2b7001d213e30e851f0a4226ba2b2c90f12da2404808892082af4a8c0ab4311839a4c047c080db1ed5084e91085f883970aa494c91ef039646820abd27f042609a476b8fa31c3a09a4335864b004a14746298f5103b602b407680bd020a4bac092887f1efa0c4c188830d0aca19242308157186d084e10987a7804e0ce415990b0842700946298339064214746de840911ee3b643b8876f0ef61bb43908dd50dfe213c10987a711f611b450389fb111a261a47dced90ef61bfc3d387710e42009428e800505ce175c86b8a0d131622344ff47a79412262444689fc842749fc2048dbd004a14746298321067223dc76c87710dda1c843b78dd5109e084c3d388fb123e11b417385d70b96435c0f99241196629aa48fcdbd004a147447d8ed90ef61bfc3b887210dda001417385d70b96435c0f992411332480452d48fb9db21dec37f87710dda009417385d70b9607cc9208a572252265a427c62b004a1a042eb85cb21ae07cc48f9241058223ec427491f923e247449088ff88da001247dc11d121d23e6900898e91ef16247a8806091eb162415748e78bba169c62a48b78b5a1542455c9eb0ba2279a451c2a501de4242450cfbf1ae9072e03181cb10fd074e0d38f6500c6074a44fd26d1be2314a448d1270db9222e7e08cfb0b9907660ae8c2503b230e2442c52320c904466078110844f0b441139169240121fe05680bd004121f69d190f290f343dc1078bac90ef09a4164880b26c521b6104807290cb169c2fb47b18f622e12375c2cb0dd5213643e82cd130921060e38a8c907b096c2fc436783660d9a41ac2b3268d0f6612f8027037a16b48d983d90aa120c628b851912f107560ea88192155203e6988b3a8fff06e41d747fb83aa076c8d34415882a131c264894e8feb00741d740e581ca25da1d7cf65075d1f666e5912c8faf04745ec43639a360d8a3d8cb870b1e26023bcc779115e0b3c532426d840a44c2125c28509ba187c309861d04da0b0c1258059079646da3d7c58906cd1af626386bc8f4f18748e783450a9d1e368c58dd08f173adc87947858c4a1e32211c423168912362468b848efb27dc70c89f28ef3)) (q (ReplayFast.packedGroup 6 0x31122bfc027127e2a942bf8bcd13720b4412a8bcf004e2a9458080250a460bc437e877311ea3b622bfc8851ece2c0440d809b0b3e15fa442caff17d63d9c49f8b01110a26e4315916d0b3e2bea5f5caff1ece2c040308ed90ee21d1c2bf8afb17bb43cc5eac1af254515fe3228027154a24fc28d903302ae15fc4dc81af038a441a5e6c027179a00945808bcf8c7a169427d4bcd8a4649647a081a31742488c6858b01110b009c55285891db21dc437688851432009492c806703e6372453448858c96162476c87710e8e4a8c0d781bd15f6206c8798afe903724fc5808afb0b323b643b887470eee1b2c44289b9179a16cc40d8aa51db21dec37f876f1baa201c73b8bcf14d23d5c29486be979f137c775825318c24ac483e93ac979b199c2cc8ed90ee21d1c3bb86cb110a26e44038f411b721afa442c599249e06cc4178aff15fa009c3228885154a07148ef4bb98c3e395a5dbcd5511d10d6e1ad8fd0976718ac8734ba783d600923cfc09b0bfd01660ce879f00b21edc97685ad0a3a08fa5d1cb751482071c4b7479f8f3e01643db479f9746003a106c19d041a40243cf920e97471a1c730921b241d1d762e886251c32348c3b58321035e1d747a64b9fa6ea29224d2c3f51349181e7c3861d1f65092630382491f552e7619c800e973314749764b918cd22bca5b1c1b312312d4634684d517f617e42c48564964b121489946638c7e198a2b6c56d20152c164a18b0389263b42113c255044d090e1218aec903f083c09a90f68f57026c1734167800e20a440f884520561eac2648167103d0d964cf9299039e073468f887f06ca3e622c1c5a70b05038e738803b0372038c6db45a18b42197a579c4dd1ed1084e1b7900b042529ae0de8f2493a74d7c54e49759ce229ac792451f8c1e25d2139c20104e102ce19e80b30a95038e30d86150a3e191c13980e30041141e5f283dc82b713542428bb902b6141c4e984f895e3135c05d8341248d00de02f8009006e3dd2572c5191ec52b862eb851d21ad111632284450b4e4e0a56dc4911f2d29fe53f898112b2252c2e88517064a1e12298c5290a612a8e19683dc94ff24ec16988628a6314c41364a77a43e27e4747499f804e481c4cf92d485273ac414948158c8a34a45d8881494e72544262896694d719043438f670cc203bc47e4a639cda125624a802691fb099c47e4535899e14d2530c9c7099221ca523c6870b62197a50bc5130b95284e7db868293a70f1499a49cb87ea119c3a640db81b6061408a49a58c4a3ad24cfc0df1e2233040e6838e832f13541ed8dff0776015c6f68197029d249e8928ab69213249c234846d127d0f2612e83c912111bce33486f2922b08cc96848ff8cce36e491e48fd9d1e0a9244ccedb18bd211e1908eee888b01c412883690b0d07fe036844500ba13740f580250cce46c402a83c5079207fc12d8f1d269a2264631884683ff46c41e483c500aa017426e9367210e07fc44cc1b518c605a2437c5890ec60abe29182ae888b07ac012806d0a5e1114430c2691cf6016492b83630bc22bb23f0c3c9065a2f2a222c1eb05c902ae26e80aa884f394c213405989ba016463e424b83fe421a095c3c9004103e69bf861b01f102ae05480ab025507ae03681898a5e049a0c3c3c9065a14a4579412781720acc0c491af01523fbc79840ab824e02ac0b1413b8d1e38da095c3790b96082c01040f98cce13741e590d71a3204ac2b5813a81e717541b3406d80da03cc012852f0b12001c07c852311ea092c29185dd0bee48741bc8d290cce07ac9a681868497009429185dd11ea435c4d240f98b32162c2c480f30a5e226443089150d3a1194639915880db03cc012866701f21c540368523255e03cc222886f1db9061e2d385f7030e402412544459db21dec37f82f301e600945078a6314b901b63f086710c56193c3b786e11baa1dc439b80f3004a199c07c871511fa1114036886f10a22964878444581e6009433387150c9614bc2d981eb088a21be169886e8fc318ac327877b0dfe1dbc37087710e6e03e447e899f05e601b607980250cce1c54507806d11fe2b62036c0250cce1c541348bbf040a3e1c13687c312361f84405811902e22eb42f0806d209a1734307932d0776416c8d48f471599267e32580f3004a03e429785b303d60b92222c76f0e561dc439080f3088a267c56c41eb84d221443e1891b03d617842fb499f8ede1b8447fc0f3142d11160798a0d140e23fc2229287141103e647e80f3004a14bc4cf80f90bba269699383790cf6274c17240f991fa03cc012852f0c56193c3b887770e8e1d544e5867101f21d844d88dbd1fce26945df8877041606bc2eb8fa306f221fa4e5c9cb0c56193c3bd86ff11fa0bcc50949d3977e21dc105887f1f461edc7328c7c933f23f40798025133e274c5238a611db21dec37f82f385e2020c1794a4781e62984509c0f324e231642ea89ac93a7148c2ee868d233a09842fc499f81e6272c53089cb133e192c315864f0ee21d1c4e9877b0dfe1dbc6ea852f0b663a2c66449d381e6274c4d649cb81e6442a47ec0f3004a133c39689cb11fa284a50bca5d233224ca509c0f305c9272e4e580f3004a18ac327876f1baa20324e9c933105e2b624e5c0f3004a0f2c91e933b133f2634315864f0ee21d1c488882f1489239635789d321ad) (ReplayFast.packedGroup 6 0x3de485b46af8d5e16ec14481ff1aee199c97446af8b76171e2e38541879619cc2a085d720fa173426f81f31cc63b9c92045c78b76062407c8a5d1246480485a880c8b771abc2dd85c7024232fc33484c31f761c6c52481ff14851abe2e380f9197e1abc33484c3122209547dd8a4926423b8c92446af8b8e062450745bb8b8e29122d4c88d213e20ba191ccbd004d06260908b91031215f43478121004e09c619c8e371f4906260c4812081f303e409093af01f2130c1388cc683330ad42d4802681f3066419180f90b8e07fc090805d0ce635dc56e8a490da62a64132919f0d5e06ec2dd46d39aee063409046afa70e4d9c0f982531d920af2340ced90d5a1dc43bd817d0dda1bfc81682f104a60464995908681f304840358b7d15ae15f42e38025024203e4521880d15261e4c37686ae864706644f68121198e16fc4cd89ad0ce61a0426f86d3131a026c76c877b0dfe0c8a38dccbd001d1b4e14480251ef6186c4724681833227b43158121198e16fc4cd89ad0d061e4c3768603131a1abc0124603813641322e3cbe9024116fe07c80128b5f363453d41998242130c7dd81438c323f7a090c12103321b4c03681431c21150631b86730d021e4c37692410b7e2e92211cdf102ad06662a0819884e319a47b441998242066446c931102863844012851d11ca265c93c414391b219a4974412191b219a42618fbb1c22026c76c862b0ede375440088d90cd2130c7dd8e110c5609c40a184230bb2316c2d78d930242298446c866909863eec70887a9121a45b4369859f225d16be46c866909863eec708809b1db21dec37f812114c249e42a09311111a24322a0c8d90cd2130c7b4442391b219a42618fbb0f563842138c8d90cd2130c7dd8e11137241f2090c8d90cd2130c7dd8e1101363b6409081c58ede375473b93b10f55048621186d30286145c46c866909863eec708809b0cde18ac4429007035e0c840e2812100b60f8a0e2c4230da6236433484c31f76384404d862b200e0c8476c876f1baa1ddc3aa87711d36145c337827118b641fc2ec85af038a1c6c2e04271898609c40f985c719b5048646c87a9024219a42618fbb1c22026c76c876f1baa1dc474d862b22e616bc62d85410e3a180c400c4df0d05180e46c84c3247e0a122d7c4c30cde35fc820454191b21ea409086452391108e46c866909863eec708809b0f523b643b78dd50a82050c2118c5b0b3e438428d92311de20d148b991ec8a834b2c28e8e8104063e541a291728847236433484c31f7638442ec87aa88131a4c44642498c2a092415fc1bd0a99092633c8249057e152411983e2857f092430a854f1bee0afc5c4807b17350afe1188b9b010e2e4a124c615037a153c11b8df7171d08962d780268443134c923421f9002425c2e6414596fe05148758a9e828b212c4bf8145035e087c4788af913ea06cc5c1884f11ed087e10f8af913e9087e0a281af12fe2a9457382cb111a06cc37d86f917061bb46ea8409168a31dc10f85d31f860af45c3811d0c062dd45708680828b25fc5528ae705962bf44788af913ea223412a86fb0df21b643768dd523062e1c1248b7f0a8217545c1851d028a08940f984411d02175c5ba90b7023a0afa0a2caf913ea2a945738afd11e225fc12a888d0df61be46ea86ed0db2460c5c3824916fe15042ea8b830cde0b2c3908057044237fc7e182bd06420d040a28609084515065528ae705961b643a386a3045a2d1402b8dff06420d042a08b8295fb2bf457ccaf916fd2bfe0be939495fb25fc5528ae713ea223412a86fb0db2460c5c3866706ae2dfa57cc68d15fa2a9457c4afd8bf243ac3468aa515fa01bc7674afd90963d7c0bd884b1ebe05b4286493983fa08e21ecc68f004e06f41ec85ad127102ce2d680b295f704c48974aa591362dfa534c51d25da009a01bc5ad067230f401b900c8adf1f0c12884ba80b3016469442f984d22bb2121c2690485093e2b7824f20350696126829105f22eec0d28aed05c9286601380248cc7120c33143c181822ee41e049b98bae1eaa49fc7ab0bae206e1bc86be900f03bc6ba47d389c215fa2d0c63d0b410a3628e87d318a5033631b80cd05191ed60de81568b7b16f42eb87b50f562c723dac5bd0bae1ed43d58b188f6b16f42eb857f0c6a1d8c28a8bd50f6a14046f284e10ba22c247c18b108f6b27ec58f45bd8b661d8c2de82a91b4d16f62bf86350ec616f432787710e8e1ed458a8bdd16351ed62bf87630b7a17648268b1109c23e0c584457f8afe2bf401389b90f6a0b9440385d7127e176440d8afe927f009c3da82e517da25d2403c93f0afe2bf401387b505ca26e457d858f17da0b9c4ba8b008f6b24fc2bf8afd13722bec2c78bed100e09a470e920d035e00ec3da82c9101602444fd8aff0dba1cfa4fdc5d90ba227ea3dac9b915f62fb42bf87b515fa07cc934937315fd26e65f68027137229ac0de8e1d05c926e60138aa5127e15fc57e89b905a209545f58a191e3629a413492e717e92fae0138aa5127e15fc57e92010dfa494c3b98bea97eb24fc0138aa5137209545f6857f15fa28640e38ffd1a6d2fb61548027154a15fc3da893f15fa286415b8b01004a306c2c9864f14d20b9c3bd85d70dfe48044dc9339097601b457d4beba6422c022bfc57f0bae17745e78b01179b0184173488580c2))) (q (q (ReplayFast.packedGroup 6 0x3542eb8e148213254412a82d101f22cdc31285d51be503c608b8b3d01363b640788b3b021229ec0b185d5166e05bc3b78dd50a3a2cf4333881d02ae265c6db8fd682df058c0788b3b0baa2cdc0848a7b103a175c220837904164bca0b1cb3d01360b4407c8c588213042408bc95105a203e49298f6723362cdc59c85890a2a03ca084cb3d013610244a840f185a216d42e980f112a21a1c32080f905623d9c7e9865f16722cdc2c4851906cd03c607c81bf167903664a8855301b22cf49518a29004a01b460d875b14f5036655b868701b20b4c16588c5214229ea06cd2e50d0e2ce455b8a290c72189407c80f11be61e3c28482530bb2036453d40f194522adc297930d1f5e133c26e8851165a23143eb8a7a81b3072459d40d585a2095485b40d192a2183c31e91d925da0f342d88bb501f2030c73a8ab681870ad400040a18c7a1a1c2d89254811717543b887770db21b2c116807503e1018e2e981f504ca1bc2027c063137a4b240158b9501c600ac0278007193a01d46264063a59210d41b9819b00c6154c1b084e30512022c0288055000e36546c78ceb06a61c3c71080d5053a335a045c0630a364b240cd84e300562e546db4063a59200ac40c901b00c62e5407140318bb207a2015c02b116e4adc1d0833f0756187461f8031261e3d92018c02b116e0eac95b83a1187e055c8a28053009e001c11d87d501ee34aa015c041011600c4197802b1be100c6018804101172efc94c904e806300ac018938e80570ce4015408985660052015c02b0062005600e801500364742042c87f050100ae24080d90816021422e802b06ba3c6400e8041137a3e9477b861d0cf609f40508395260d0216307854a8057036461f854a800335142dd8085181602246a38d45010a00046a18695195a34fc01583090712106c19487030e0e1c043998c130b6a022c1d38d4b00c211c2045c0010a0d02262e383bc810b351404285c719e603c42dd40859a82171c6798cd10b5e021421d81091a8d02162d78cd10002350c6a0808506a2171c67981091a8e0df46a240858d2a32b404480011a860c2c386870f0e3238841df80d105fe48e41448d4919c601447068bab1a99020627b84ee805b169478240019a8a1abc6a280010102058a000c3eb191615f4061813d0b5e0004671802d1a921a54656808b1a8e379c35286ab0ac633446a280850931030e0b783eb191616bc0168d490002338c6a38695195a0f546518d451a7e0e2420d80c308de11c421a84390c96045c6688bb701e204fc67940c38d2a32b404587310e5e1a9c3558de70ac604fc061416f87d6322c0168d491a8e1a546568d41086e0f546a28d3f183a4984183402d9a8a16ec1f58c8b07aa34fc6a28d470d2a32b40168d41060e1c0c3858503010a030e24c8cd0805b0fac645802d00b6017434a8cad1a8e0f5469f841b005635141c48ca302ea0004671808b0186344c0b78de711621aa41d387091a9614e4195416f8d2a32b409f8cf302de1d7c34a8cad027e33cc6898d471a7e106c6518d4b0aa23cd429c8b4314fa018408e8e31165d030e1f58c8b005a0174368877507d6322c016805d0b8e33cc5fd92ad1bf6329a016c695195a351c1f58c8b07aa34fc20d802b1a8a0e240008ce3011600b402f813d1bce1aa4384832b0a5e3cc434a83eb19160f5469f8cad0002338c0458d45005a017c09e8d471bce00ac1c4841b0d521c24194830500aa030a016c02d0b7505d634a920c826f002413b8f8700bd000634a854d1a9212d40ba8001027a483409b40019a8a351c1f58c8b0a9a35241f384b507aa34fc1c48695195a106c015817500aa01cc2788cd10112379c35286a90d9e1c2c38485031a822f9c194800103f61b4c99441fb8b6a0aec10481fb1a6913c61f58c8b0a9a352427881530cb915366a283eb19161534369c1530d5d15f61ea8d3e8a9b15341f58c8b1a8e137c34a8cad07aa34fc651841b200623122a6cd4507d6322c09e8695010e4cfc69b449981e233ca1f5c07b1a890ef60848cf282f33c3c2a641178afa045a0b1c1091841045e08b8d450b760e945d08f28822f35143578d450b76058c08b8cd11a7e35146a383890d2a32b420d8ba115d610e46a484fd07b5058e1d38c731a95045e08b80f10b5d045e69f8d451a8e0e2434a8cad083600ac28783eb02f2045c26b816309f2126425a83bd1a85045e2878cf31a7e35146a383890d2a32b420d81170da622c41d38d4b1c4e215c465859900c23c6446346d38d2a32b409f8ce309aa13c41ed457d9a8a1b4c2be87ad18411b4e1d085ba8d5f021467946958b8e33cc07d85ae8cbb33cc2e3c0851a8916ee0408c208b4316ac70a865d0d0e0fbc2d08ef68b5f30842bec0811a89113e8e78df104fd0e8e3d68114842b0e8c22784490ed906368d38694831306345e9812189be180a07cc0f90b760a240c4857d004a04844938f0115b903e62d780f90b8e07d42dd821504aa1abc2dd8289031215f401289768d5f03e42d785bb0b8e07d410a825502423c0453945c78b760a240c4857d004a04846f48f01170116be09080f9042e15f400985bb0512062401285af1e022a622bec6670b760a2407c82170242130c2e385bf0d5e15f40ff8fbb1aed1abe090866722964bba2e3c5bb0b8e1abc2dd818901f219cc49385af0afa18dc5398255042a) (ReplayFast.packedGroup 6 0x4626790531b261fbc1e3911d07860f2c2c483210b7e38747d182a9020a009497380e7025e0044290815c81cf0d2c2df84cf20a6364c3f78e1d1f4603b423083c7223a0aa497383cb004a0f0c1908bd1183e06ac3088587028a057419c91f31626039c8bd415d81f20a6410040319c9e42fc01885f10b121a3407c8321010216fc26790530d1e1a1c01981a71b260c1c3f7801f04ea08fc1e181fd16423c8c0ae81a10a92202414c823083fb08fc1ea81a7060e00c401990bf0be2020434685bf0d1e1a1c26781fd073e20120fed0531b261fbc2c4832103fa057613a8e1d05520094973815d12ed08fe26790bf0d1a020414f41fd835e152413b41a7a17e1a34267810181021a3c14f80f7899e414c1e1829d1e5d00ce04083ad00f20402018d0bf0d1a03e404085bf099e414c347868700623ac401983df07960f1c0d38d930fde44bc14c834907560e8407b82c700c20e448b1876b0e960c14080ce1d02023e8a07bc4cf217e1a348298d93010216fc75883df079644bc1e1868f03fa08fc23087b701ee38720d3c4cf20a60a740d340319c9e133c85f868d20a602043478031034e0a7414fc5bf26690a7620384ed07960f1c1ca911d203a191c7e341a78b7e393c02f839b07863cba018c081217e1a342df84cf20a61a3c6c983070062156c702812f1c9e1fbc13a81a7049a0bac14f8f77266907f618384cf1b2642fc34690530d1e19a420384b9078e09a4973912f23c60a740d383ff0a5900c618384cf1b2642fc34690530d1e07f417f84070dee12e4018823f0fde1ff45e1423f84d2002c59085e90bee4a641214031860e133c20384b9078e0eec37b8269217e1a1c14c8d930d1a03e404085bf20a61a3c0f9823f001606740d58809164208f401285e90722458c0a287b1006220c47c94307899e42fc3469053079641f42b58eda85ff42fc34381fd05321a3407c8321010216fc34782c700c20e448b1876b0e2e1d2c37d8b7d05fe01844bb81e705e22b72182d163053203e419081af05fe25f44f98e7515c50bfe5f88b80858f42fc3468321010216fc3478687047a06bc13bc29901f208041638277056203943b0905c858f3efc32987710e8e279c87989ea856309dc07c8e7518b246543158e7f24ee051a13bcbc11382174c2ea936516b5091e73a8976847b42fc34382990d1a03e419080810b7e1a3c9518231804a08061c891630efa1dac5be8b8112ee1d2c92741fd899e364c85f868d20a644ba0d2c549122e0f8a0b1c4cf07961cb496985cd025e3b6a040d0bf0d1a058c11e84cf20a60e6c2b581a503fa017402d824717c602047af8237026219a47dd826905fe06f45908e0d0bee4cf42d941fd82c608f41cd868f03fa08d4951824283fb06941f7823d099e36a403881630d1a414c1cd805b048e01745f1868f0cd23eec2fb82370a9204c433482ff05f24cf468e85b282c708f4267868d20a60e6c02d8247026206942b5868f06e219a47dd820103fa0b1c1188233178a008403985f7214e3c2c99e8f3d0b120cc41898e33092e03e42d98df702c615cc0738025129625f44c0896513962562123cf450c3e492c8b9423d8786069402a823d02f63d7a11ec247078e069425a8055047a067c22d423d847a08dc02d82010041091e0d283c3096a09dc0bd8ef905910696267897b0562133c6c9897b17ae12f425c861b0c3e10342c2839b00b60084916830504b608d41238aed034a3c92182c4cf097a12e4206897b0736016c6c982fe8563133c6c983c3078e0ac40978f5f05fe06ec2ed42ff80420b140da82368563133c13483c71b260b2410083b3004108965cf8a4082c34b240dc802b210a05846f8415b890a3a0c0ad41fb80c2401a0f4c05f07c5077e0e380008393235c1a788be8313190489a417587e63dea0b7cc8d0485058e82986f281a3169c1db40a181a2028406cc2ab12e9028651480d923b2028406882b5022f07540004109844a077a06cc0d1033202860688bcf1672045c59b80a1138e042406c41178142271c0de80d118ce183c2d584fa82130344514881923b20adc00040d181a22cdc59e80b103fd034659e80a10f6a271a058c11714f609bc05089c70cd6042459d80d1156e2cf404d881d01f21ed459b930d0a2e3b6462c888505a606bc46280d91f464a940c480b1167201a45968273012a45dc59141178212034455b8b3d013602844e380f905961ed49868c5882132cf44dc80a1138e207440d40d181a20b5c53d82cf118a099c18e40d1967a026c05089c701f231640688b390212178c01341098142271c986859f2559034659e881d01a2045c98640d18136154c05089c704be1a3c40e86670f6a19f401382a7104620e453b937b01d2267c1c7851f0c06299c8d440c38a32176403140a181e22adc07c895101862cdc2ea81b301422cf40f5879f059a0b5c53d40a181862cdc4a880f1156e066415a80271672291c2c786410142034451440c381e22adc34781090b564c0c514819923b24954061410981e22adc40e8109022f009c41182a7240e005600a87fe821304240788323156d04264a88b3d145203c455b8b390b264c843bb875521aa29a459d40f181e228a416882ef02122cf4012863112a2095408b85d5166e14749768aef0b3a42b208bc95104aa042459e862305a203e46f94109821225440788a290c6e)) (q (ReplayFast.packedGroup 6 0x250c4a5809b03fe01d411642ab92960aac04d81ff0f6a08b2155c29f10aa250c26a894b0c463b643b887b5045a3d0c7c192b1123a25044a485d110550a7e4a5894303160f94272850d12124c2214ecbe903fd092604d8ed8845b08b453790eb161908c6134868d046108f6134868704631f0c2f0883c845b0aec0138aab059608b458c811b0136180c35684df02fa1434586422d979e009c55580d9143e1a1c1658945162a466478d86a104a61e6c75e901284531a241c1420185a63d720fed1971491077e2cf82ae83ab4a3c05041a783ea012a0aac4011f5230147aa815523fd057612d893882b70cdc23a815b22024a9a067cd111bbd021e90082d104521bea025c08714ba033c54c804b152607ac41181af1246166476c87710e8e43cc54b876f1baa1c8441c80a3054e18ac3f5868f259e267c2618a83251e02843418cd5034d012e0678a9902ae07040438a5d00961fac00ac2b3002905261598000819f021c52e8199152a0ad44918a631402022e0ea81de810f3b0c49182ef0096021c54c809b1db21dc43bd86d90dfe022c54981570f6a06bc4cd80cf04aa0bdc0ae8c59045a03e40a491151129057602585d317322a5a045cbe9112a0b4c49180871532026c76c87710e8e4a8c0d790f3152e199c15482670fd6022c4cd8e710ed2028c06085291716028407c902b1505022e12a808a810f012c1558641148d012e491815d153208048f08a6d047a2a542c8862d0c9a1dbc39587770e261b2c3b88721046203e405081fd1506125c947834f088e012c124839d010e07c2124ca010196028c0248ea88097071c02581ee83fb29b40fe815d153208f4099809f02ad08f6100815d1532478407c80a102661fac87083211eda1ef43b88a830e421acc0138669252a0b920aec13302ba2a54929823c82bb29b41248553026616ac3438a6d09e62a0c03f834f02b90a1e3458495223108c60d7823115320adc1188a99026616ac839813284931654491423182ae04ca100c029026706ac5498201153204cc54a864517d222541548923004e2974536859b1db21dc43f582311f1e26244cd8c9f24e63ef2118c02714ba248c536859b1db21dc4390862b014203e48f08325248a4d947de86b3152e08c4541413397d20aa44918a6d0b363b643b887470fd620bc4cd90910d7e26240518133014247844d78a8884032a4c06c820084631f8c4cd420183fe2a64343820114da16c494242019246166c1188a97140207fc54c8687217e2a241249273040202844e583f715061d3423282b7208908063438201179e2a52124c9230b3608c454b85d1050d08c63338a01049222540368a9904ee2a5431c81c704621bec3a9855f0bae3144013822f14b908c65008667049201b454c8277152a18e444a852f0e8e08c44178c5118fe266c2eb825304be297416990b68493452c12442878a2e0a1c3a38e9b249e14ec29e8f8b13350a1e3a98a01050e2a5431c81c71876157a143c5b5174e2f3c54c42778d0e16942ee8bc9102217d2124c1ff153108fe15b83c0847b06641724231952629b45008a9503fe2a6439085150c4a165431c8687217e2a2411880a101f20c941fb8f1f0ece028c1318e5684631a1c100c4af02c62a5a0fec3730357009c17241a789c22a220d2c5170f09061619e85a31e3103162d580c482c7176486a883f1991057615b8d8e8203383c03284f880eb01d42868101056e1682080d10900ea143426a83550d1a04047c1867d0c2a09242a791e52669040603a850d09aa0d543468f830cfa461c12486d1034a17ea07bc1f5044d039e2e98c588103183c1c1407589aa1a3484d818f0067061476740318c6642da008c011010242fc34685bf099e07a400884cf006a0f8a008c081217e1a3426790530d1e1a1c3348321002210041a0833106860cdc88e873d01ce00c438e8efd23a6009497384eb00e2094482a858915ba2e045be909312ee27b49b7874e8063133c85f868d20a600441a18331010210041a083370e7a039c010911d0d1e1a1c33485b308ae00c47b083c30bd217dc3d6803300ea16f4154839280eb426484681a118223e8a019d1d30f6e090a018c011217e133c34683430201004672790bf0d1a133c829801102c6082c8b99380802301d401890bf0d1a03e419080810b7e1a3c34380f70022149c0d0823f077600cc030823c802301d407b801100620d2c1908081217e1a342df84cf02ba1d2499a83210062004403a80f7003e05741718081217e1a3c34683c3077609d407c85bf099e414c34386690bd217dc0198061047a38ac25b82e1052a2ffc6078d0280670a641c89163028a1e040198757034d057613a90bf0d0e0a641a5868d01f202042df868f004a0e448b187810eae08fc1dd815d028a00cc0d3c7b10aaa0a1a0aed2e7004a16042eb85e515da07cc2e18b8081ef02040738125047d039e00d8b1680eb004404090bf0d1a133c829899706720ccc1a2911d00ea3dc45ed8f7480eb133c85f868d20a60d14199911d0102265c57d8e2a80670a648b187812086375488b8b848023020485f868d0b7e133c99a90bf0bd617c42c480310d1a0c8404085bf099e414c347868707960f1c1ea8e4f006603dc88e8d930fde004471587b30342066c2a484b707520a6488e80f90cd208040128e69052a01d415888a080eb039429b80751891) (q (ReplayFast.packedGroup 6 0xf4a1ffc16f05c90fae982871f19010f9e24986891e1e1f2a11fc23f01823f221cdc5a707350f8e0048088879b19ac1348e1d2262067404c43c78d0e3fa21e1c59b0b1a25aa17bc2f722a90f064e2837d165d0efe71e8dca877b071c1d9c2b7022d0eb6159811687570ad40cc8116843b1f447b9821d1a4101ee6cd8be500f632721d4cb7912e2071c52143a785a209021cfc2d50481016602c8144873b3c3c36f439b8d1e4c9c15740938c8a024c6dc802085271254149439591fa03bc7384141828209b606c814482832fa4124814104da0e541cd807512e609544f4439b8ef61bfc16b814113620bc41ca414197d21ed404d824902821dc43a38bc704ce1afc84892a30a6206bc04f8b5921e62d7a136c24904da1dec37f8771072a2fa4951809f13ae258446982e316b109b60a08249072a45dc008877b0dfe2784900896a82832fa41248011028245dc5b64141802209241ca8267028209b484841418cd60e6c2e8814122ee23720a0c2d3037e1c540a0439ba2ee2dca1cac2d70cd61c5456c4393840a181c2a285cc871309a4973438384d215ba1bec1ff273a0bda1b8c09b03fd0556190815485ef0dc40f58823107206bc16b80a301360df407c82f70baa18ac1248c591bca1dc416686050e421a5c20f8be9111d0df610b852f03fe0dc41bcc26710460a9c90f8e7c86e307fc17b837105a22fa44534371813603e41b3c5d518b10bde09e806d0baa0bdc16a809b035e0d9c62c42f7827a01b404d82d50baa085c29785ff06e203e463582f686e301b404d82d50baa17fc1b3cf8f01f10bde16a85d500da026c2ff8ba920ae3b6407c85d50ee21dec3a386ff0a7a144c1b882e324e20d9c56c42e385c60bda1b8c0f9025225cc1b3d0cb12f10b7616e86d486a715646c5435189a64e747a182e4868f37e45ca412b80aa04aa19bc7f107160a7a120c5150b1e03ca11bc1a3048208da149c2b505250c162a4900085271a2c33285b1004d07662338e2c83a32d744e98b7080fb16cc2ee807c817f074457880be836f076405dc015113606dc317846901ce005423280610c9e1ddc3b787551baa02ec1a38b41060a0de205dc02505520d440db84690c5e0184325864f0ee2009400a80bb0fee208455e8fbd06a627320dbc0150176192c0db802517d20cdc14987f7105a2b2446a824905a61dc460389d906a71afc7c1832d1b310a4e19b81b7052600921a8c5170ba24b644424337836e00945f480e7002a02ec0308347082e2d6c41488d105a6316434685d313aa42fc6cc81e9865a1afa0dbc89b0029039e03a8014817f13640db8341017e07a200ac1d901ce192c030880f104e38cc19b8025174e2b7c0ab81c100290cde5f492a3049235540d7877105aa1d1c7df90f30f6a2b7a073c0bb00c2039c3da81d9101e4c6456f40e783b202ec030880f01ce3efa0ecc0c118d64244012419597d2009205dc0bb08ca3f6c05d8465032a0cdc0ec835308d218bc1a881fb0642114a1a8cb33098e23220ecc337032a02ec23281d90c5e11ac1a8836703f60c84060935686cf106445e435188d6131c1a8841916110d4603680610c5e193c3b88747250243ca0ecc19503b20cdc28b806d0cde3e3c0d78884866f0654232833706a60d9c1a888d086cf0d4c263835116950d4e25688c0866f065405d846508d60cdc03a81f8866f0d4411683371b310d4620192891a7a101421141d991aa131c5a7419581760d440ca80bb03b201d41a34195817613fc0ca835308d20d9c05d846506e201d41bcc245167d0dc605d80610bb214641b88373910200921b8c62f049214043bb84371f950d9e05d807516810d4e05d835188ca01b412486b10edd0a4e12487710e8e01845ee4195817619bc339846500c23a0c149819500da18ac12487711d360d4489181fb06423ca412283bb1bd62c9a1a8c8d509922ca2149c075017702ec14980f903b3119474440bb81f2119472080bb227e03e205dc29301f2130c23281d9017610cc315832103f603e41a0877e85270a4c23288cf08d64c94030850124d603e42ec8350852703e42328061052649ac467862b08d6193c9d687770ede1d546ea830506a3242c2d3814085270a4c07c84c300c201ac02e83510efe0f8c5d98b548527018462b83450526004c02580f90dda0d4407c8b4916aa127480891b914621b0c561435188d644fc9d6429381f2130c23288cf08d64eb419b890b0a86169c1494345a2f227721a1c7d316150cfe0de827e867b0b2c3c443338d9236fa198ccdd1b4203b466542e385a2175436c87bb231109de7b382768093012436340f78ba603da071c27f01c6146c6db41d78c4a0b8a06ac63701a906360eb818c83a7146c0e9432f985e1cfa195cbe9084d0ca62628f268647131478f4311a5121962185c0170dd10c262f38caa860f187c18843058c6610aa17fc61f10f10b8e2e8881685c307043ff4079807e01e2163c06b11650ac627287be81870b3406142ab8286452a14fc943053e124c34482ab056e1f2a155c2ab05620b1c2d5829e858f0a7c11685d11292199c3ce894285570aac2c482b1853e250c15b8fea855706bc4a1829f05562f3c4a342ab80ea08b4013892b05563f9c3a786ff23e243ac48e42ab853e05f4582429f9296250c14f885505560ac476c877100ea08b429984c70992250427f893c8563) (ReplayFast.packedGroup 6 0x1a8c5934069849209b2032c06513ae017c5ac85d500922b1c06c8961146a06cc90080d50df6089c2eb81f300d2166c628857e80d31d1c4eb805f16b206cc2ea924f0a7a285c5af4065828a017c5ac89d700ca2d84349406592c201249008ac680930a4c0a28b5300be2d640f5824901361dc43a38823035e43cc024405f80ea2d4a024d01716bd00fe0508075157200fc55d8049157e162c346805f141209243b884d51f5e2af4985832680bf012455f807515720a245d38d5f00d9012601f8abb125a374c1de8a08808b01d44d38ab9007e2aec496882f0e8a1b84022800b141246648758a56808b01d40228abf134e2ae401f8abb08fe16c4762848f1412400c024878c808b2ae44d385d5007e2aec9d4892c8083199c473800b06ae01b201fcbcf157e028403a8ab90d1a00fc0058ba700da135c7d7403f81423e0c55a8bcf157e01d455c892d0b323b643b78dd50c56169c4738c55157a175c0fd911306424484559402384be24da00cc2ad133d005620a867524020782005c2a904ce09fc005803b1ce1002e00a8007049e002c4ba8589003216cc8129027003e003c0de85470b962c4c02f8ed90ef61bfc4dd803f00ca086a00cc007002a066c00c8041172a008c13386450ad218848e48dcb23fa002c0038589002a066c00c8041172a099c32285690c42372c8e481af004625d447f8045241a028c034822d037a2fa42bc40698afe01a41a18b1f0c6a1e2a022c027002a073c68f864504ce01045ca8e230016001c2c4824f033600642b486211b9647240d7802312ea057c022828114d6028c116806906861ad458f40698afe18bc05d917115ea26bc58440458b3e3c5a011c01512ea001c1338027004629ac79285b3036a06ec0208569172a325c69340239ce2005413380191e4a00ec0cd8e8f068e026200cc027192d005694c802704ce001c4ba8019003e325c00a80230cd63874906939d017a02b403c8069008a06e490480ce808b415c34684112135008e133800712ea006400f8f8102ee00540138ffd05d2094484040199ce2002c00a897517d200645898157045a0df44dd40198016009c00a93970076028c2bf8975000e02b406084971c6603e40b980190372004414b4019835e162411687b71a4601f43ee401592ea001c2c4800b053e099c013828114d63c9401d822d0b6606bc0da86451f02023c64b834702ee008437980690e3a3cac47f9167077e161c07580ef17d217b406988b51aea400c00a8ab1117e4d3c58f400784ce0aa413f800b000e027c2bf804503120aa49ce801900f6368471980750d1a036c2de807f26ea363c08084371b4500661548267050202b402281890541001e02281890552099c3228281007602b400c80070e3a008c8978f1720ae4a64887402380162fa404d88bf273a2bdc264802715620b4c1548267050202b401d80070e3a028c0da81bd0d7e1bcc11688ff16162c7c1fb85d10e4631cc7198095079a0d9200cd39d0552099c14080450312009c5de807b1b42008c0da81bd003202148b381ca810b1c5471940198c8a4e74154826705024af4056803b177e006437984531c65008e02282a91b4201ec5de8267050202b401d939d0c8a06240118bbf00321c7471980751e2e415c8874023835e002c14f8267004e023440a8f17010a039c8b38022810b2ac458f89c301ee29d2022d19b0552009c065810f00822e540cd80d704ce0a049ce9209007602b464b8085008a349c7948496821f0aa413388a281af032c154839481970aa413382810c82191c1548103018203fc24b86450c8201d43b18d02811b3ff43f840658bb22c4201fc00b053e009c0a08a71155a22344df400b8552002a00cc2672532027c0cd808522ce1e9a005c01900160e741ba401f80ea16ca00cd2a3003e0aa400c80cb0016099c01f9353172a424405180c101de3a9c32086450b661d8c046401f80320aa41338ee50032037c15480cb0016099c0138b9500ca007c19a83130c820a8c00082812546028c077826b011a026c0b581451c660d4a046cd8f189a0e14198401f804e007a032c2670c8a0c4c00f4023992e37c200fd2a3192e4bc200cc00b04ce0aa400c86410c8a0e7413f826b0ea100661548267004e0a9464b80190cd63874189819b25e500661548267054a09340138c9717d233d48d0839d022a043c5ca80c1007a4af4056831303a637c453580210c420c1c7fe8bb10246064c63382a914d6055c005814500ea125c21a89ed0fa2088c10e8c79043231ec1a68c850046023471a400b84ce009c00c830d0f72002c1ce801f00ca0aa41528c97049a21fc3c84065803e00641ce830d0f72099c15480df01ae2e543e2803f0505007e00c830d003e002c0138e8480172efc18692f3061a006c0058bbf055239342278348803f0dac1b481cd253100660328319062e0c54006801d0032007c133802705522fa41a38f2b1a4e01a43208ff120160dbc742839d241a0e2c2d9833f1efa15e44a6821280cb0aa4032416b80ea1d8a071c21506d1026604c851b038501961ce8267004e2e541c5840b00ca15c42b38575071e05dc22a8e95088a0ba4726920d01d203bc287816a80cb102c13385b306da0dac03280e288171ee413386871ece39bc1b6845108921f2211bc819046d021630e8525010910260dd9014880b163c22643d38966))))) (q (q (q (ReplayFast.packedGroup 6 0x73c0e681fb05a601f41ec8ad483f707340fd41cf839a073c0e581d303f701f447041d385aa0b4c4f289011356298c1d581c71315073e0e782d505a627940cc89aa839f21c447082d1033222920e6c5b504d219ac31581570f6a01840e081b9103e0bfc327876f1baa445c0e58ff5011200920e5c9e105aa23720cdc2490ee21d1c2da8061035e43cc0cd8a8b11b60b4c16b8ace8337099c124876f1baa16d43da81b9133219ac88b82ff1fea05020c9c25301cd062664b80ffa07a208c0da920707c60084153883900160cb45f982dd01f6317c1f680ff0761033e295801b0416033c7408d2e82f30a240368067004a199c38a8ad680cf0a24012818900ce05e412985890bee0a24012806d0312019c0bc82530b1217745fd8b7882f30a240c982d30c620bc485c90b70bae0a242c4806d02f20a2415784df0dfa1dcc6e6846519e21be46ea828900da31544069034832701b4475852311ea239c471406783120a2403680250c62193c17387710ef6175c37f819305e244ac67e82d300ce23aa0c9c6ed0326217c12a887511d634a40f992af1b92225a0c9c0831d49062614481890336094c346819303473af4173419b8512062403680250c62064c327877b0dfe0bc4895823119f9064e144806d0b12164c42f8c550bae0b4c2c48631216e094c5fd418980da062403686310c9e1dec37f822f11c506262c9897082f323ac5bc82d30b1231cc232869c82ef09a4164825f0472202c00887a3231d05ce13482c910163e8c11d80110f4505ae335871512ed057e0d1925882872b7c5be4123890239aa08dc4910489035e0608430809b035c026811b0d12124c15b86610c1a18f40918fe1160d048e02680d702361a2415b84930cc218f40138aad0016288409188bb05a640a42bf83e709c243340be812c8247046c06b81432349046e08d8bcf01ad046e0268b0e81df18942ea8e74809b009c026829f0016046c2a9817301ad01360268793222d013674d800b009a046c09180d700fa08b428a80ef0ce21a6414f858f02be17642e091d703e6090a0afc8bd05a62aba077c0d700fa08b4312800b023603bc2a987170ba205da026c00b01ae057c02684df18062872026c0d7024605e42ec8553053e01f4116858f0a2a08dc0b586710c661d641fd804d229505e606b8553023605de14f8173877a288a0b5c29f02be046c5118519024603bc06b807d045a163c3ae415f8aa6035c1de829e82370a7c333855301ae002c343811b038e377c50e412381ae01f409180ef0aa6035c116829f074e002c1de89868247009c2a980d700160a7c1de8a068237002c1d980d681df046c013800b01de0b9208dc29f0512154c1de80d6822314541328633038e163c8cc80cd0dc61b9c96f8755087a1582077c4c301ae002c84d86891439036e013800b0049035e00580db143203bc06d800b01ad043e436832e821b007c2f9410b8422400a080c25b049503be01380ef00ea2aa2077c0db053e1ed403a80070b123b643bd86ff01dd001e3da800b004e0abc00340efa40226ea06dcb1321d6036a073c68d1d7901e603c89b681b7036c005811a81b701d458940d783fe08b2069d211244240649198110819f09d472540bb88da028204ac22514a5023e2638716810b0214313859f00ea110c05040858b3e01d40478085088603e2047d0331702174c4f6408580ea091c2cf903300ea27b2040c07512ed01fe12a83332401001e03f867b00ea01f400380250c56055c28e8f190ff6139c042808f012a19443bd86ff2402001c31586510eee1b2c0d780bb1376032c6a9808103dd032e4c681c713d102560ab81c10372001c93f8465012a3ae44aa86932401025684a80af2741023e03f867b00ea0a7c047846b08da25747c880a0811f01f40078761010a001c03a869d1221021603a893300ea01f400380251e3214741908085140e2ab49908c1b0ee229543908011244e2a9c01f91ad000902160ab81af000e00943fd80750b3a3b643bb86cb15b2283c0e381ef073216740ab8007004a1fec0d78c09038e3bb46ac82530216043404187ec80ff021403f85f30bae01d4499808f155a1674173408580fe17cc2eb8085012a035417380bb8b2616744df4095800e01d4522808f8b260b9a042c075053e45d4173407f80fe14742f985d71e32139c003925500fa0514042807d001e01d44bb807d072201d44f6808d84aa00c2042c51d02f201f40038ab1127628542ca8d79038e30ac040c3811aad01fe03a807d000e009456e807500fe104c07c862700fa003c00380250722051404089812046241a040c07d010226444fb89c30b2a058a040c2551be601f403a85d3170101fe003802500fa0c4401f8a2d08b2256406a89ce80fb01f42d5828680fb036403f807d24223fea03fc5ab0d0e17ea03ec68700f2020403c82be80f74a9c2fc4079858e16b41ec806980160b92032c5190ab9017e024805f16b1012602485d116be199c38a8b5280930124563862500ca03640a08069028a2d84542876f0ee60b2c3568dd50eca284c0be84c309be2f845a9406580ca1e4c5a980491daa01e2032c04900ca00940a28a351cc6137c5a9807b1806234a03dca3516a63e0c5a68625189e43ac5424065946a019402486250cce2d4c1ab8f8311a601b45a68c4f028a08f4542407980922b1c1ab830111a6) (ReplayFast.packedGroup 6 0x289459a80490f261354248811b2562400c0a2911f16ed012663b85d125622dda016c04d006e00b44b780b516e2166c0138ad511c2024c0248b350182029c87e80a5044227941909201213e41c2053c049166a25bc07789e5014b030441b8fdd1caa0c2c71e867716d501264b7859b0992165c5bb86670e2a2daa016c04d016a0adc0528465014e119c024802d169611ec5b2404992b611ec4b3402d856e002c016904500920ecc0e38a2e814f0adc11f800b014d029615b823f00160294053c02d129e289c1de8b30814b0adc11f804d0126032405284150d0e00b41e1859712da4eac4b340a5856e002c0528883005a052408b40a5809a032415b8027099204240a080a50d0e40a456083eb005a2b42052c6370992166c1928ea50df61bf43a387210dca3204212841d014a029c302860907f214fc14781b11c690506264804d0192166c00580930b2e28fc333879d14710426005817d02122c0c51c41098192024c0be84c9009a166c15b8597208e013419282b70212124c5a48b6907d609dc5b34109801636143d6812c81930adc11f800b016a024c46d81f9019205f45b2849307ce11ec09640c9804e2b3c0058a3b12d2189c15b804d219a33b475284df0df61bf437c86b90dda1c843728dd5199203240518e59151649048cc814116d903260ec814f0296107c5a5805702320fcc31f8483197611740748d00816b00dc03e807516d502262d690df25da0ce4918851d122e4a9c83140378112002c01b81570b5a4a0c91892f0806f0224124877b0dfe1dbc6ea8771001602d401b809302b606140df837d180e03240848414837f26644d591f11cee05f426f8f3713b906164b48a8b13be2234567415b811209243b88721001602d404982a71072208c903868f014606a43db81c30a86005c0d0899f11020b7c07c83c1065e27c494782f71695022601b806d030a022451d8a8b02f2306c013868f02b626145b6408982ae070493f81cb05c202240df418580da02d401b862312422404487896904ca01d4094901f12da14749768184821319bc05a80370c5601b4124800b0ee21dec08486ff06fa45b40648a79039a223480b81e08397061406d41bf9732009205ac1bf039e03fc0e585d104921dec37f800b016a00dc26a81d309aa4ac43468ad323e207b60be8daa83a74ac454741cf837e00dc04989f1039e4e7453c41cf837e024c4f884c3039609243bd86ff0ee21ddc005809b016a4ac4346867d0832073c0e685652319073e9588419039a2d44193847704a617647758ad0839b024c46f8c771665072e3da8037151606fc124877b0dfe1dbc6ea800b016a03fc56791f11cee05f426f8f36837f02d43da8037012601b451d8a8b12d205e460d802716da056c2eb819b248207cc0a09259037e07b40fc419b84ca18ac37786f50ee61b943cd8f6d0c9e398c2328fcd0b12137c6788b4a82b728ec60d8b6d07362f320a0c1f30bae16e492c8b6e816b1ed405a806d16c902d63da8b65273a026c04980f918b21744419893f16d100de01b852f00da02d415489fc8213213441a40c982b62c9205ac03700da09243bd86ff0ee21d1c16b809b016a2f744f188df12da0b8c56940b5806e01b4124876f1baa19ac05a8141222e1c545b440b5a1d62da401b806d04921dc43a3800b01362efc04990f3016a06bc07c8fa304e6122c0644037806e43ac5b2403782122efc3da815701b60ce448b92a7006d0426084800b004e06140bc8a3a830b009c0058075000e077c2c489671472055c0d787b501260614566825513b906661bd92d70ac1061676c877b0dfe3bb4178921482132e644fe81cb02f20aa451d40938212024c0cc82d303362b3c0c281cb856627f20c2c19b021225a40498b6f03320b4c56782d7147606145b8806102c62db401382d513f2277a0cdc19905a60b540c280930336279456a802705ae072c70e8e93000227e45d141cb833606140cc82d305662b520cdc19905a60b5404982bb021201b40e58e1d13fa0b5c0cd8ad283970aa40364199830a024c08488db11c201b40cc82d7114906661688871030a238408488db00da09243b78dd510b6166404982bb0ce2066446f819b25450666315820514b243c40b94185979e061414988dd05a62b420c2c293030a024c08486730332229446d83a70b1e21c406c888302c608f446f419985260614049810905a6074c567858f01b228340b1823d15a5061649882d310b5024e80781cd059e248452d80931522298c1d58199108227fa049c1cd059e24840848a8b201e296c3f381cb030a19c4315806d0b3220e44119207035e066c0da8de517522a3c8c98513151a024c4dc85c8839b072c80781090ce619c43d2885b114a236c0e688e10c5601b42cc824904ce20e441192070ee2028c0d781b50e8e37945d490f30a26237446f830f0c8a199c466862120560efc46141cd90b6298c1d58199110605260e388dc8213052480781cb0f6a06f40e682cf114a042447041cd94b6042454841cb830a21c41678998830b0b3416a8892829305240e78871039a237c1688a69114905260e781cd05aa0b4c4f189ab05ae009c4c581d313ca055c74981490396061483a89bd138a0c849b289d0829324040e3814883a70b5416989ab0c9606640e981ca839f073413487b5037a0cfc14688df16ee0b4c15a8ad2839b)) (q (ReplayFast.packedGroup 6 0x7846038868828309243bd86ff027f1eac0c98eea827b01b4124877b0dfe1dbc6ea8771027214bc311837d009626b4439812901f2032441287ab1cee3bac45585d709be094c2fb907d0b4e4b8c1a24139853a14bc03682a9254639c405e87b7002221da099c52f03fe026c12487710e8e2fa49518dbd035e415c5df90f325e6033c73f4129944a0322078c6ad18b241340be84c304ad021e078808715c62114013897d02520acc4cf8a4f01160d845be802709020acc348818f12c63a8a094c08715c604cc5278839054e04a43ca802d004e03c454e8be911de04e408e8ce9110213ba099c1290f2a00b40438ae301e22a746358b430fb6049c477408b8512022c0a240f196fa021c7c48ae2810f2df407888ef05de43ac0438a9c81e32df409e812905de03c48758a9c825319a438a8b7c822f13f42829002810f021c084cf830059021e26b92b115c6042408c828b170a25f415d89f3091a458c12a920101ee4e6c04386fb035e293c02b86ed04ce059490b8f5b02fa17f45a184c505e9042626b92b1170a2b8c4be828b13e646e4733920081e300b415d884511de131c0e880f10c6e353c7da8a4e81e300b447784c706a22d0c1fb811d01e2137c76940f1857600b447784c703a211f480140db80c21402065c239048609a4164880b00224ad4848405f86ee0ec402640498082012402080cb179e017a065c92f038e154c14483b30081012606c8a0a80832b2c06580c9125e01244d48041158a055c0e081b90ff200943fa92f081970324497804913520104562851d00824bb4562404186e2010462b40498c561ed4562837100922b244d981b71cb901263338715158501063a381b3105e017c3a3804921e62b2413b8acb008209dc56587f906fa07fc4d488ff0d7d012674d87470c4a16242cd8599009a2b2c024863d01b2122413b80f91592174428b8bf10e2e0c8463f8c510bae44dc2e083bb03e62f2c12184e88193002c00340c39cc6290a05dc8890c76235a05ac267240e208c1538f171f0102ce5e382051e9238340fb40af899e00b204cc9af0059001e057800700520262003c0db015e1624003409981660264013804d0c5600fc236864d0ee21c84057927f0f6a036c0ab81c105860134236864b001e077c003826b25963b2c01640999db21dbc3708dd50eee1d5436587710e4202bc3da815724fe036c33381c1037209e431581af0a3a009c02680b5005a02cc01f846d000a0c842a5809903be01d456c8a0f038e06640f740998c9624cc00f809922ee24ba059c0af01b649fc76c876f1baa02d4016877b0dfe1dc439b87210f6a192c02680b3001e01d409480bb120603c442e891107ee34b4752813f1992076c25340b582ae4acc7ca40b39db21dec37f80af0f6a055c06d81af03be01d490080cb04b23bb2057c1ff015102ae8648e1e815302a401380250c9621bc05580b3015e02d40638cd308ca030c7f7817d237e0322061c0270c96009443780a9016602ac05a80af14060b2c34040b5804a05e43ef82e71486175c060912d269a187c1df40af804a2efc134838323a638f43e18179036a10bc05787d9148502ce05580270c9600944378ed90ef61bfc05a80b302f102d647c89128157009c0548a1102f20cac56b40a9804e0094333864b10de02d4054835715ad02a6013804d004a192c43780c3015218c4327877b0dfe02d40598024815302a4013864b009a009443780b50172030c92f817d1fdd02a608482d1004e192c026802510de02d405c80c30c62193c3b78dd50aee1f3c7d18cc91a3612ac2eb89e709ae062c05488910155042616580270c96009443780b50706032633383570265030e05a80251456244c76c846d0ef61bfc6ec920105e6175c4c782cb0976280a05ac179110e28440bf81790c56221c1008a108167199c1ab87c712e1029e26f8175005901ae0c6815e80b30dd402640498c7a08a201bc1651c0608e2016c037055600b201bc059006e00b40248025014e4bbc51d80b5151601ac5b68c1b12d101ae01b80a700b20124012806b042e00b497780b501663b642c48a3b1516099489d8d290bba3d0429181f317620af40cd9222816b0164053802d006e012401292ef10762d92035c03700b201240128667005a02d41ab80a700d62d9205ac0a7006e01640248025005a4bbc4ef40b38ef61bfc02c8184814f01240ff803680b3016401680a5801e024e347827080d71ed401b406384be161416b820526960b6c0ac826905b10166093802c806f20dc0168037152201645b892ef00ea003c03580b30e362ddc97689e5166a03e40a285d303ea176409d84630c4e2b9202cc037152200b426e80491482016456a806313ca017404986eb023248d2049c02d00c62bfc4f24063806e2a4402c8ad50092290403190111b922ddc0f98d29028a1b344b740638dda1bec900896e80b300dc5488049148200b426e868f259e2ddc28b93af13ca0b340618063028a175c784802680932fa40164037805a00dc5b880490f06279424d8ad504d225bc5f48a411cf61b3402c4049805a1e0c5f74037a5de01ac5f74031864a0132016c037056e00dc0168d6d006e00b415c8049006e00c45068931077a2b42018c049006e00b40498c7f18a2094c2eb80311f5a28f2018c0930061012606c8037806e2dac01b80b516e22384016809309aa) (q (ReplayFast.packedGroup 6 0x4f600387d48273001c5244133800e2a82094c0071345048e0038a048237001c54040ff800e2642078c007115d037e003889c81b7001c49440c9800e276a061c00712c902ce00389068163001c49d40a9800e246204fc00711ad026e00388888133001c4ac4067800e232a031c00711362e02019c0071301008e200802c802b19ac1378620800f001c3da800700660a2c03180330046019c00a8b790096306c5f48a42800f02a404f809b00c600cc003866700ce00540588a0301321dec37f888d15e62842058c09f0066008c0038667002a02c41ab8b78816302a404f80630066019c00a932118361dec37f9201024e297a054c09f0136018c0118067002a260c4f7409f8246001a031c0070246018c04d8033000e218424d803280c7026c019800700c60e0a04dcbe9006502660118067002a4c84525409381d6201a032c1b925e6011600e82e120ad00ce00386670e2a032451280450046001c00a864b055200cc3da909108124a8c05180ad013e06d40b3812b25a221fc1198aa28067001c02282a9019202240308a2504921dec37f809b0046019c00a864b0162012c0328ad725aa050c0194061802227f2022c133002a011401183a914860eb40bc404586aa001a011c129002a011405480070c962894011806102863db43b8873701261d047a0409381f20eec1e5802d206a1c12030c129002a011405488e7000d01161338023000e148c32286670c420fcc12487710e6e04a400a80c9144a177491e88e726620eec07c802d206a128a011c0070c160322003c061008a008c3da8007012602ca021c64700860a92030c04500460f640648267063a0222022c0230f6a03240ca8088804b112c1dc40238192289400a813f0046009404c80c3019222040a3402581320094011813f0186018400a8c59008a07e2061c0f9002a01846be8c5881330094011801505622722032c0150279011626580c8804b008c09f8067002a00940328099008a43ac09c811b02822f7a022c065036e018482e801503f219a426180c309923da40788044818719a400a8f6901e222a2032c0f9002a06dc030806520ba02666bd82d7028d01964e082490ef61bfc3b88737036e018400a803317be0194008813d0271019600a802d206a036c19485b716f500ce41c84b301460262012c1b700c200540128a330c9a1dbc6ea8033096640d40614033802a0dcc0544023802a008c5bd90eb002a008c09f88ed00c23b643b886ed15360b3c7c1802d023a2e9452680ff2545008e030814900ca008c03280df01921354346803320a103fe0308067035e1a3476c87770d961c545d781f104a6068a06fd0eb00cb018476c87770eaa019c00a80ff00ca02a40128a430d1e097c86a8f3916f1019603080c91db21ddc3aa862b002a00440168f6f09be43b406f884906960d845bc85d900c903fe0308ed90ef61bfc025814b0192005407f8ad71dd61eac12985d70bb217dc2d38b78829701840a4c6c1004904fe5f48127004904f644689e682732a6c2e9899c826703243da8088825332f40644121a5b600b2059c089000d019e00a80c901660484094893512e2244c9458066825302cc09080250247147497680c8824302cc06483e30242055c0e081b924fe0eba090c0c9002a22044b840b3802a026c5f482a9016631ac41c80a302421f0442f8953133e1324815895e824302cc41c80a3104631ac12487710e4203240dc8cbd0fd201d44ae80f903a902ce00a80b3126a01d449940b3802a02cc4b8814121d62492059c7b517d20224064400389b2449c001408f978e4abc1028f490166097444583c50bbe0fc200bcb950e29005600a81ff002e062435f401783fe005400b80c9065a424405192a3036a0aa45f48a2504ce09243b78dd50ee21c8499e802d02421b440478f2907b6155c33d85d70bf6169c8fd81b71a5a3f5a047c02d065a028c51282490ee21c843258e2906360f5c0918adb011d0486064933d005a0cb484880a3144a09243b887210c9637fc1ee8cb10636048c047c1b71a5a02c200bc01503fe005c9aa92a307921afa00bc0c9002a07fc047860b03d2005c3f44047808e09f463185ef2699023e064832d067600543338715144a07fc09981290022133c259808f20a60482099c8270d7d04a60ff832104921dc4390802d000a192c3338715019228940584121a2e6396c7bd408f840634ca00ac01503d6023c1be811b8192048448f408f802a07ac2978823240e346c3db808f13720bf2047c0c9011e046c51289cc823700540f588390146032404782490ee21c84259802d1a5a06dc4f5811b25a9023e00a81eb04921dc43a3809b21e606bc411406d897200b2020c11f0059005614e813d025201b412487710e8e026c00a8041011e21a4429924f20e213d4456408f80da09243b78dd5013604cc356843f1ced010600a806d0266010404785d501e3026c078408f80da0054020809b0266023c33780f0811f04e402082490ee204cc31187170ba209243bd86ff011e04fc4d0408f838a0922020c0c904921dc409c864b0c4600fc264808f1326209497a84cb008246ec718408f813604cc1b3401580da026c099852f005a00542638355011e2f7c62c408f898e09243b881390266188c7de808f0ba205044d04015827201b4124877b0dfe1dc40998149002a301c09f88668293) (ReplayFast.packedGroup 6 0x6bc68d80c11a460c842c4801b016e440c031836109020ed2031c13700c5006e1348e2b0036083c9154091a2ce369428d84211be1007608781c504d22efc9438145022600742d6802b259238ac17080450372025c04892f304d213ac6fd9322803b07140a281130102005400581c5022600cc2ec81630039044e0198011053206c4810410f84d219ac01380891ed202bc2858e2b05b6346c915410d834a00ca085cddd074503863478ea28037006c13a819f033a202c91540c180221e1205dc6011efd01b6313806c811b05e4165804a80e7137426a808d0cf219ec78a8167015e01cc050811d028a130c1fb817917b2015409c92e30331023626a814880e71354025406d898a330a009d0eb09362fa43c180130f064bbc430406b81820434099403d817601b200ac1450ec604fc040400d82aa366a004c015001a00243f2803d113d007603e81c501fe02340a7401584d200749368efb002900762ef811f1ef9005628e80b7002a01ac936801d01c201cc08b810e80e702dc164819d04120084039810d02f604c2070c0b724da314c4ab8113024a08240398117021604c200ec51d016e0054936801c819701f4040401d8196007400d934110fe038200ac647002900b6057812f005901361bf804c82ab0e040264153872e01320a8c387009904fe2ca804c826f166c0264135869e0132016c4bd005904ce25f802c82631304016412f879600b208fc3cf0059045e097802c821b0f44016410b89da00b2065c13100590306206802c817f103c01640bb899a00b205bc4070059023e334802c81170b2c78d402b8b5a00aa035c06b0ff5003e03e800e8107131c0cb40638022073a02dd38d094d015640184a4803f066c0fa82c0802300440318055005a19a4825805b003e1004684808b1c260b9202ac01100c6121c04780bf01160154263809f01be0ff4041809b04ca31cc019808700aa02ec031801103ae0c840608220811f007c184805500c6004424384ff02163b4202dc487085901569438062803f018c512801100aa11cc346801f18dd01560458063028a0044261866f0c66016c043808f0d1a28940a280cb09be02dc512804d0b1a19fc3c98747064e015487740cb88022894026858d17c23d8408f8f7b07760544019829b0bb2211a047c0110d1a018c512804d028a016c0438633005a131c0e981c9011e02de2eb810c811f380441f867e80b7018c02d8010811743ac0084083a73a018e0df8f830021016e512801f0621004602d819501f20d04965803308023e6c337801125ee1e840a283bb1d39016e0ca8011010e03e4512804d032a19cc0e681490b36002c09c854120d200cc3a280c10d3501560aa803280a7009c0a4818f02f2059c03c82d30286480437d8c7700520282017c589064215ea001c003006600bc835808700a643ac0218011144a01340b58173120a166c0d78195022e348a001c02f00a6010c512825d011e0e4c3c1800302ba0be2001c0cf00aa016c1ea80210006024409b402fa1d603e4029866b00c6010c008802d177e09a40b5817310160b240de81bb010e1e0c898813502e22eb49068ead010600bc01980a107ee02dc039825101160134787859b1dd21d32045c08b0bed02de00e891b00160a541af8e38805f014c041826910160b240088173037a1e0c5d68171023243ac5df802d1a52087c1978edb0c1e17341dd83c51e9217dc2d9802f038602dc25487390f322942041c04302e61e0c11a80ca80a743ac021820500660b140298063205a00440ca8079010e1744312817902ce0b4c67680831be5022e2c485a70116051208bc17905a6059a045c9fb0bb218cc0d78c7503e605ca031c0630116010c76340638116010c031816d04d20aa4175818102a60572031c06302da010c0c8408b8116010c0b6811705ca0ba45f48dfa822f022c0b6804324260642045c04302da018c3468ece80c71a3408b909a8087009c12f868f008600cc031816d1eb1018e81e889880870f64043868f04be17ec2c489f9028a17e42eb91d70ea6018c1f78043060614340a282a70c6607542af4043a75e018c037825f19061a3c2fc83ef011601c41ec80870bf6162423b87970bae27e417d82ed035e3a3c43e81f302ee1adc41c826701d20a9402186291fb2070c342408b802214d2031c9f904be1a3c2fc85b50bd100ce031803306a2055a019c033005a3e0c0ab40378f0237cc3c48ec104a605f402e80368067055c045803300ea06c2019c06302b6022c09f82d102b2131431387170df64804019408b811643ac099408b81160a2c0af41d9a4a2020c19e408b823a3a8438a4007800e022a043c007010d02ee00380ba82d7001c0b54095800e0252042c00701090206003808083ab001c0fe41c9800e07220e9c00726c10516003814483a3001c5b141cf800e29fa0e6c0071531072e0038778838b001c1c841c3800e35720dfc00707d106de00384588363001c8b141a3800e117a0cdc00708c50276003809c816f001c05b4199800e43fa0cac00721f9063e0038842831b001c51b418b800e2a1a0c4c00716ad06160038a6482f3001c56e4175800e218a0b3c00711d10596003887a82bf001c479415b800e2ba20acc007168d055e0038b80829f001c50a414b800e28b20a4c00712ed051e00389ce8287001c4f64141800e26d209fc00713ed)))) (q (q (ReplayFast.packedGroup 6 0x19a016c01107ee00b40a7809b0f1210fc779402d8022313c0ec80f0805704e46278166803b00940078299051605e407c800509ba0b2c01b4015804a003c04381090142189c012810901f20014016801500561e0476081791be6094c6b085b5015e0254097850923d606d40dd801c805700e40124015804a000c0058015039600fc26e929103d100560168627021203e4002876b0e9604240978015247a0c840158144805b189c012810901f20014019802d064200c401a803f80062fdc0e54035821205e46f98253015e0f6c1dd8d0f1d3a175c4328144805b00cc3138025021203e4002803500721c5c0868e190dc61bec01640398006023201ac0250212000c01a8be9039500d607c800517aa0432016c14903ba079c775814f0c6e476a015d37702910096015803500ea0a6404390eb0d1a13540168039000a00647d78357011e00fc2628025013100fe0198075010e135460387810ed61bec3ab86c5007e036c7758193218100fe0d990831e96043200cd0eb00ea021c3468011180e1e043c98ec10032002c00881ed0f1100660088e7501b605d40549049003100ae01a802d0072011c00580ff007e00aa023d0eb0252051c03a82990d1a1354002804706ae016c047833d1a0a05f47d080c8808f00440f6833c807f01d4043851721d604a40a38299000a18dc132803f002205940bf833c807f0d5c02d8b8d011d00d60a18149005a00d401980f9000a39d43138299007e052c00590df011206bc00980f7023500fe06a8085036d00d607c802d000a00fc0a38047006a0a62023c099000a39d201fc0f9005a00e400286270e2e1e0437d8735007e48f41dd812f0652050c0a48199111a0024025403f8286051407c8005007200d40438241029100d69778b9900a500b6016808700ea05e2016c0b1007e050401c8005036600b40c280470066145c01a81f500ae017400880c1048201543e68031028a19ec4c2405d8072011c019803500ae0504016818503ea02c40d9803f000a137402a805b898a042407c40558066309c08683bb2291011e016803f000a199c023835702f1011e0c28141016200e400880f1008e01361208144808f48f41dd812f023a01b201cc1c50026068a01ac517028202c40d9803f000a00b40c281f504561b6c36b87430eae20bc5f885c52182051419080310776175c6888f08805b43ac0bc4025828e046c01f81b301de03dc07c92b10065006613280f5242e313c08c802d0065003e64b8078800b003c04385d100660134333800509ba37bc02e8101211602e40b44005806a02840238055006a006400780870ba200cc33786710062001401c8e3302ce18dc030873b0f36398c26f812107ee047402d8024800b00cc09c866f0ce20184394879b000a10740538e6280c3099435086f51c5e490498d81d480ab0064005404d806a0132023c00f010e174401986670e2a003c04385d5008e050a00cc00f010e174401983550032013600780870baa050a00cc00f010e1744019866700321c54023c0030095006600780870ba200cc01a801902ce199c26e8def00ba040494887e12116011c0b44019809a0064007808703121744019866d10d604bc04a923d028a04440a4404d8086000c00780870ba200cc84892a3015a02f40da812b247a01cc783891507bd00d600780870ba200ae1aa80328033003c04385d10066199c01587150032000c30581450c66012c012c145001e021c28a85d10066052401281388057006400780870ba200cc30581450c6614542ea8009025203fc059802584ca19b433881c72332033437184df093e048200cc00f010e17540128043027a0062012c00f010e17540128141001e021c2ea813d0c8e1744019866704ce00ac05b80150c420cec94d86dc80572fa400780870baa051c1fb8009025219bc0b28143023a11e480184df00a9009600780870ba200cc3058187000601cc78386be801f01d4007803500c2009c0058c9700f2002401281df028a032c0bc814302720954045804a804b325c03c80750066174c0a1400f814a00d49778c97001e2e74062802b225e31a40128bca806b00d401985d300ea013464b80790285018619c80890b5a48a2026c043004e4bb409d8088806b01d45cc84971c6600d45cc80750016009c1c481df028a079402681d51aa101365cc8075026a062201acb99001606aa00ec11900d604cc05f8020801b00340a8804d188d00360068c4c80370d847e840098026002200ac0af025e0f6a004c269177e19ac00d80090c86459c04885dd0c16148c694862100160abc013842124d2082c104830f214a0c2443f803501c6115414280d3192a01ea004c01b003a29a4030801b003a14748758bbf0cd600240d78db701120514040801502f201fc09c40098a3a002413492b91f463874629800b015a03b408284e708c205ec9158fc680c343ac0a1401d8036018400e8087028a0044031817504820592031d0eb0286021c0a28011073e052200ec2b30389006e875803304d22efc008866b250e043c0e2801d22ce024404382990362145c00d8fa31c3a018c04b887f0a4e06b40f98f630bae45fc2c48e190062028204bc10f003638740318fa30cd62efc134801d22ce190c1b085830a4e21fa031c2910711006e019866b177e09a400e8091010e145c0d8928722ce190c08781c50022) (ReplayFast.packedGroup 5 0x44312801d02920064058401d826e03ca00dc005038a00045128011010e4a1c012801d0036051409a882f0185006e04385d50c4a0004943923d00360eec0978199180e02ec6f640258e8600140e28011010e189486c801d8002289494380c9026a05140a1801b8d1a00142ee8523233a098484040158642035a007c0010046136431280410266137c0978ebb0ba200ca004c005000600045128068800f04bc011803c800b31ac000c01d002a00040a4800f004e010c411927f04fe22e4043826300122cac002801b0a2100160028145000e163c0a5818d01fe07444d2401b8b4e0d6a000c01d002a003c0138043003649fc0228001037207048e84001802a052400e8015001e010c0a1801b1d2600040ea8009001e1a3c00d8e93004e0d7c79785a700020094021927f008a049c4ca869f041a34a401983d3034e359c6728d6b1ad2358c25081e3026230c41d2838c804b003c0138043003649fc022868f1d26002407c8139028603941f180071be2169c1af8299132a08340e68d2904ca407c019401b801203e40078027008620e40c780450036050c0728be926922edc043921f05aa0b741af804c8037002400788390146063c07c8027008602840a181490312006c1fa8087243e107c39282df0e9620bc0a280b506be38ec049401b801e009c021818f00c9002600780430012009c1f18481003616b40b0804f209d006e00780270902010c0048379209e006c7cf8ed70a220d6493780dd01d2038200dc00f008600241bc904f024e0274043802709020f8c07c8005035e415c012861f0c32184c00d827b2206051428a87af0771009600780270086049c3478281035202f4240802500de060c06e811512c60e841a58361028a18cc007804320ae06bc043800500560d8c2eb8405029100ae00783d307b9009600780270086049c1408e43034202f43db83790012413c04e848101c20cbc07d802506c20d742f48e3b0e21009604380f9001e009c00280d1076e017c01781448037169c00d401d8566003a00ac89b001f00140128003001e0a6400a811b030a007400881cb01be1c5c3c387930d761c9c01683210062286c091802b0f1100c601883f71a5a1194041804a805b00143c387270e2e1e4c37d811b005a048c50d832300630424025402d9d4a00ae731843f00950076012801500060a2c0254015803a2fa400e800b002a009400782990006001400881cb0e2e1bec01580f11dd647c4129817d1a0a027c0b38bfb1f42169c039402b804a000c0078299002a00740e58005002204743c386bb14361af403b814c803b0094001800f002a00740e58299000a00ac016814b189e)) (q (ReplayFast.packedGroup 4 0x17a46cb831e800b17a42fc400388520c12000c0010052000451280050016001c00182e4800f0004512800b002600240028087038a050c2ea8001250e2cac00480070332004c00880870c4a3aea003c005002600440008a2509b2021c943808f0046001c00181c500162efc8e98389035e415c68d80ab2192008430786490f6e033c17c803312360944691858920a9001e04386250026004400281cb0012001c01985d10ed61d2c28b8001144a1364943800b02922cac00e8137001e424c02880150285001e0008009000a4a1c72d800680130004512800911f6005a004c001144a4a1c243840320063a5426c868d244a0d5400480fd020e44b41108b97096243741ef40138002004c512800500d1002600c80090002006c1f28142803700242688000803300240098087000a0004943801b028a0064024818b0b52030a00dc0010012031c10b88130fe6136c1a5801b0016395473d8d1b003e184430b861b071a30dc2c390fb1e2d007e0d78087042e00041f2801309b6001467f90bb20ce41643db871d06420f547a985cf023200cc5f887451d82007c0e6401b944a000200cc001144a04d2004c0050012071400880870c4a0004943801b036200640a080c91be618d4129878f01ce050a00cc009003606c401980870a2e00140e28001144a) (q (ReplayFast.packedGroup 3 0x2c1c48bbf000a18f48a88f0f02de0cda002c66b1e563ee4960910d00de21641034003800209a433580270016001432d865704fe483401d8483015a000c96087c500e2067457640038002001432d920d020609a4335827f0cae000c02c40058002002c00282b700210016000807d21d6000413482b704fe395c730823f004e002c5df866b001e2bb40ce8e6510fe001433083051c4619ec1f04005800209a472b8bbf056e09fc00580271cc2003c576819d10fe49a4004863d0caa001c08580048023411490680eb01d204b2007cdfb1e1e0452004c26904fe009c00583fe800f000432a85f90002195431e863f0ada) (ReplayFast.packedGroup 2 0x1056e000406c8001078e009c172800104d20adc13f8f0f00020adc0028003000e00346c7400780020adc0018007001a000415b80051885001e00082b7000a05440a98d88800b000415b80010006198c000826904fe483401d8003004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32507 : (runProg 6 (evenMask 217) (s32507,get4 s32507 0) p32507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h28 h31 h48 h63 h64 h76 h84 h90 h94 h95 h102 h104 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32507 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4450,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5424 u48 48),Z1054,Z1054⟩,⟨(R u121 Z2115 121),(R Z6783 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z4954,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5549,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2277 76),(R Z6941 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z586 76),(R Z5065 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1651,Z5678,Z1651,Z1651⟩,⟨Z2487,(R Z7449 u28 28),Z2487,Z2487⟩,Z3620⟩,⟨⟨(R u76 Z785 76),(R Z5188 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1825,(R Z5848 u48 48),Z1825,Z1825⟩,⟨Z2662,(R Z7741 u28 28),Z2662,Z2662⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4576,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1086,Z5449,Z1086,Z1086⟩,⟨Z2160,(R Z6808 u28 28),Z2160,Z2160⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z436,Z4981,Z436,Z436⟩,⟨(R u95 Z1386 95),Z5582,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2310,(R Z7027 u104 104),Z2310,Z2310⟩,Z3339⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5107 u84 84),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1712,Z5753,Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z7512 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u65 Z847 65),Z5231,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,Z6032,Z1848,Z1848⟩,⟨Z2694,(R Z7764 u28 28),Z2694,Z2694⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4666 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z5486,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z6840 u28 28),Z2207,Z2207⟩,(R u121 Z3048 121)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5012,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5617,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2347,(R Z7153 u104 104),Z2347,Z2347⟩,Z3501⟩,⟨⟨Z654,(R Z5130 u84 84),Z654,Z654⟩,⟨(R u102 Z1755 102),Z5775,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2585,(R Z7590 u28 28),Z2585,Z2585⟩,Z3757⟩,⟨⟨(R u90 Z910 90),Z5254,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 Z1898 102),Z6648,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R Z2741 u61 61),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4916 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5516,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2240,Z6867,Z2240,Z2240⟩,(R Z3120 u122 122)⟩,⟨⟨Z532,Z5034,Z532,Z532⟩,⟨(R u95 Z1590 95),Z5639,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u63 Z2413 63),(R Z7310 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3572⟩,⟨⟨(R Z699 u94 94),(R Z5160 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1799,Z5809,Z1799,Z1799⟩,⟨Z2637,(R Z7645 u28 28),Z2637,Z2637⟩,Z3825⟩,⟨⟨Z977,Z5287,Z977,Z977⟩,⟨(R (R u102 Z1975 102) u118 118),Z6741,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u120 Z2855 120),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4482,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z5433,Z1064,Z1064⟩,⟨(R u121 Z2123 121),(R Z6788 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),Z4964,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5559 u48 48),Z1341,Z1341⟩,⟨Z2282,Z6960,Z2282,Z2282⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z590 76),(R Z5088 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1666 1),Z5683,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u104 104),(R Z7469 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3641⟩,⟨⟨(R u76 Z796 76),Z5212,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1829,Z5956,Z1829,Z1829⟩,⟨Z2666,(R (R Z7749 u28 28) u104 104),Z2666,Z2666⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4600,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1100,(R Z5466 u48 48),Z1100,Z1100⟩,⟨Z2177,Z6814,Z2177,Z2177⟩,Z3018⟩,⟨⟨(R Z462 u12 12),Z4985,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5591 u48 48),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2321 u61 61),(R Z7090 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3420⟩,⟨⟨Z632,(R Z5113 u84 84),Z632,Z632⟩,⟨(R Z1734 u38 38),Z5757,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2550 121),(R Z7524 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3715⟩,⟨⟨(R u65 Z854 65),Z5238,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1858,Z6112,Z1858,Z1858⟩,⟨Z2700,(R Z7798 u104 104),Z2700,Z2700⟩,(R Z4096 u48 48)⟩⟩,⟨⟨⟨Z141,Z4702,Z141,Z141⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5492 u48 48),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2217,(R Z6844 u28 28),Z2217,Z2217⟩,(R Z3069 u127 127)⟩,⟨⟨(R u90 Z486 90),Z5017,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1498 u94 94),Z5621,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2367 62),(R Z7165 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3510⟩,⟨⟨Z667,(R Z5134 u84 84),Z667,Z667⟩,⟨Z1762,(R Z5789 u48 48),Z1762,Z1762⟩,⟨Z2602,(R Z7594 u28 28),Z2602,Z2602⟩,Z3778⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5271,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u102 Z1903 102),Z6718,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z2766 u118 118),Z4206⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4924,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5523,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2245,(R Z6875 u104 104),Z2245,Z2245⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u76 Z573 76),(R Z5040 u48 48),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u95 Z1603 95) u127 127),Z5648,(R (R u95 Z1603 95) u127 127),(R (R u95 Z1603 95) u127 127)⟩,⟨Z2434,(R Z7359 u28 28),Z2434,Z2434⟩,Z3579⟩,⟨⟨(R Z704 u94 94),(R Z5166 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1813,(R Z5819 u48 48),Z1813,Z1813⟩,⟨Z2643,(R Z7649 u28 28),Z2643,Z2643⟩,Z3837⟩,⟨⟨Z986,(R Z5293 u48 48),Z986,Z986⟩,⟨(R u71 Z2019 71),Z6749,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2877 u127 127),(R Z4394 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1073,Z5437,Z1073,Z1073⟩,⟨Z2131,Z6794,Z2131,Z2131⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),Z4970,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1372 95),Z5564,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u76 Z2286 76),Z6978,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z594 76),(R (R Z5095 u48 48) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1694 65),(R Z5689 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u104 104),Z7490,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3651⟩,⟨⟨(R Z808 u72 72),Z5220,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1834,Z5984,Z1834,Z1834⟩,⟨Z2674,(R (R Z7754 u28 28) u104 104),Z2674,Z2674⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4622 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5474 u48 48),Z1105,Z1105⟩,⟨(R Z2187 u122 122),(R Z6819 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u90 Z472 90),Z4992,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u76 Z1430 76),Z5596,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2332,Z7105,Z2332,Z2332⟩,Z3427⟩,⟨⟨Z644,(R Z5119 u84 84),Z644,Z644⟩,⟨(R u102 Z1743 102),Z5763,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2561,(R Z7557 u104 104),Z2561,Z2561⟩,Z3726⟩,⟨⟨Z868,Z5242,Z868,Z868⟩,⟨(R Z1866 u104 104),(R Z6312 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2709 120),(R Z7810 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5501,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2224,(R Z6858 u104 104),Z2224,Z2224⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5023,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u62 Z1515 62),Z5627,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2384 126),(R Z7217 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3519⟩,⟨⟨Z679,(R (R Z5150 u48 48) u84 84),Z679,Z679⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5796 u48 48),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7614,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3784⟩,⟨⟨(R Z964 u84 84),Z5277,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1914,Z6724,Z1914,Z1914⟩,(R u62 Z2777 62),Z4234⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4929,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5527,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6880,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u76 Z577 76),Z5049,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5666,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2449,Z7412,Z2449,Z2449⟩,Z3594⟩,⟨⟨(R u71 Z742 71),(R (R Z5172 u48 48) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨Z2647,(R Z7690 u28 28),Z2647,Z2647⟩,Z3859⟩,⟨⟨(R Z996 u28 28),Z5299,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2024 u104 104),(R Z6759 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u120 Z2922 120),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4554,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5445,Z1077,Z1077⟩,⟨Z2147,Z6802,Z2147,Z2147⟩,(R u121 Z2960 121)⟩,⟨⟨(R u65 Z427 65),Z4974,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1379 95),(R Z5570 u48 48),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2295,(R (R Z6996 u28 28) u104 104),Z2295,Z2295⟩,Z3325⟩,⟨⟨Z599,(R Z5100 u84 84),Z599,Z599⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z7499,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨(R u1 Z823 1),Z5227,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6008,Z1838,Z1838⟩,⟨Z2681,(R (R Z7760 u28 28) u104 104),Z2681,Z2681⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4650 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5481 u48 48),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2196,Z6832,Z2196,Z2196⟩,(R u57 Z3033 57)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4996,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u76 Z1439 76),Z5611,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,(R (R Z7132 u28 28) u104 104),Z2342,Z2342⟩,Z3452⟩,⟨⟨Z650,(R Z5123 u84 84),Z650,Z650⟩,⟨(R u102 Z1750 102),(R Z5769 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2576,Z7581,Z2576,Z2576⟩,Z3739⟩,⟨⟨(R u90 Z899 90),Z5249,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1870 u104 104),(R Z6516 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2723,Z7838,Z2723,Z2723⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4912 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u8 Z1199 8),Z5512,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2236,Z6863,Z2236,Z2236⟩,Z3107⟩,⟨⟨(R u76 Z523 76),(R Z5029 u48 48),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u95 Z1581 95),(R Z5633 u48 48),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7273 u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3528⟩,⟨⟨Z687,(R Z5155 u84 84),Z687,Z687⟩,⟨Z1793,Z5802,Z1793,Z1793⟩,⟨Z2623,Z7628,Z2623,Z2623⟩,Z3803⟩,⟨⟨Z971,Z5281,Z971,Z971⟩,⟨(R u102 Z1968 102),Z6735,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u63 Z2836 63),Z4334⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z4933,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u90 Z1316 90),Z5543,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2273,(R Z6907 u28 28),Z2273,Z2273⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z582 76),(R Z5060 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u95 Z1637 95),(R Z5673 u48 48),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2453 u127 127),(R Z7439 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3614⟩,⟨⟨(R u71 Z749 71),(R Z5178 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z5838 u48 48),Z1821,Z1821⟩,⟨Z2656,(R Z7696 u28 28),Z2656,Z2656⟩,Z3863⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5418,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u57 Z2091 57),(R Z6774 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4474,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1056,Z5425,Z1056,Z1056⟩,⟨(R u121 Z2117 121),Z6785,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z4958,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5552 u48 48),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u76 Z2278 76),Z6942,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z587 76),(R (R Z5066 u48 48) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1658 u94 94),(R Z5680 u48 48),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2490,(R Z7451 u28 28),Z2490,Z2490⟩,Z3632⟩,⟨⟨(R u76 Z790 76),Z5208,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1826,Z5855,Z1826,Z1826⟩,⟨Z2663,(R (R Z7743 u28 28) u104 104),Z2663,Z2663⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4590,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z5450,Z1088,Z1088⟩,⟨Z2161,Z6810,Z2161,Z2161⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z440,Z4982,Z440,Z440⟩,⟨Z1387,Z5588,Z1387,Z1387⟩,⟨(R Z2316 u61 61),Z7064,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3341⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5108 u48 48) u84 84),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1720,(R Z5754 u48 48),Z1720,Z1720⟩,⟨(R u121 Z2544 121),Z7515,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3710⟩,⟨⟨(R u65 Z849 65),Z5233,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1852,Z6040,Z1852,Z1852⟩,⟨Z2695,(R Z7766 u28 28),Z2695,Z2695⟩,Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4668 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5488 u48 48),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2208,(R Z6841 u28 28),Z2208,Z2208⟩,(R u121 Z3058 121)⟩,⟨⟨(R u90 Z483 90),Z5013,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u95 Z1484 95),(R Z5618 u48 48),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2348,Z7154,Z2348,Z2348⟩,Z3503⟩,⟨⟨Z656,(R (R Z5131 u48 48) u84 84),Z656,Z656⟩,⟨(R u102 Z1756 102),Z5777,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2586,(R Z7591 u28 28),Z2586,Z2586⟩,Z3763⟩,⟨⟨(R Z913 u84 84),Z5256,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1899 102),Z6692,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2743 u61 61),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4919 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z5517,Z1235,Z1235⟩,⟨Z2241,(R Z6869 u104 104),Z2241,Z2241⟩,(R Z3121 u122 122)⟩,⟨⟨Z535,(R Z5036 u48 48),Z535,Z535⟩,⟨(R u95 Z1591 95),Z5641,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),(R Z7322 u28 28),(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,Z3574⟩,⟨⟨(R Z701 u94 94),(R Z5161 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1803,Z5812,Z1803,Z1803⟩,⟨Z2638,(R Z7646 u28 28),Z2638,Z2638⟩,Z3830⟩,⟨⟨Z980,Z5288,Z980,Z980⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6743 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u120 Z2857 120),Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4484,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,Z5434,Z1067,Z1067⟩,⟨(R u121 Z2125 121),Z6791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u1 Z392 1),Z4966,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5560,Z1355,Z1355⟩,⟨(R u76 Z2283 76),(R Z6961 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z591 76),(R Z5090 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1672 1),Z5685,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2503,Z7470,Z2503,Z2503⟩,Z3642⟩,⟨⟨(R u76 Z797 76),Z5214,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1830,Z5960,Z1830,Z1830⟩,⟨Z2668,(R Z7750 u28 28),Z2668,Z2668⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z5467,Z1101,Z1101⟩,⟨Z2180,Z6816,Z2180,Z2180⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u76 Z467 76),Z4986,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 Z1424 90),Z5592,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2325,Z7096,Z2325,Z2325⟩,Z3422⟩,⟨⟨Z635,(R Z5115 u84 84),Z635,Z635⟩,⟨(R Z1738 u38 38),Z5759,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2551 121),(R Z7529 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3716⟩,⟨⟨(R u65 Z856 65),Z5239,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,Z6236,Z1859,Z1859⟩,⟨(R u120 Z2703 120),Z7799,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z4100⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4704,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,(R Z6845 u28 28),Z2220,Z2220⟩,Z3071⟩,⟨⟨Z493,Z5019,Z493,Z493⟩,⟨(R u62 Z1504 62),Z5623,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2377 126),Z7168,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3512⟩,⟨⟨Z675,(R Z5136 u84 84),Z675,Z675⟩,⟨Z1765,Z5790,Z1765,Z1765⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7595 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3780⟩,⟨⟨Z954,Z5272,Z954,Z954⟩,⟨(R u102 Z1905 102),Z6719,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2767 u118 118),Z4208⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4925,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5524,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2250,(R Z6876 u104 104),Z2250,Z2250⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u76 Z574 76),Z5042,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u95 Z1604 95) u127 127),Z5663,(R (R u95 Z1604 95) u127 127),(R (R u95 Z1604 95) u127 127)⟩,⟨Z2438,(R Z7360 u28 28),Z2438,Z2438⟩,Z3589⟩,⟨⟨(R u71 Z733 71),(R Z5167 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,(R Z5821 u48 48),Z1814,Z1814⟩,⟨Z2644,(R Z7650 u28 28),Z2644,Z2644⟩,Z3840⟩,⟨⟨Z989,(R Z5294 u48 48),Z989,Z989⟩,⟨(R u71 Z2021 71),Z6753,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 Z2909 120),(R Z4396 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1074,Z5438,Z1074,Z1074⟩,⟨Z2136,Z6795,Z2136,Z2136⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),Z4971,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1373 95),(R Z5566 u48 48),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u76 Z2287 76),Z6988,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3319⟩,⟨⟨(R u76 Z596 76),(R Z5096 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1695 65),(R Z5691 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z7491 u28 28),Z2507,Z2507⟩,Z3656⟩,⟨⟨Z811,Z5222,Z811,Z811⟩,⟨Z1835,Z5988,Z1835,Z1835⟩,⟨Z2675,(R Z7756 u28 28),Z2675,Z2675⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4624 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5475,Z1108,Z1108⟩,⟨(R Z2188 u122 122),Z6825,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z473,Z4993,Z473,Z473⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5608,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2334,(R Z7123 u104 104),Z2334,Z2334⟩,Z3430⟩,⟨⟨Z646,(R (R Z5120 u48 48) u84 84),Z646,Z646⟩,⟨(R u102 Z1744 102),Z5764,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2563,Z7566,Z2563,Z2563⟩,Z3729⟩,⟨⟨Z877,Z5243,Z877,Z877⟩,⟨(R Z1867 u104 104),(R Z6332 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2716 u84 84),(R Z7823 u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5504,Z1182,Z1182⟩,⟨Z2226,Z6859,Z2226,Z2226⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5024,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u62 Z1516 62),Z5628,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2386 126),(R Z7228 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩,⟨⟨Z680,(R Z5151 u84 84),Z680,Z680⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5797 u48 48),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2613,Z7616,Z2613,Z2613⟩,Z3786⟩,⟨⟨(R Z966 u84 84),(R Z5278 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z6726 u104 104),Z1923,Z1923⟩,(R u62 Z2781 62),Z4236⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z4930 u48 48),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u121 Z1277 121),Z5528,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,Z6883,Z2269,Z2269⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z578 76),Z5052,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5667,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2450 u127 127),(R Z7413 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3595⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5173 u48 48) u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1818,Z5828,Z1818,Z1818⟩,⟨Z2648,(R (R Z7692 u28 28) u104 104),Z2648,Z2648⟩,Z3860⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z2083,Z6760,Z2083,Z2083⟩,(R u120 (R (R Z2925 u104 104) u118 118) 120),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4562 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5446,Z1079,Z1079⟩,⟨Z2151,Z6804,Z2151,Z2151⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z428 65),Z4975,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5573,Z1381,Z1381⟩,⟨Z2297,(R Z6997 u28 28),Z2297,Z2297⟩,Z3327⟩,⟨⟨Z605,(R Z5102 u84 84),Z605,Z605⟩,⟨(R u65 Z1703 65),Z5698,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z7500,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨(R u65 Z840 65),(R Z5228 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1842,(R Z6012 u104 104),Z1842,Z1842⟩,⟨Z2682,(R (R Z7761 u28 28) u104 104),Z2682,Z2682⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4652 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5482,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2198,(R Z6834 u104 104),Z2198,Z2198⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z479 76),Z4997,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1447,Z5612,Z1447,Z1447⟩,⟨Z2344,(R Z7133 u28 28),Z2344,Z2344⟩,Z3456⟩,⟨⟨Z651,(R Z5125 u84 84),Z651,Z651⟩,⟨(R u102 Z1751 102),(R Z5770 u48 48),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2581,Z7584,Z2581,Z2581⟩,Z3741⟩,⟨⟨(R u90 Z907 90),(R Z5251 u48 48),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,(R Z6560 u28 28),Z1871,Z1871⟩,⟨Z2726,(R Z7843 u104 104),Z2726,Z2726⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4913 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u120 Z1212 120),Z5513,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2237,(R Z6864 u104 104),Z2237,Z2237⟩,Z3117⟩,⟨⟨(R u76 Z525 76),Z5030,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u95 Z1582 95),(R Z5634 u48 48),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u126 Z2393 126),(R Z7283 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩,⟨⟨Z689,(R Z5157 u84 84),Z689,Z689⟩,⟨Z1794,Z5803,Z1794,Z1794⟩,⟨Z2632,Z7632,Z2632,Z2632⟩,Z3805⟩,⟨⟨Z973,Z5283,Z973,Z973⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6737,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R (R (R Z2848 u23 23) u39 39) u56 56),(R Z4342 u48 48)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z4935,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u90 Z1322 90),(R Z5544 u48 48),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2274,(R Z6922 u28 28),Z2274,Z2274⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z583 76),(R Z5061 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u95 Z1638 95),Z5674,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2481,Z7442,Z2481,Z2481⟩,Z3615⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5179 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1822,(R Z5839 u48 48),Z1822,Z1822⟩,⟨Z2658,(R Z7713 u104 104),Z2658,Z2658⟩,Z3864⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5419,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u57 Z2093 57),Z6779,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u120 (R (R Z2930 u104 104) u118 118) 120),Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4478,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1058,Z5429,Z1058,Z1058⟩,⟨(R u121 Z2119 121),Z6786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z4959 u48 48),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5554,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2279,(R Z6949 u28 28),Z2279,Z2279⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨(R u76 Z588 76),(R Z5067 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1659,Z5681,Z1659,Z1659⟩,⟨Z2493,Z7461,Z2493,Z2493⟩,Z3635⟩,⟨⟨(R u76 Z791 76),Z5209,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1827,Z5858,Z1827,Z1827⟩,⟨Z2664,(R Z7744 u28 28),Z2664,Z2664⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4594 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1097,Z5452,Z1097,Z1097⟩,⟨Z2162,Z6811,Z2162,Z2162⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z447,Z4983,Z447,Z447⟩,⟨Z1391,Z5589,Z1391,Z1391⟩,⟨(R Z2318 u61 61),(R Z7077 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3412⟩,⟨⟨Z626,(R Z5109 u84 84),Z626,Z626⟩,⟨Z1726,Z5755,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z7518,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩,⟨⟨(R u65 Z851 65),Z5235,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,Z6044,Z1853,Z1853⟩,⟨(R u120 Z2697 120),(R Z7767 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4688,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5489 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z6842 u28 28),Z2210,Z2210⟩,(R u121 Z3059 121)⟩,⟨⟨Z484,(R Z5014 u48 48),Z484,Z484⟩,⟨(R u95 Z1487 95),Z5619,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 Z2354 62),(R Z7163 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3505⟩,⟨⟨Z657,(R Z5132 u84 84),Z657,Z657⟩,⟨(R u102 Z1757 102),Z5781,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2589,(R (R Z7592 u28 28) u104 104),Z2589,Z2589⟩,Z3775⟩,⟨⟨Z917,Z5269,Z917,Z917⟩,⟨(R u102 Z1900 102),Z6716,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2744 u61 61),(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4922,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z5519,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6870,Z2242,Z2242⟩,(R Z3123 u122 122)⟩,⟨⟨Z538,(R Z5037 u48 48),Z538,Z538⟩,⟨(R (R u95 Z1601 95) u127 127),Z5643,(R (R u95 Z1601 95) u127 127),(R (R u95 Z1601 95) u127 127)⟩,⟨Z2428,(R Z7333 u28 28),Z2428,Z2428⟩,Z3575⟩,⟨⟨(R Z702 u94 94),(R Z5163 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1805,(R Z5817 u48 48),Z1805,Z1805⟩,⟨Z2640,(R (R Z7647 u28 28) u104 104),Z2640,Z2640⟩,Z3833⟩,⟨⟨Z982,Z5290,Z982,Z982⟩,⟨(R u71 Z2016 71),Z6744,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 Z2858 120),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4486 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,Z5435,Z1070,Z1070⟩,⟨(R u121 Z2126 121),Z6792,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u1 Z398 1),Z4967,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5561,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u76 Z2284 76),Z6969,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u76 Z592 76),(R Z5092 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1689 65),(R Z5687 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u104 104),Z7472,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3644⟩,⟨⟨Z800,(R Z5215 u48 48),Z800,Z800⟩,⟨Z1831,Z5968,Z1831,Z1831⟩,⟨Z2669,(R Z7751 u28 28),Z2669,Z2669⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4608,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z5471,Z1102,Z1102⟩,⟨(R Z2183 u122 122),Z6817,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4987,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1426 76),Z5593,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2326,(R Z7097 u28 28),Z2326,Z2326⟩,Z3424⟩,⟨⟨Z637,(R Z5117 u84 84),Z637,Z637⟩,⟨(R u102 Z1739 102),(R Z5761 u48 48),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2556,(R Z7547 u104 104),Z2556,Z2556⟩,Z3719⟩,⟨⟨Z859,(R Z5240 u48 48),Z859,Z859⟩,⟨Z1860,(R Z6256 u28 28),Z1860,Z1860⟩,⟨(R u120 Z2704 120),Z7801,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z4104⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4904 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5495,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2222,(R Z6846 u28 28),Z2222,Z2222⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5021,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u62 Z1509 62),(R Z5625 u48 48),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2380 126),(R Z7197 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3515⟩,⟨⟨Z677,(R Z5148 u84 84),Z677,Z677⟩,⟨Z1768,Z5791,Z1768,Z1768⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7596 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3782⟩,⟨⟨Z958,Z5273,Z958,Z958⟩,⟨Z1909,Z6720,Z1909,Z1909⟩,(R Z2769 u118 118),(R Z4226 u48 48)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4927,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5525 u48 48),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2256,(R Z6877 u104 104),Z2256,Z2256⟩,(R u62 Z3188 62)⟩,⟨⟨(R u76 Z575 76),Z5043,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R u95 Z1605 95) u127 127),Z5664,(R (R u95 Z1605 95) u127 127),(R (R u95 Z1605 95) u127 127)⟩,⟨Z2440,Z7393,Z2440,Z2440⟩,Z3591⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5168 u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1815,Z5823,Z1815,Z1815⟩,⟨Z2645,(R Z7651 u28 28),Z2645,Z2645⟩,Z3854⟩,⟨⟨(R Z992 u28 28),(R Z5296 u48 48),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2022 71),(R Z6754 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 Z2911 120),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z5441,Z1075,Z1075⟩,⟨Z2138,(R Z6796 u28 28),Z2138,Z2138⟩,(R u121 Z2958 121)⟩,⟨⟨(R u65 Z422 65),(R Z4972 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1374 95),(R Z5567 u48 48),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u76 Z2288 76),Z6990,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3321⟩,⟨⟨(R u76 Z597 76),(R Z5097 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1698 65),Z5693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z7494,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨(R u1 Z814 1),Z5223,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z5992 u28 28),Z1836,Z1836⟩,⟨Z2676,(R Z7757 u28 28),Z2676,Z2676⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4628,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5476,Z1114,Z1114⟩,⟨Z2189,(R Z6829 u28 28),Z2189,Z2189⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u90 Z476 90),Z4994,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1433 90),Z5609,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2336,Z7126,Z2336,Z2336⟩,Z3443⟩,⟨⟨Z647,(R Z5121 u84 84),Z647,Z647⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨Z2566,(R Z7568 u28 28),Z2566,Z2566⟩,Z3733⟩,⟨⟨(R u90 Z895 90),Z5245,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1868,Z6441,Z1868,Z1868⟩,⟨Z2719,(R Z7825 u104 104),Z2719,Z2719⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4909 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z5509,Z1193,Z1193⟩,⟨Z2230,Z6861,Z2230,Z2230⟩,Z3102⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5025,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u62 Z1520 62),Z5630,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7254 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3525⟩,⟨⟨Z683,(R Z5152 u84 84),Z683,Z683⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5798 u48 48),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2619,(R Z7623 u104 104),Z2619,Z2619⟩,Z3789⟩,⟨⟨(R Z967 u84 84),Z5279,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1957 102),Z6729,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u62 Z2790 62),Z4248⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z4931,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u121 Z1279 121),Z5530,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2270,(R Z6896 u104 104),Z2270,Z2270⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z579 76),(R Z5058 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5668,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2451 u127 127),Z7421,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3596⟩,⟨⟨(R u71 Z746 71),(R (R Z5174 u48 48) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨Z2649,(R Z7693 u28 28),Z2649,Z2649⟩,Z3861⟩,⟨⟨Z1032,Z5305,Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R Z6769 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u120 (R Z2926 u118 118) 120),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4564 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5447 u48 48),Z1082,Z1082⟩,⟨Z2157,Z6805,Z2157,Z2157⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z430 65),Z4977,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1384 95),Z5575,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2299,(R Z6999 u28 28),Z2299,Z2299⟩,Z3333⟩,⟨⟨Z609,(R Z5103 u84 84),Z609,Z609⟩,⟨(R u65 Z1704 65),Z5700,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),(R Z7502 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩,⟨⟨(R u65 Z843 65),Z5229,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1843,Z6016,Z1843,Z1843⟩,⟨Z2686,(R (R Z7762 u28 28) u104 104),Z2686,Z2686⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4654 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5483,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2200,Z6835,Z2200,Z2200⟩,(R u121 Z3046 121)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4998,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5613,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2345,Z7145,Z2345,Z2345⟩,Z3458⟩,⟨⟨Z652,(R Z5128 u84 84),Z652,Z652⟩,⟨Z1752,(R Z5772 u48 48),Z1752,Z1752⟩,⟨Z2582,Z7586,Z2582,Z2582⟩,Z3753⟩,⟨⟨(R u90 Z908 90),Z5252,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),(R Z6564 u28 28),(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨Z2735,(R Z7844 u104 104),Z2735,Z2735⟩,(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4914 u48 48) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u120 Z1217 120),(R Z5514 u48 48),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2238,Z6865,Z2238,Z2238⟩,(R Z3118 u122 122)⟩,⟨⟨(R u76 Z526 76),Z5031,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u95 Z1584 95),(R Z5636 u48 48),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7288,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3531⟩,⟨⟨Z693,(R (R Z5158 u48 48) u84 84),Z693,Z693⟩,⟨Z1796,Z5805,Z1796,Z1796⟩,⟨Z2634,(R Z7633 u28 28),Z2634,Z2634⟩,Z3806⟩,⟨⟨Z974,(R Z5285 u48 48),Z974,Z974⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6738 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u120 Z2852 120),(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z4952,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u90 Z1328 90),Z5545,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2275 76),Z6928,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩,⟨⟨(R u76 Z584 76),(R Z5063 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u95 Z1640 95),Z5675,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2484,(R Z7446 u28 28),Z2484,Z2484⟩,Z3616⟩,⟨⟨Z758,(R Z5181 u84 84),Z758,Z758⟩,⟨Z1823,(R Z5841 u48 48),Z1823,Z1823⟩,⟨Z2660,Z7714,Z2660,Z2660⟩,Z3866⟩,⟨⟨Z1051,Z5421,Z1051,Z1051⟩,⟨(R u57 Z2095 57),Z6780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2937 57),(R Z4442 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4480,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1060,Z5431,Z1060,Z1060⟩,⟨(R u121 Z2121 121),Z6787,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z4960,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5557,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u76 Z2281 76),Z6955,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u76 Z589 76),(R Z5071 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1663 1),Z5682,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u104 104),(R Z7463 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3637⟩,⟨⟨Z794,Z5210,Z794,Z794⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨Z2665,(R Z7746 u28 28),Z2665,Z2665⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4596 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,Z5465,Z1098,Z1098⟩,⟨Z2164,(R Z6813 u104 104),Z2164,Z2164⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z458,(R Z4984 u48 48),Z458,Z458⟩,⟨(R u90 Z1421 90),Z5590,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2320 u61 61),Z7078,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3413⟩,⟨⟨Z631,(R Z5111 u84 84),Z631,Z631⟩,⟨Z1732,Z5756,Z1732,Z1732⟩,⟨(R u121 Z2548 121),Z7520,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨(R u65 Z853 65),Z5237,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨(R u120 Z2698 120),(R Z7768 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,(R Z4094 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4694,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5490 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R (R Z6843 u28 28) u104 104),Z2213,Z2213⟩,(R u121 Z3060 121)⟩,⟨⟨(R u90 Z485 90),Z5015,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1490,Z5620,Z1490,Z1490⟩,⟨(R u62 Z2358 62),(R Z7164 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3509⟩,⟨⟨Z663,(R Z5133 u84 84),Z663,Z663⟩,⟨Z1758,Z5784,Z1758,Z1758⟩,⟨Z2590,(R Z7593 u28 28),Z2590,Z2590⟩,Z3776⟩,⟨⟨Z926,(R Z5270 u48 48),Z926,Z926⟩,⟨(R u102 Z1902 102),Z6717,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z2745 u61 61),Z4204⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4923,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5522,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2244,(R Z6874 u104 104),Z2244,Z2244⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z545,(R Z5038 u48 48),Z545,Z545⟩,⟨(R (R u95 Z1602 95) u127 127),Z5645,(R (R u95 Z1602 95) u127 127),(R (R u95 Z1602 95) u127 127)⟩,⟨Z2432,(R Z7358 u28 28),Z2432,Z2432⟩,Z3577⟩,⟨⟨(R Z703 u94 94),(R (R Z5165 u48 48) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1808,(R Z5818 u48 48),Z1808,Z1808⟩,⟨Z2642,(R Z7648 u28 28),Z2642,Z2642⟩,Z3835⟩,⟨⟨Z983,(R Z5292 u48 48),Z983,Z983⟩,⟨(R u71 Z2018 71),Z6746,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2863,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4488 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R Z5436 u48 48),Z1072,Z1072⟩,⟨(R u121 Z2128 121),Z6793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z415 65),Z4969,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5562,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2285,(R Z6972 u28 28),Z2285,Z2285⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u76 Z593 76),(R Z5094 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1692 65),(R Z5688 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u104 104),(R Z7481 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3647⟩,⟨⟨(R u76 Z803 76),Z5216,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1833,Z5972,Z1833,Z1833⟩,⟨Z2670,(R Z7752 u28 28),Z2670,Z2670⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,Z5473,Z1103,Z1103⟩,⟨(R Z2185 u122 122),Z6818,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z470 76),Z4989,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1427,Z5594,Z1427,Z1427⟩,⟨Z2328,(R Z7102 u104 104),Z2328,Z2328⟩,Z3425⟩,⟨⟨Z641,(R Z5118 u84 84),Z641,Z641⟩,⟨Z1741,Z5762,Z1741,Z1741⟩,⟨Z2560,Z7548,Z2560,Z2560⟩,Z3725⟩,⟨⟨Z864,Z5241,Z864,Z864⟩,⟨(R Z1865 u104 104),Z6308,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2706,(R Z7808 u104 104),Z2706,Z2706⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5497,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,Z6856,Z2223,Z2223⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5022 u48 48),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u62 Z1510 62),Z5626,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7205 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3517⟩,⟨⟨Z678,(R Z5149 u84 84),Z678,Z678⟩,⟨Z1773,Z5792,Z1773,Z1773⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7613 u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3783⟩,⟨⟨Z961,Z5275,Z961,Z961⟩,⟨Z1911,(R Z6721 u28 28),Z1911,Z1911⟩,(R Z2770 u118 118),Z4232⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4928,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),Z5526,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6879,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z576 76),Z5045,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,(R Z5665 u48 48),Z1606,Z1606⟩,⟨(R Z2448 u127 127),(R Z7401 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3593⟩,⟨⟨(R u71 Z740 71),(R Z5170 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1816,Z5824,Z1816,Z1816⟩,⟨Z2646,(R Z7689 u28 28),Z2646,Z2646⟩,Z3858⟩,⟨⟨(R Z994 u28 28),Z5298,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2023 71),Z6757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 Z2913 120),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5444,Z1076,Z1076⟩,⟨Z2141,Z6799,Z2141,Z2141⟩,(R u121 Z2959 121)⟩,⟨⟨(R u65 Z424 65),Z4973,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1378 95),(R Z5568 u48 48),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2289,(R Z6994 u28 28),Z2289,Z2289⟩,Z3323⟩,⟨⟨(R u76 Z598 76),(R Z5098 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1700 65),Z5694,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z7497,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),Z5225,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z6004,Z1837,Z1837⟩,⟨Z2680,(R (R Z7759 u28 28) u104 104),Z2680,Z2680⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5479,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2194,Z6831,Z2194,Z2194⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u76 Z477 76),(R Z4995 u48 48),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5610 u48 48),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2339,(R Z7130 u28 28),Z2339,Z2339⟩,Z3445⟩,⟨⟨Z649,(R Z5122 u84 84),Z649,Z649⟩,⟨(R u102 Z1749 102),(R Z5768 u48 48),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2572,(R Z7578 u28 28),Z2572,Z2572⟩,Z3735⟩,⟨⟨Z897,Z5248,Z897,Z897⟩,⟨(R Z1869 u104 104),(R Z6456 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2722,Z7828,Z2722,Z2722⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4911 u84 84),Z247,Z247⟩,⟨(R u8 Z1196 8),Z5511,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2232,Z6862,Z2232,Z2232⟩,Z3105⟩,⟨⟨(R u76 Z522 76),Z5027,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u95 Z1580 95),(R Z5632 u48 48),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u126 Z2390 126),(R Z7255 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3527⟩,⟨⟨Z685,(R Z5153 u84 84),Z685,Z685⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5800 u48 48),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2620,(R Z7625 u104 104),Z2620,Z2620⟩,Z3801⟩,⟨⟨(R Z968 u84 84),Z5280,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1959 102),Z6733,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2825,Z4322⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z4932,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u121 Z1280 121),Z5542,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2272 76),Z6897,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z580 76),(R Z5059 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5670,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2452 u127 127),Z7437,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3613⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5176 u48 48) u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1820,Z5833,Z1820,Z1820⟩,⟨Z2655,(R Z7695 u28 28),Z2655,Z2655⟩,Z3862⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5308,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u57 Z2089 57),Z6772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u120 (R (R Z2927 u104 104) u118 118) 120),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,Z5448,Z1083,Z1083⟩,⟨Z2159,Z6807,Z2159,Z2159⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z431 65),Z4979,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1385 95),Z5579,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2308,(R Z7000 u28 28),Z2308,Z2308⟩,Z3337⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5105 u84 84),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1706,Z5703,Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z7508,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩,⟨⟨(R u65 Z845 65),Z5230,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1847,Z6020,Z1847,Z1847⟩,⟨(R u120 Z2693 120),(R Z7763 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4658 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),Z5484,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2202,Z6837,Z2202,Z2202⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z481 76),Z5000,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5615,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2346,(R Z7147 u104 104),Z2346,Z2346⟩,Z3500⟩,⟨⟨Z653,(R Z5129 u84 84),Z653,Z653⟩,⟨Z1754,Z5774,Z1754,Z1754⟩,⟨Z2584,(R Z7589 u28 28),Z2584,Z2584⟩,Z3756⟩,⟨⟨Z909,Z5253,Z909,Z909⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),(R Z6568 u28 28),(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,(R Z2740 u61 61),(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4915 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 Z1223 120),Z5515,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2239,Z6866,Z2239,Z2239⟩,(R Z3119 u122 122)⟩,⟨⟨(R u76 Z529 76),Z5032,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u95 Z1585 95),Z5638,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2401,Z7303,Z2401,Z2401⟩,Z3534⟩,⟨⟨Z696,(R Z5159 u84 84),Z696,Z696⟩,⟨Z1797,Z5807,Z1797,Z1797⟩,⟨Z2635,Z7639,Z2635,Z2635⟩,Z3823⟩,⟨⟨Z976,Z5286,Z976,Z976⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6740,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u120 Z2854 120),Z4348⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z4953,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5546,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2276,Z6939,Z2276,Z2276⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z585 76),(R Z5064 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1649,Z5676,Z1649,Z1649⟩,⟨Z2486,(R (R Z7448 u28 28) u104 104),Z2486,Z2486⟩,Z3619⟩,⟨⟨(R u8 Z772 8),(R Z5185 u84 84),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1824,(R Z5845 u48 48),Z1824,Z1824⟩,⟨Z2661,(R Z7723 u104 104),Z2661,Z2661⟩,Z3868⟩,⟨⟨Z1053,Z5423,Z1053,Z1053⟩,⟨(R u121 Z2112 121),Z6782,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2939 57),Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32507 ok32507)
