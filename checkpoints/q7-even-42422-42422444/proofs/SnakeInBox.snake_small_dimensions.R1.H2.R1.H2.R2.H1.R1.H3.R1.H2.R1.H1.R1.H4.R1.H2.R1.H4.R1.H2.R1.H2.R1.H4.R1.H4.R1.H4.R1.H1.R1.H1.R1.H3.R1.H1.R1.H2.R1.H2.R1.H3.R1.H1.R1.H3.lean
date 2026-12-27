import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32379 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 1144034160575987784) (lf 12953526433) (lf 12953526433)) (node (lf 2040037) (lf 6493929535256949604372) (lf 2040037) (lf 2040037))) (node (node (lf 9731907717) (lf 123154362794008) (lf 9731907717) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 136355146301546) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 40136939708425) (lf 1144042956669141078) (lf 40136939708425) (lf 40136939708425)) (node (lf 811059) (lf 7231844335302459260950) (lf 811059) (lf 811059))) (node (node (lf 1450129) (lf 704536) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 1144013269855027252) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 5534653800828964536328) (lf 5704933395) (lf 5704933395)) (node (lf 3449251) (lf 828753601639006240) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426501148682) (lf 1117004865827602456) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479630) (lf 8191210127429340741640) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473717) (lf 855785095679164458) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 1144042956669141064) (lf 13624729795) (lf 13624729795)) (node (lf 1071985919098699946) (lf 7231844334202947633172) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552868493) (lf 1138760) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686285) (lf 954857684640268332) (lf 11879686285) (lf 11879686285)) (node (lf 129207314800843) (lf 8634112177562782056544) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147495) (lf 6494019608349008805910) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 1116987273641295896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 8043618185729653817398) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 117112149942421) (lf 7231790284410349322248) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 999900283084193824) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1080983764853276696) (lf 6375596059) (lf 6375596059)) (node (lf 1532077) (lf 9371981919621785370682) (lf 1532077) (lf 1532077)) (node (lf 7181475939) (lf 7231790286609372577804) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 909828291610361904) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 12416589991) (lf 123159530176596) (lf 12416589991) (lf 12416589991)) (node (lf 97926090784102505085681668) (lf 1026937269984608340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507192090855) (lf 8781397857995132813332) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81605370723245044590002182) (lf 1053936879865249836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 9371927868729675431980) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 9150666050922397696102) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161204) (lf 7305766419586253045782) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 116560313360530) (lf 1008906378532012056) (lf 116560313360530) (lf 116560313360530)) (node (lf 65425170161703) (lf 1144014369366540342) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 8781325793804024987656) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 7305703376888051138596) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293663) (lf 1144050653250650136) (lf 53330676293663) (lf 53330676293663)) (node (lf 96114251527134608588390430) (lf 8486511185782886891584) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603345245797105700) (lf 828747003226963980) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3408201) (lf 999906881764573252) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 128657491050586) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56629748359235) (lf 9372026969911710318676) (lf 56629748359235) (lf 56629748359235)) (node (lf 9372026984762365821102) (lf 7453367392674450538516) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 9150449850652492824628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101190349) (lf 792721503199559712) (lf 15101190349) (lf 15101190349)) (node (lf 140204243271902) (lf 828753601236353050) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 100615985488019) (lf 954868679756480536) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 8412724203990356328502) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 7453223270889304653832) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7305703377987562766374) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (node (lf 9371810785588751548590) (lf 1008922871206674504) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16577847527) (lf 7453277316283856453644) (lf 16577847527) (lf 16577847527)) (node (lf 3539285) (lf 8191246189211708604484) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 123157785346106) (lf 55528894275589) (lf 55528894275589)) (node (lf 1597507) (lf 1144037459110920264) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 7453160227091591118868) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 131950455947288) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 810742495758942252) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 6125057705276382412822) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 15435874328) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 8486511179185817124916) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 6272523563778688778248) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 8191102054232423186464) (lf 3178761) (lf 3178761))) (node (node (lf 837756402512576650) (lf 1080980466318344216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414164371814629402) (lf 1116994970222919738) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621381278) (lf 8191246156226359771144) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424567) (lf 999900283755282474) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 14630469704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 954875276960628812) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574823) (lf 8781370836397368541204) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046280383705464964) (lf 15033524320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1116987273641525292) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 9372026976508780085344) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523800663) (lf 828759098526138390) (lf 8523800663) (lf 8523800663))) (node (node (lf 29138736029701) (lf 98961818288152) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170917) (lf 864791188845625398) (lf 12148170917) (lf 12148170917)) (node (lf 47834326425623) (lf 8781316786604770230280) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 8191237162221244547104) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 1035953265466703896) (lf 10805829787) (lf 10805829787)) (node (lf 105565599989932) (lf 1026926274868215872) (lf 105565599989932) (lf 105565599989932)) (node (lf 6913024067) (lf 8781316788803793485836) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 136353669906516) (lf 1515687) (lf 1515687)) (node (lf 125908377182403) (lf 9371954912317672259668) (lf 125908377182403) (lf 125908377182403)) (node (lf 140203907735783) (lf 7453250299084138692628) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433745) (lf 1116991672963498036) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 9371972904725949218860) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 9372063014101892137072) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 8191237156723686408214) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 1080963973643681816) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 8855392018564662329398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 6051252706886319079432) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 891813892295540772) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884619280) (lf 116559775957036) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691372719) (lf 8855464081656258527296) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369543845) (lf 7305631306099873546252) (lf 15369543845) (lf 15369543845)) (node (lf 3195211) (lf 1071965575314260038) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 47834057990211) (lf 1080983764853276758) (lf 47834057990211) (lf 47834057990211)) (node (lf 24696987758) (lf 8781559987581718446100) (lf 24696987758) (lf 24696987758))) (node (node (lf 2214731785) (lf 1117019160754192486) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 98961818452020) (lf 12953460911) (lf 12953460911)) (node (lf 16174915729) (lf 101166210785318) (lf 16174915729) (lf 16174915729)) (node (lf 1148553160883421374) (lf 8781442897289941483546) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 100066162565254) (lf 1035933474257109016) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 8634103147273783115830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 828755799051681800) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 126455917625396) (lf 6644097059) (lf 6644097059)) (node (lf 9371806279240076607646) (lf 1117009263874179144) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16577781927) (lf 909828289194442764) (lf 16577781927) (lf 16577781927)) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 116561118134336) (lf 12148056227) (lf 12148056227)) (node (lf 5033746499) (lf 1117018059967332424) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962059) (lf 6493947549655459119124) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 11543863340) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 7084369473998944649260) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291233317385855918090) (lf 9150612001129799385178) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1728691) (lf 7305649325995941199894) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 17046683672) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 9371981916323250487348) (lf 12148170899) (lf 12148170899)) (node (lf 981901281160872082) (lf 7453115184498247565320) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293449) (lf 7231916398394055458848) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 125351037157400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325083) (lf 8855392020763685584954) (lf 12819325083) (lf 12819325083)) (node (lf 193520556818464) (lf 5682263784414951669772) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473723) (lf 8781505956480817807402) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 15704342600) (lf 12282290339) (lf 12282290339)) (node (lf 46734143692867) (lf 1117004865827684428) (lf 46734143692867) (lf 46734143692867)) (node (lf 69826572574767) (lf 828752501322055700) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 253969) (lf 15704612970) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 8412670155297269645356) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 8855491123045232099428) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 8781442895090918227990) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 1035926877187244056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973625493) (lf 8265006136212335362102) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 6124994647185017716744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162391) (lf 8191264183819008819232) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 1144039658134208536) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956091) (lf 8634031095177303195712) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 6272568601973985820684) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 8781560002974881234992) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 1450149) (lf 15301640278) (lf 1450149) (lf 1450149)) (node (lf 1026937276964839618) (lf 9150611997831264501844) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407411994799) (lf 8781442893991406600212) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695883) (lf 1026937272601968724) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 819754093060210740) (lf 1450033) (lf 1450033)) (node (lf 1827023) (lf 792710508083281932) (lf 1827023) (lf 1827023)) (node (lf 69826438225983) (lf 8781541974282720559126) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47830836387863) (lf 102259413696536) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 1026920777310191670) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 7010483398720960593928) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 7231979450987862016036) (lf 3227941) (lf 3227941))) (node (node (lf 105563922088080) (lf 125355869110316) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200686117023) (lf 9371981922920320254016) (lf 140200686117023) (lf 140200686117023)) (node (lf 65428391780423) (lf 7453223273088327909388) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342667) (lf 8191237178713918963774) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 112159246352395) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 136354475212896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98530627489893313900199942) (lf 1080987063388209238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194289) (lf 7453178242589612261398) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805715085) (lf 11543085080) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 7822338320538517733428) (lf 11879686289) (lf 11879686289)) (node (lf 131955221430416) (lf 855780694075883568) (lf 131955221430416) (lf 131955221430416)) (node (lf 3219847) (lf 7453340374375221149722) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768329) (lf 119852807815192) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 9371981917422762115126) (lf 12416639157) (lf 12416639157)) (node (lf 105785658228184424395685918) (lf 7453277314084833198088) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178801) (lf 1071957877524906022) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 139650057355316) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028256) (lf 125351037157448) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175128805) (lf 7305766414088694906892) (lf 16175128805) (lf 16175128805)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 126456722931776) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 1117019159478976584) (lf 13356277955) (lf 13356277955)) (node (lf 130857656139978) (lf 6125039689778361270292) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9887797105876965343236) (lf 12482723851) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 7822257251347178405932) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 8486529217773582450784) (lf 129206375243971) (lf 129206375243971)) (node (lf 958549) (lf 7231871356900223533078) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 94563771711512) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 7084387493895012302902) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308434414017740820) (lf 6051198663690790535176) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244301) (lf 855785095008075808) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 139646433148952) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 8634085135074296856634) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 6272559594774731063308) (lf 15101321377) (lf 15101321377)) (node (lf 3244351) (lf 8781559999676346351658) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3473779) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 125358016593996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9150621000632472748108) (lf 46734412161093) (lf 46734412161093)) (node (lf 110620845065368920025317422) (lf 6494001592850987663380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385031) (lf 16643981323) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 9371900847131911159852) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 9372026978707803340900) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783927) (lf 909828289865531414) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283283) (lf 837769590141796376) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 9371810780636921724982) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644833492) (lf 7010438362724686807048) (lf 16644833492) (lf 16644833492)) (node (lf 3293463) (lf 7453232293481722200100) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 1144040757645852696) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956079) (lf 1116998268757917760) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772442787) (lf 7305586270103599759372) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 999903583229689918) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 17046683734) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 9371981933915436531796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773452463) (lf 909828289731313684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433759) (lf 136348502523990) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 837768491569725492) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 792716005641420822) (lf 16040714443) (lf 16040714443)) (node (lf 140204310388959) (lf 828750302701420570) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84023517438318590189256710) (lf 1035930175722176536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 8412697182392592056374) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 6272631650169745866760) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 8191264186018032074788) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453079184) (lf 100067638165556) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551866527) (lf 1035940071326974024) (lf 140200551866527) (lf 140200551866527)) (node (lf 13208400242012121219110) (lf 828755799320117260) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391829) (lf 8781541996272953114686) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760533807327459983364) (lf 98965106622488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361715875) (lf 136354743648356) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035941177349128326) (lf 1144039658134208598) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958563) (lf 6272613643467817746454) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 12885426200) (lf 11879456905) (lf 11879456905)) (node (lf 16174817457) (lf 8855392017465150701620) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 909831586185822270) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 8781559990880253329434) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 131948912115736) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 7822284280641524072506) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 909828288926007304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309873) (lf 8781541983078813581350) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 119858981978166) (lf 15235080355) (lf 15235080355)) (node (lf 12953575585) (lf 139646433149000) (lf 12953575585) (lf 12953575585)) (node (lf 1974503) (lf 5903633724897170210836) (lf 1974503) (lf 1974503)) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 12482838586) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953460897) (lf 1026943867054456904) (lf 12953460897) (lf 12953460897)) (node (lf 2040049) (lf 828744804740546580) (lf 2040049) (lf 2040049))) (node (node (lf 79174032212100) (lf 125353386082328) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 139653681234026) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 180324806475844) (lf 1117024657037197398) (lf 180324806475844) (lf 180324806475844)) (node (lf 679987) (lf 7305631311597431685142) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 14630469656) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 8265123228703135580212) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 7231871362397781671968) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 954865381221662778) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 8781505937789120135176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 882806693443436586) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3260783) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 13690830920) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161600707) (lf 1117024657037197384) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 14228217940) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185293) (lf 94563771940908) (lf 11611185293) (lf 11611185293)) (node (lf 129207314768067) (lf 8855473106447699329120) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147479) (lf 828755799991205910) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 98960878764056) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 8412553067204515938358) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14295802005) (lf 7305577260705321746440) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 1071957877122252832) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1144034160575987736) (lf 4228112407) (lf 4228112407)) (node (lf 1581237) (lf 9372062984415078187066) (lf 1581237) (lf 1581237)) (node (lf 6778806339) (lf 7305577262904345001996) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 999900284157935664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 11879637129) (lf 125358553464916) (lf 11879637129) (lf 11879637129)) (node (lf 97926681079912863791333380) (lf 1080980466318360660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203907735787) (lf 6494019607249497178132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 9371954890327439704108) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 9372063008604333998182) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161204) (lf 7453340372176197894166) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954862087049461892) (lf 1026920777309929496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65425170161687) (lf 954863182332723254) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909905947) (lf 5903651732698609958920) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 7453277329477995986980) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 98967589650476) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251522628260181950494) (lf 9371954901322555981888) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134604253569890156580) (lf 7305604284502109274124) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457353) (lf 1071964475802632260) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 1008926169741606998) (lf 47834058006599) (lf 47834058006599)) (node (lf 9372026984762097385646) (lf 8191237155624174780436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1140957193) (lf 1117015861950873696) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 9371810779537410097204) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16175079631) (lf 855771897982861344) (lf 16175079631) (lf 16175079631)) (node (lf 140204243271870) (lf 7453232287984164061210) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 819742003734659206) (lf 105558888153112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 8486511180285328752694) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690001999) (lf 828753600028393480) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195179) (lf 7453277330577507614758) (lf 3195179) (lf 3195179))) (node (node (lf 3422855203) (lf 12080300084) (lf 3422855203) (lf 3422855203)) (node (lf 9371810785588751548574) (lf 1026937269984591944) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16040911047) (lf 855785093665898508) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 8781650087062056714310) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 136351925076026) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 1035953265466703944) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 8191029990041315360788) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 614411) (lf 136348502523928) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 7822230229749414133804) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 8486511200076538052698) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 6272631657866327261206) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 15704342552) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8855446060660679245876) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 828755800662294560) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 1144030862041055256) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814563866) (lf 1144016568389795898) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144036915530023070) (lf 8191264170624869285896) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522871) (lf 1071957877793341482) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 15033172040) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8338874188302428700867) (lf 8486457149184428113996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856897103) (lf 6125057704176870785044) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 918828891648401546) (lf 15301640203) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719399) (lf 7822338316140471222316) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 8634112179761805312100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523800631) (lf 7231916392896497319958) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 981883680853491736) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170901) (lf 7822284278442500816950) (lf 12148170901) (lf 12148170901)) (node (lf 65427317907527) (lf 5682272789415183171592) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326223) (lf 8781532972581023940640) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1053967664244621336) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 1116998268757803072) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 5903633720499123699724) (lf 6913024035) (lf 6913024035)) (node (lf 3457347) (lf 7453367408067613327408) (lf 3457347) (lf 3457347)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 1368201) (lf 139652204838996) (lf 1368201) (lf 1368201)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203907735759) (lf 828759098391920660) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695889) (lf 100064886964278) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 9371981911925203976236) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 792708309060026376) (lf 7449862223) (lf 7449862223)) (node (lf 2039993) (lf 8781532967083465801750) (lf 2039993) (lf 2039993))) (node (node (lf 30238247673875) (lf 1116992771199516696) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512780695877238806) (lf 9371900852629469298742) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 6125039683181291503624) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 909828290805055524) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 11543429164) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691372703) (lf 9150611986836148224064) (lf 106115691372703) (lf 106115691372703)) (node (lf 125909249589412) (lf 7453205258689818394636) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244363) (lf 999910180299456586) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 126458870415456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630151012419) (lf 1117012562409111638) (lf 56630151012419) (lf 56630151012419)) (node (lf 202317723713584) (lf 5903651740395191353366) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288473609) (lf 1117021359777448042) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 981883680853655604) (lf 16174686383) (lf 16174686383)) (node (lf 16175079569) (lf 909818392046288934) (lf 16175079569) (lf 16175079569)) (node (lf 3162371) (lf 855785094605422618) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 1080969471201902616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 8855464076158700388406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 7231889363602151653384) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440941) (lf 891813892429758502) (lf 3440941) (lf 3440941))) (node (node (lf 6644129827) (lf 128654940913716) (lf 6644129827) (lf 6644129827)) (node (lf 1581121) (lf 1144030862041055304) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 999900281742016524) (lf 131407143526599) (lf 131407143526599)) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 12885606464) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570617411) (lf 1144039658134208584) (lf 5570617411) (lf 5570617411)) (node (lf 131407411962027) (lf 828747003763834900) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1663115) (lf 12080021515) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 7822239236948668891180) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385788735498) (lf 9371981937213971415130) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135255098540210) (lf 7453223278585886048278) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013707411) (lf 819749693805658136) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 9150639001836842729524) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 7305703374689027883040) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 126450683002904) (lf 1302559) (lf 1302559)) (node (lf 12550758555) (lf 9150539925943575281722) (lf 12550758555) (lf 12550758555)) (node (lf 23623114784) (lf 5903624713299868942348) (lf 23623114784) (lf 23623114784)) (node (lf 3506491) (lf 7305793452179133595690) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 16107044936) (lf 15503515811) (lf 15503515811)) (node (lf 55530236715075) (lf 8486529206778466173004) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826438324327) (lf 7231862348601457147924) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 16107044875) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 8486457131592242069548) (lf 4228243499) (lf 4228243499)) (node (lf 182524098199620) (lf 9150639028225121796196) (lf 182524098199620) (lf 182524098199620)) (node (lf 17114800375) (lf 855785094336987158) (lf 17114800375) (lf 17114800375))) (node (node (lf 83418980840614172431630340) (lf 1080962874132037656) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148056213) (lf 8412580088802280210486) (lf 12148056213) (lf 12148056213)) (node (lf 12618104422856248672278) (lf 6272568599774962565128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211543) (lf 8781559994178788212768) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 1053968763756265496) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211759) (lf 8855392024062220468288) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772475619) (lf 6493929530858903093260) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 882809992917844030) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 12416491657) (lf 15435874390) (lf 12416491657) (lf 12416491657)) (node (lf 954875284410613892) (lf 9371972926716181774420) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203773485263) (lf 855785094202769428) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302663) (lf 119855827861590) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 8264961099116549947444) (lf 35737416622125) (lf 35737416622125)) (node (lf 1958095) (lf 101164465954828) (lf 1958095) (lf 1958095)) (node (lf 1720444884563640414) (lf 8191264178321450680342) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447000599) (lf 954865381221548056) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 1116992771199778870) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244874) (lf 7231844327605877866504) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309861) (lf 7453340379872779288612) (lf 3309861) (lf 3309861))) (node (node (lf 123156108132496) (lf 126455380754476) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911309487) (lf 9372062987713613070400) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 828753600296828940) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 8781532989073698357310) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 9060401163) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 139653010145376) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217785703672605851654) (lf 1035953265466703958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194289) (lf 8191048005539336503318) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 12080021528) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 954862082821095476) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069697327248) (lf 909823889604427824) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3227907) (lf 7453367395972985421850) (lf 3227907) (lf 3227907))) (node (node (lf 18143619751945) (lf 125351037042712) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 9150666024534118629430) (lf 12953526455) (lf 12953526455)) (node (lf 105785658223678075989245982) (lf 855785093397463048) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 7453340380972290916390) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 102266795671606) (lf 15235063971) (lf 15235063971)) (node (lf 175926222913568) (lf 128649974693960) (lf 175926222913568) (lf 175926222913568)) (node (lf 16711999717) (lf 7453340366678639755276) (lf 16711999717) (lf 16711999717)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 128655746220096) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 1144040757645852744) (lf 13624713411) (lf 13624713411)) (node (lf 130857656139946) (lf 6272613642368306118676) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017446539126980612) (lf 12483387450) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234469) (lf 9150422824656682041388) (lf 11611234469) (lf 11611234469)) (node (lf 129207314784459) (lf 8855464099248444571744) (lf 129207314784459) (lf 129207314784459)) (node (lf 958517) (lf 7305658333195195957270) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 1026915279751708696) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 837769591081353270) (lf 1482805) (lf 1482805)) (node (lf 1531287650685190164) (lf 6124985639985762959368) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3260685) (lf 882806692772347936) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 1008926169741606936) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 8855464078357723643962) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843361) (lf 6493920523659648335884) (lf 1843361) (lf 1843361)) (node (lf 3277119) (lf 855785096081817648) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3506547) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 136353133035596) (lf 12416508069) (lf 12416508069)) (node (lf 55530505183301) (lf 9150639015030982262860) (lf 55530505183301) (lf 55530505183301)) (node (lf 110621361578709332567638062) (lf 828753600833699860) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 385055) (lf 16644137080) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 1116987273641639980) (lf 7449600047) (lf 7449600047)) (node (lf 13758931085) (lf 9372063007504822370404) (lf 13758931085) (lf 13758931085)) (node (lf 16577781943) (lf 999900282413105174) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136283269) (lf 864791188308672536) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680279) (lf 918834384642572342) (lf 34638307680279) (lf 34638307680279)) (node (lf 1835220) (lf 7231799291609604079624) (lf 1835220) (lf 1835220)) (node (lf 3326231) (lf 828755800930730020) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 1117021358502264856) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 1144019866924793920) (lf 69823216705591) (lf 69823216705591)) (node (lf 8634112179769926238370) (lf 7453160222693544607756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 1071961177267748926) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 1515697) (lf 123159932829786) (lf 1515697) (lf 1515697)) (node (lf 1026937276964839556) (lf 8855491114249139077204) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9372026984762366017742) (lf 999900282278887444) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1695903) (lf 1026943867054456839) (lf 1695903) (lf 1695903)) (node (lf 62125695672337) (lf 9150422829054728552500) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972615) (lf 101165137043478) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388927) (lf 7453205266386399789082) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546404981246148614) (lf 1080966172666970136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 8486484158687564480566) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711))) (node (node (lf 123158188531856) (lf 102266661453876) (lf 123158188531856) (lf 123158188531856)) (node (lf 140200551833775) (lf 1053954470104891464) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911075) (lf 7453250294686092181516) (lf 16040911075) (lf 16040911075)) (node (lf 3424597) (lf 8191264200311683235902) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205138888510980100) (lf 9060286488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 139653278580836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 126457193447558) (lf 1117019159478976598) (lf 126457193447558) (lf 126457193447558)) (node (lf 958547) (lf 6493974572352735019030) (lf 958547) (lf 958547))) (node (node (lf 1187977) (lf 589848) (lf 1187977) (lf 1187977)) (node (lf 16174686353) (lf 981883680853770292) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 1071961172771455038) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 828752502127362080) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 136347495497752) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 864793388808405050) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 999900281473581064) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375413) (lf 8191264187117543702566) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 125356540198966) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 1008926169741606984) (lf 106115691389105) (lf 106115691389105)) (node (lf 2040039) (lf 6051207677487115059220) (lf 2040039) (lf 2040039)) (lf 3408225))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 116560715481146) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115288670369) (lf 1035951066443415624) (lf 106115288670369) (lf 106115288670369)) (node (lf 136355549855972) (lf 7231799298206673846292) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 106507) (lf 125353654517784) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (node (lf 180324806475784) (lf 1144046255204073558) (lf 180324806475784) (lf 180324806475784)) (node (lf 13651122103079349665842) (lf 7453205264187376533526) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1543675923) (lf 15033171992) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 9371927873127721943092) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 5903588682303826657288) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 7305658338692754096160) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 1035944469373550616) (lf 120409073901723) (lf 120409073901723)) (node (lf 32439015923739) (lf 981886979388538938) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621479582) (lf 7453367386077380771848) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3359031) (lf 891813892698193962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 14227767368) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235342531) (lf 1144046255204073544) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929895) (lf 7453205263087864905748) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774698310208405636) (lf 1138774) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 981879282807144492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 9371981940512506298464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 7231889371298733047830) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029715) (lf 918833285130780696) (lf 29138736029715) (lf 29138736029715)) (node (lf 1387172460461588500) (lf 8486340043499488362550) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 117112082825364) (lf 7453151213295266594824) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244303) (lf 7453340377673756033056) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1026943867054456856) (lf 6375596055) (lf 6375596055)) (node (lf 1581229) (lf 918839882200711232) (lf 1581229) (lf 1581229)) (node (lf 6778806307) (lf 7453151215494289850380) (lf 6778806307) (lf 6778806307)) (node (lf 3473729) (lf 1071957878195994672) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 1450151) (lf 126458065109076) (lf 1450151) (lf 1450151)) (node (lf 117111747289283) (lf 1144030862041071700) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507192090831) (lf 828755799856988180) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187975) (lf 954862086377865268) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 8855464070661142249516) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 9150666053121420951658) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 8191210135125922136086) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954862087049461892) (lf 1035927976698888216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633159703) (lf 8412670160794827784246) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 828747002958528520) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 855785095276511268) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293649) (lf 100067101294636) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691405495) (lf 8486529200181396406336) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603345245796859940) (lf 7453178237092054122508) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3490121) (lf 909835988728627270) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 25841543503907) (lf 136354072559706) (lf 25841543503907) (lf 25841543503907)) (node (lf 56630151028807) (lf 1026940568519524438) (lf 56630151028807) (lf 56630151028807)) (node (lf 9372022478413690945710) (lf 8781532965983954173972) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214731789) (lf 1035953267949748324) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 918833285130944564) (lf 11879702701) (lf 11879702701)) (node (lf 16175079629) (lf 909815093511405600) (lf 16175079629) (lf 16175079629)) (node (lf 140204243140798) (lf 7453250302382673575962) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 86871553228934) (lf 1008911876090232856) (lf 86871553228934) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 8634085132875273601078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 7453232278088559411208) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 8781442903887011250214) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588751483038) (lf 1035944469373550664) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040911015) (lf 882806691430170636) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 8781650089261079969866) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 139650460008506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 1053967664244621384) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 8781325800401094754324) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155211) (lf 139647037456408) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 9150395803058917769260) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 8855446081551400173658) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 6493992586751244533782) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 16107044888) (lf 5570256915) (lf 5570256915)) (node (lf 12550840499) (lf 9150593965840568942644) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7453250305681208459296) (lf 3227913) (lf 3227913))) (node (node (lf 981886983952621706) (lf 119852807929880) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1414162721943142426) (lf 7822338323837052616762) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 8781559980984648679432) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7231979454286396899370) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 15301640264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 6272631656766815633428) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828891447050372) (lf 15301959780) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 9150621013826612281444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 7305703369191469744150) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 1008905279020367896) (lf 46732801122309) (lf 46732801122309)) (node (lf 99517816152213) (lf 864791189785149494) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 5903633718300100444168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 7453376406470775062560) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 1080989262411497496) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 1144019866924679232) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 6051207673089068548108) (lf 15772459235) (lf 15772459235)) (node (lf 3195205) (lf 8191237171017337569328) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 12416589989) (lf 14630469718) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289221) (lf 8634103163766457532500) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203907735727) (lf 7231916391796985692180) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302667) (lf 1116994971498381370) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 9150638997438796218412) (lf 16040452263) (lf 16040452263)) (node (lf 1695947) (lf 909801899371872264) (lf 1695947) (lf 1695947)) (node (lf 3113076) (lf 7453376400973216923670) (lf 3113076) (lf 3113076))) (node (node (lf 47830433718291) (lf 1144014369366392856) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091763) (lf 981884780365398070) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066955) (lf 6493974564656153624584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 999900283352629284) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454623) (lf 119858310889516) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 9371972915721065496640) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 8191075021639542636556) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 1071978769453793374) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 128657893703776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687883331) (lf 1026943867054456918) (lf 56630687883331) (lf 56630687883331)) (node (lf 24696987696) (lf 828747003898052630) (lf 24696987696) (lf 24696987696))) (node (node (lf 3288604689) (lf 1117024658312331376) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607919) (lf 1008905279020531764) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429406412) (lf 855777395541000234) (lf 131956429406412) (lf 131956429406412)) (node (lf 3187075) (lf 909828290133966874) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768341) (lf 1116998268757737496) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418639) (lf 7453250292487068925960) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 909828290939273254) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 131953475846196) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 119852807929928) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941383) (lf 1071957875780075532) (lf 135805726941383) (lf 135805726941383)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 119859653066816) (lf 11611185285) (lf 11611185285)) (node (lf 6644359235) (lf 1053968763756265544) (lf 6644359235) (lf 6644359235)) (node (lf 131407411765419) (lf 7453178241490100633620) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 12080734260) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 9150404810258172526636) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 9371999951612480929882) (lf 120410416455883) (lf 120410416455883)) (node (lf 991349) (lf 8191093041535610290198) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 94562832187416) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 9150666023434607001652) (lf 12282388643) (lf 12282388643)) (node (lf 1531287650685304900) (lf 5682263782215928414216) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3178765) (lf 7453277327278972731424) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 131948912230424) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 9371900854828492554298) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843423) (lf 6051198665889813790732) (lf 1843423) (lf 1843423)) (node (lf 3522875) (lf 7453376411968333201450) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 16643981384) (lf 12282355879) (lf 12282355879)) (node (lf 46734412128323) (lf 9150611993433217990732) (lf 46734412128323) (lf 46734412128323)) (node (lf 61030076833839) (lf 7453223277486374420500) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647185) (lf 16643981319) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 8855392013067104190508) (lf 7449468971) (lf 7449468971)) (node (lf 13758980293) (lf 9371999957110039068772) (lf 13758980293) (lf 13758980293)) (node (lf 16712130743) (lf 882806692101259286) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645083369476) (lf 1116991671687872536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 828761849185206420) (lf 8486367065097252634678) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104419007622332438) (lf 6493929528659879837704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 1080990361923141656) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211743) (lf 9371900858127027437632) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 828744804203675660) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 891817192172601406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 1515685) (lf 16107044950) (lf 1515685) (lf 1515685)) (node (lf 1026932878448541828) (lf 8634112170965712289876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203773485231) (lf 882806691967041556) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433735) (lf 123154362794070) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 8486322028001467220020) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893198023) (lf 909804098395127820) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640382) (lf 8781559988681230073878) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47832447049751) (lf 102260353220632) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 1144014369366655030) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244826) (lf 7453205256490795139080) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 7453367401470543560740) (lf 3162407) (lf 3162407))) (node (node (lf 123158188531870) (lf 136350985551916) (lf 123158188531870) (lf 123158188531870)) (node (lf 105015911309471) (lf 112155958018120) (lf 105015911309471) (lf 105015911309471)) (node (lf 65427854647335) (lf 7305658327697637818380) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490125) (lf 7453376422963449479230) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852274697) (lf 1105944) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217821735768159698950) (lf 1080989262411497558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974449) (lf 6051252714582900473878) (lf 1974449) (lf 1974449))) (node (node (lf 1187981) (lf 12214255640) (lf 1187981) (lf 1187981)) (node (lf 106114751766673) (lf 8412670159695316156468) (lf 106114751766673) (lf 106114751766673)) (node (lf 131956429406352) (lf 111063023394890) (lf 131956429406352) (lf 131956429406352)) (node (lf 3252619) (lf 7453376403172240179226) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 126450682888216) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 9372062982216054931510) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 882806691161735176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 8191237165519779430438) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (node (lf 12953575609) (lf 131948912230472) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 7453367388276404027404) (lf 1892581) (lf 1892581)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 131954281152576) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161584323) (lf 1080992560946430024) (lf 14161584323) (lf 14161584323)) (node (lf 130857655943338) (lf 6493974571253223391252) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9887797121270329483274) (lf 12885426187) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11611234445) (lf 9150449846254446313516) (lf 11611234445) (lf 11611234445)) (node (lf 120410416439491) (lf 9150612004428334268512) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023543) (lf 7453232285785140805654) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1035922479140667416) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 7822257256844736544822) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916741) (lf 6493920521460625080328) (lf 14295916741) (lf 14295916741)) (node (lf 3293453) (lf 891813892027105312) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 1026940568519524376) (lf 2080595991) (lf 2080595991)) (node (lf 1581243) (lf 9150611983537613340730) (lf 1581243) (lf 1581243)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 882806693846089776) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3539315) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 14227783764) (lf 11208532105) (lf 11208532105)) (node (lf 55531042054213) (lf 9372062994310682837068) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361578709332299202606) (lf 7231871355800711905300) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647199) (lf 954857688331354156) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1144008871808516140) (lf 11879702699) (lf 11879702699)) (node (lf 112713499443340) (lf 8855491124144743727206) (lf 112713499443340) (lf 112713499443340)) (node (lf 1144050661371723958) (lf 1071957876451164182) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 98966046916740) (lf 100060390408216) (lf 98966046916740) (lf 98966046916740)) (node (lf 30239992635415) (lf 1026920777310076982) (lf 30239992635415) (lf 30239992635415)) (node (lf 2031828) (lf 7453160220494521352200) (lf 2031828) (lf 2031828)) (node (lf 3162395) (lf 7453250307880231714852) (lf 3162395) (lf 3162395))) (node (node (lf 8191210140627843104918) (lf 1117024657037197336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 8486484164185122619456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 8781325796003048243212) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 891820490707484740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 1450121) (lf 125358956118106) (lf 1450121) (lf 1450121)) (node (lf 43435608825923) (lf 9150639019429028773972) (lf 43435608825923) (lf 43435608825923)) (node (lf 9372026984762366017710) (lf 1071957876316946452) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695919) (lf 1026943869403299936) (lf 1695919) (lf 1695919)) (node (lf 62126769446929) (lf 8412580087702768582708) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714439) (lf 882787998188994582) (lf 16040714439) (lf 16040714439)) (node (lf 140204310257855) (lf 828752501724708890) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517546408279848181766) (lf 1116994970222805016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 8634058111277509328950) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 828752500516749320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 7453250308979743342630) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 1080976068271767624) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007367) (lf 828759097855049740) (lf 15504007367) (lf 15504007367)) (node (lf 3473749) (lf 8781560010671462629438) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205143286557491204) (lf 4832034827) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 136354877866086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126457663250566) (lf 1144040757645852758) (lf 126457663250566) (lf 126457663250566)) (node (lf 974947) (lf 828750302432985110) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 13690830872) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 1008905279020646452) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 999906877268279364) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 7305649331493499338784) (lf 3318163) (lf 3318163))) (node (node (lf 10404224882845061103626) (lf 139646433034264) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711688377) (lf 8412580091001303466042) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612367) (lf 1071957875511640072) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391797) (lf 828759099868315690) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 136351656640566) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 1035947767908483144) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712081637) (lf 6124994653782087483412) (lf 16712081637) (lf 16712081637)) (lf 3440993))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194036617376) (lf 1053965465221333064) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925227) (lf 7305586274501646270484) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 126452897726488) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 139654620758136) (lf 26941055131685) (lf 26941055131685)) (node (lf 180324806459400) (lf 1144050653250650198) (lf 180324806459400) (lf 180324806459400)) (node (lf 2023651) (lf 8191075027137100775446) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 15301640216) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 8412724202890844700724) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 6051162634893771505672) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 7453232291282698944544) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1053958868151468056) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 1026922976333332538) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9371954918371161129118) (lf 7453376393276635529224) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408183) (lf 909828291207708714) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 704584) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161633475) (lf 1144050653250650184) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574827) (lf 8191075026037589147668) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918813498284261508) (lf 14630871130) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 1026915279751938092) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 9371999954911015813216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800679) (lf 7453250300183650320406) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122323) (lf 954862082686615576) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622771) (lf 9150422830154240180278) (lf 12416622771) (lf 12416622771)) (node (lf 52232641470535) (lf 8191020976244990836744) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 7305793446681575456800) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1144037459110920216) (lf 6375858207) (lf 6375858207)) (node (lf 1482925) (lf 105558888218688) (lf 1482925) (lf 1482925)) (node (lf 7181492323) (lf 8191020978444014092300) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 7453340386469849055280) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 131955623329876) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311491) (lf 8855419056655101018196) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192090799) (lf 7231889370199221420052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302673) (lf 1008905281906409524) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 9150611975841031946284) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 9372063010803357253738) (lf 6375989319) (lf 6375989319)) (node (lf 25233924212) (lf 7305793441184017317910) (lf 25233924212) (lf 25233924212))) (node (node (lf 116560313360516) (lf 1053942375476805656) (lf 116560313360516) (lf 116560313360516)) (node (lf 11437512784544503578662) (lf 8486457137089800208438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 7453178234893030866952) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 882806693040783396) (lf 3326235) (lf 3326235))) (node (node (lf 10625612834976808763408) (lf 11543314476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200686117051) (lf 8634103152771341254720) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789637) (lf 828750301761896460) (lf 15369789637) (lf 15369789637)) (node (lf 3162443) (lf 999907981276201030) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 139652607492186) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630687899719) (lf 1035947767908483158) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974385) (lf 8191246162823429537812) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 1144039659006836836) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 954862082686779444) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101173905) (lf 909817292534661156) (lf 15101173905) (lf 15101173905)) (node (lf 140203706269886) (lf 7453277323980437848090) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 100065692762246) (lf 1026926274868150296) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 8486529194683838267446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 6494019600652427411464) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715))) (node (node (lf 3422871587) (lf 125356405981236) (lf 3422871587) (lf 3422871587)) (node (lf 9371810785588483047582) (lf 1080980466318344264) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577781959) (lf 891813890684928012) (lf 16577781959) (lf 16577781959)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 12885491776) (lf 11611185315) (lf 11611185315)) (node (lf 5570601027) (lf 1080989262411497544) (lf 5570601027) (lf 5570601027)) (node (lf 1630361895557480490) (lf 6125012668180596998164) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1269899) (lf 11543085067) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 9371756731943835041836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291179273090748661770) (lf 8486529214475047567450) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 7231862349700968775702) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 16643981336) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 9371954894725486215220) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 7231754255613330292744) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 828759099197227040) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 123151745466392) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325099) (lf 8412670162993851039802) (lf 12819325099) (lf 12819325099)) (node (lf 23623114846) (lf 5534689831825006821388) (lf 23623114846) (lf 23623114846)) (node (lf 3391803) (lf 7453340383171314171946) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 15435874376) (lf 11745419427) (lf 11745419427)) (node (lf 42336097181763) (lf 9150539935839179931724) (lf 42336097181763) (lf 42336097181763)) (node (lf 69826572574799) (lf 6493992585651732906004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 139275) (lf 15435874315) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 954857684774584364) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 9371981942711529554020) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 7453277321781414592534) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836929063844724740) (lf 1026919677798285336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622741) (lf 8043645207327418089526) (lf 12416622741) (lf 12416622741)) (node (lf 65426780905495) (lf 6051207670890045292552) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227925) (lf 8191246169420499304480) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 1117018059967332376) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244527) (lf 8412670166292385923136) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 6124994649384040972300) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7453376415266868084784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 15033172054) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182341) (lf 8855464092651374805076) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773485287) (lf 7453277320681902964756) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433739) (lf 1008922873824018516) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 9372062976718496792620) (lf 16040583343) (lf 16040583343)) (node (lf 1695943) (lf 666609718516678668) (lf 1695943) (lf 1695943)) (node (lf 2089087) (lf 8191246163922941165590) (lf 2089087) (lf 2089087))) (node (node (lf 30238650343447) (lf 864793387331960856) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 1008906378532274230) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 828750301493461000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 1071957877390688292) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454609) (lf 123156845821996) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117039) (lf 9150620994035402981440) (lf 140200686117039) (lf 140200686117039)) (node (lf 56631493189671) (lf 828752500785184780) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293515) (lf 7453367415764194721854) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 9059893259) (lf 1368199) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 131956428636256) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 56630687948871) (lf 1035951066443415638) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974511) (lf 7305604289999667413014) (lf 1974511) (lf 1974511))) (node (node (lf 9731940489) (lf 1144050654123114616) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 1026919677798449204) (lf 12953460909) (lf 12953460909)) (node (lf 123159128408208) (lf 909820591069544490) (lf 123159128408208) (lf 123159128408208)) (node (lf 3195139) (lf 999900282681540634) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 1144019866924613656) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 9371972910223507357750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 828759097586614280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522861) (lf 999900283486847014) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 136351522422836) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 123151745466440) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 7231979437793722482700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 125357211287616) (lf 15369347237) (lf 15369347237)) (node (lf 97322144410151951708749891) (lf 1080990361923141704) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 129207851638955) (lf 6051252713483388846100) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9887652990688889487364) (lf 12214951990) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686315) (lf 837764093523214380) (lf 11879686315) (lf 11879686315)) (node (lf 129206509478091) (lf 9372026973210245202010) (lf 129206509478091) (lf 129206509478091)) (node (lf 958565) (lf 828753600967917590) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 954857684640038936) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 9372062981116543303732) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304852) (lf 5903624711100845686792) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195149) (lf 8191147090228696973344) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 136347495612440) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 1144016568389910586) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321377) (lf 6124985642184786214924) (lf 15101321377) (lf 15101321377)) (node (lf 3211583) (lf 8191264189316566958122) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 17046683720) (lf 15503646887) (lf 15503646887)) (node (lf 55531042021443) (lf 9371972922318135263308) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438291535) (lf 6272640663966070390804) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253963) (lf 16644104312) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 9150539918246993887276) (lf 4228243495) (lf 4228243495)) (node (lf 13758980237) (lf 9150666049822886068324) (lf 13758980237) (lf 13758980237)) (node (lf 17114783975) (lf 891813891356016662) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645284720644) (lf 1144013269854748696) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 828744803935240200) (lf 16711950549) (lf 16711950549)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 1117019159478976536) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956087) (lf 981890277923536960) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442819) (lf 7231799293808627335180) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 909831590682116158) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 1351817) (lf 16643981398) (lf 1351817) (lf 1351817)) (node (lf 1026937276495052932) (lf 8855473099850629562452) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773452495) (lf 891813891221798932) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695879) (lf 125353654517846) (lf 1695879) (lf 1695879)) (node (lf 35737416605713) (lf 9150404814656219037748) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972619) (lf 765694407877148694) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 6125039693076896153626) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84022336846697872777953286) (lf 1026922976333217816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 8265123229802647207990) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489179290) (lf 8191075019440519381000) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 7453376408669798318116) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079184) (lf 139649520484396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551866551) (lf 1008918473160097864) (lf 140200551866551) (lf 140200551866551)) (node (lf 13208400242012121219142) (lf 7453232280287582666764) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375445) (lf 8191246185913173721150) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 1138712) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167038635) (lf 131956697071716) (lf 129205167038635) (lf 129205167038635)) (node (lf 113263053914246) (lf 1117018059967332438) (lf 113263053914246) (lf 113263053914246)) (node (lf 974965) (lf 6125039690877872898070) (lf 974965) (lf 974965))) (node (node (lf 10805715081) (lf 12482723864) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 8486457135990288580660) (lf 12953460881) (lf 12953460881)) (node (lf 131956429389968) (lf 130854232694894) (lf 131956429389968) (lf 131956429389968)) (node (lf 3260675) (lf 8191264180520473935898) (lf 3260675) (lf 3260675))) (node (node (lf 32437673615379) (lf 128649974579224) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711622839) (lf 864793387868880954) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 891813890416492552) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260721) (lf 7453376409769309945894) (lf 3260721) (lf 3260721))) (node (node (lf 12013854883) (lf 116560447045686) (lf 12013854883) (lf 12013854883)) (node (lf 12953575601) (lf 136347495612488) (lf 12953575601) (lf 12953575601)) (node (lf 16712081639) (lf 7453376395475658784780) (lf 16712081639) (lf 16712081639)) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 136352327729216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235326147) (lf 1117021358502264904) (lf 15235326147) (lf 15235326147)) (node (lf 129207784521898) (lf 828750302298767380) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112709673787525) (lf 1105992) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 918828887084433452) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509461699) (lf 9371972933313251541088) (lf 129206509461699) (lf 129206509461699)) (node (lf 8523817079) (lf 8191102048734865047574) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 1080958476085461016) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703204) (lf 837769592020877366) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916693) (lf 828743704423596040) (lf 14295916693) (lf 14295916693)) (node (lf 3326221) (lf 909828290536620064) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 1035947767908483096) (lf 4228112411) (lf 4228112411)) (node (lf 1532085) (lf 9371972912422530613306) (lf 1532085) (lf 1532085)) (node (lf 6913040483) (lf 7010429357724455305228) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 891813893100847152) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 1368229) (lf 119860995244116) (lf 1368229) (lf 1368229)) (node (lf 55531042086981) (lf 981901273039814740) (lf 55531042086981) (lf 55531042086981)) (node (lf 110621361574202983892762670) (lf 7453232284685629177876) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647215) (lf 94567060389932) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 9150566939844758159404) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 9150639029324633423974) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7231979443291280621590) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 100061329932312) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307581975) (lf 1116992771199664182) (lf 34638307581975) (lf 34638307581975)) (node (lf 2031840) (lf 8191029983444245594120) (lf 2031840) (lf 2031840)) (node (lf 3195163) (lf 828759099465662500) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 1144046255204073496) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856825886) (lf 8412724209487914467392) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1603345245797105732) (lf 6272586616372495335436) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3375433) (lf 909834889216999492) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515657) (lf 126458467762266) (lf 1515657) (lf 1515657)) (node (lf 47833655337027) (lf 9371999948313946046548) (lf 47833655337027) (lf 47833655337027)) (node (lf 8855513644349823500462) (lf 7453340371076686266388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842271574581133446) (lf 1035951066443415559) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 8486367063997741006900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 909811794976522266) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 7453223280784909303834) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517546408279781031942) (lf 1144016568389681176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 9371927874227233570870) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034767) (lf 7231862342004387381256) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 12080185396) (lf 2617548835) (lf 2617548835)) (node (lf 7084410014100092207262) (lf 1117004865827602504) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007335) (lf 7305703363693911605260) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 7453376426261984362564) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205143287027277830) (lf 9060401176) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633913991695816810634) (lf 139653412798566) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035941177349128326) (lf 1117021358502264918) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 7010483406417541988374) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 14227767320) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497320592) (lf 1080962874132316212) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704933443) (lf 5460866824533992112136) (lf 5704933443) (lf 5704933443)) (node (lf 3416479) (lf 7453223284083444187168) (lf 3416479) (lf 3416479))) (node (node (lf 10404368998033136959498) (lf 1080976068271767576) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1116998273120780468) (lf 8486367067296275890234) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 140202699612319) (lf 7453340364479616499720) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424565) (lf 7453277332776530870314) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 139650191573046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 1117012562409111624) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974501) (lf 6272568606372032331796) (lf 1974501) (lf 1974501)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p32379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c4007817ca2d700dc04d5169a1fa1d92395c72b0181459e36883c28e430304390884f0e1201ea8b2c06302e205628b1c6090925458629690faa2a31c840605097a12e08a242bd151018120de42b88370d09457e04b9127a24e1d728acc06322b145761c183bc8eeb43f43ba4477883211da8adc06300fd456601d8076a2af05c407482ab21494556031908ca2a70fb417150a580c643243fa875d044e003c00190a4a193018c3888739219142e685c822aa2a31c9c3cdc8250f35453e085819d01120e0c19f817d226e453685e87408de3005406086f10ddd452e3fa8768a29306dc1b35147821e450a8a2c0dd09e9450e03681b902c91ebe41f87aea21f043c88747bd8f3e1ef28a0c79d227f1fd43a250d9a1b2030289ec723018144ee87f81c6a27343f438c51378216055a135c38304d5152e281855d0a9544d616083e4a2670224135513187620fba897c8650f1f215c3c7512d904a1d9a895c09722531da4893c7f50e39449604680f3053e439a361c6c310ab1b34421885710a91fae42b87eaa0e742f43b2478da0e61e32422c8471089448e39480c0a2431f9c400886a8fb3215c3ec511f860a0c82824c76120920b7a871c1e521c6424a88ec305063f1a6c18f511b8d52159436b511983660fa288bc6950d3e1b0a88ac0f1216d421e8438abea227134c06f511181de1bb2845c0c7019a422a887c06d036e0d4c0b1510d87fa03dc0e8510b84da442606086f10ec5441e4278760a20b05c403b510383ca174c1165101907e1d6287fc74d21fb20fc38650f180ce43c287dc065018242ec0af50f990c61e3287bc0ff21eb166c0ec50f38ec6430c17050f1807201da38bc8510e2d423e84782e0a0031a143669001106943be43086d6a00f1a5480350ed9fea200a84fc685213e200a875d0370b8143a607a90e780aa0292872c08900ce079486790e384da43863ab90df90a21d8a85cd0b90eb1437603390cea1b70654060809921b31c8442787148dfb039c14682e08ddb023402580a4800b1d543ae86ed0dfa1c243dd80048e4b1c940604005800a01ea3dbc83f0f6d435e0db90d580da0d4c0b450d38eaa433a868c75d0fea1eea867c1e504514336208852d08e9432e06f802702c9432603b800102ad431e04b82df218b1c5c861c8510ee5430604984cd01bd42fe85d80c0a17b20fc39a50bb8e6a42e641f87248ef31bf43bc4005800a11ca85bc08d211542d642787308deb019437a50b380ca00ec0748171211b01dc060908d0e1142c64128742a14342843aa50af833a055a856c84f0ea91ece428873e8df3213c3d946f190a21c8a003c17f0e7e1d0c37886f90e461f340608007091942ae3a188250f9942a63a481c8831b023c0c646f58216030439087230e4a1bb437886f50e921cfc39a81c902fe15740ac50a7821e058a39bc737104a1d6a852c15700ee428e39890a1909e1c22396c8510e59427e4318834a12b024484a5033812640ca84ec6fd0eb9426e2d0860b0e0f1c1c40b509990ca206642b8818a12f1d7406086fd0e514256163827e8323023c0c8509383ca089a0c8c1170321424616f908f81821dc4846c84f0e41422e02980a4a113031c06483e8906319ac381c7031061421e2b48abaa10b218436a43e3811e06421f0c3e301b20f823c5c0db07c91c1632486e283f31c143c541f783ee07e43495083a0f2163a803c861200d420635086c0a00f1a7c36b477d90ae1df242cc859200d41fe34c84fb0a2d41f635684670a6141ee0dd83e501ba1622430c8610e0f1c1c429c8530d9941e637f87faa0ef1aac36b507583860fc2839c7070f420fc23edc7a10f0b218c3c247018fb61c04838c8590d9941be43088630ef51dfe19081f38d9a07cc3bf506d87e241ae3d186ff8dfe2154366506982a60d22833c8470fb5419635986e28fd3218c3f450638e021e241a447d78a621f5c3f1c8630fc5418682f869285fb211c3bf42ed85fa0bb406f505f805a00bc2dd505d83fa0b2413e505b8d62054c2995059858e09ea82bc2c504f94156369866910c2218c41547fd8b1e13de42288470ff913b627680cb09ed0d1e35583b7068d414e34c84fb0a29414600d802f08a5413e0f7829b04f5413619681130279405e2109016a097043c09e5049909e1dc2823c0c70196160a822c4db0372160a821c0cb01b6074a820c07108ed40fe3dc903d904a1cda2eec4790bba179c349503b81a2035c01950398d2e171481bc6cd100e07ce423885883e307c40f98692a06b01c426a8476a067135c2565031866204f2817c0f703560742816c4df01bd40ae08a8510a0531344813c1af0b05409607b902380d6020a0edc0c501a6075a0eac1db018e0752810c599203f134427a501d81fa0bfa80dc6b30d6e181280cc2c30cc5405e04984d509494036049841b20194056267858580e2106423c45818b0a036c2c05013899e13d2808c1af0b3213442c3500f80d603ec041500d896a1334252500b899e11da804c6cd07de215442b87a2a00f1a5436650058916400e2a486cd0fd2400643188529fff0b2413f4ffd83ea09ea7fdc843100b215c4024ff9851e3fde366876d1066216a7fac86310c13fce08f818a8d8b1a5435286c49fe3142428580329fdf0b643364fed86120eb41c34feb83ea0b1411c4fe98aba140c2a446c18d2a1b027f3c4670905) (ReplayFast.packedGroup 6 0x9c43b2883f0eb2019c156909304be46aa39ac19f00ce0cfc89b442f8b3240a20f5c25f1ed901fe21781eb1ee63e9c7788f8f1afe3b0c155808703ca03ac03f817102de3c9472f80f10e6901fe0ce80eb03ca021c155806700fd1c361d281d088ff172422a407f88fe439413685cd0eca1d8c41f88510e1a1c8c03b807f018200f423290e288ff0234142828721d23d4a23bc06708ee11fc38485cd109e434a23bc077007a11dc7e74735a16e0a14136876310a21dcc8ae82de88f30084017847886870234142828721ce3d4a114c087163107ae21782291ec63d746b28ee31d3a0ab4044838300c603ac0cf810b0e6246ac1a1833b0e86060c2a08a911e0e05c41f681eb1ef61cd43b188510e961e5c0e583bf0b1a432636785808e6b0224156827103c2150e12a8f3883d7042c0448ceb0a861cd413881eb20012a462a080eb00c6022415680f10f3a1d8c4288723152203047bd84bf0b2e409a548c76310a21e5c39191b48f3b0224046827104de078414290e71e711cd63b28763107e214439a8723236e05623a1c0eb00c60e0c04482ad0e821d0c41f88250e1a1d9c138826f00060a143ce91051e0d1e760319115230e38fa398c10b033e03ac031838301120ab43ce818310ae3dec39881711e0e03c45ae4731833e03ac0318383055a44dc398884f0e12018c04490c90fea1da48bf827090af159c87d815f0ad61ce48d983c28acf15a42b3885707851e7603180890e821d0c41f88250e6a1d9c89b826f02e205bc1428f07222a38fa114c42f011a019c15b879d23560cfc7388eaf1a7a3a9c043819f01d60e0c0f282710eca1d8c3b4883f10a21fd43a887590e461dcc3cb8745045203042e684bf152215048e38ed323923a141f69153077e0b7c333862f0d9e0a141438ed51d26198c02a80c9014947260cf80f1035e47248e5c3eb03a147260d782b7077e1b3c2cb8586a38f03ac06084bf0ad6132c1df8ed501ea0fb474291c18cde2d7e2cd84f49523021c0c181030002041c7048053027a0c6c1988e93050e082a3cec2b700ce1e746a38ee71dca39c4075808903ca068c8ab9093214a3b6c3ac816f107e38543b29115050a09b23cec2b700ce021c8e0819f1efe3a9c6b6915701d63c340788f8716ba2a443ce91b896bb06bc2cb81d2952310045ae442f885e2a445af8f631eba35947718dd7055a02248dfc38301d600dc144912ba25609ba8dac0eb00c60ab4060856b077e45761f591b896bf0cfc8da8e70952310bc5af842f1522021c0cf91bf1ec63d746b28e9d1bae0ab41c1806302160a2413787650ec620fc42887350f2e44dc0af915d078605c42b483eb1e0e46bc7bd51bf833e021c03382b7237e35c47bf8eaf1bc20e0c0f2810b01c600dc13887650ec620fc42886f30eb21c8c00a822d01824716204846b0b9a12fc7d791c380e211fa8dfc2b700ce021c8df91c1870607941388765107e1d6484951bf833e3a9c6b6915701d63c343ce819f22ae3c348dcc59b03a9438607f84f48f3b0adc0cf80870a820fac3ce8f97035e165c8708582a36342f43cc479d82160adc033819f010e46c41e087990f3a20fc3fa87350e52057c8dbc567018146c615b856b0ad245c2217cf731f4e3bc47c78d7f1d8637cc03382ab010e0794075819d021600dc144826d21ca1d943b187690b9a20fc42887f50de61c34391871d002a01ec060809b085e1174871cfcf202a3f52548d1b915222d7e7718ee71b8a3b9403382b7010a0a248714a91a37246c4043819f236e067c04382b715223dfc757838303ca042c58cc183225a09c2548c2b7033e2a441f58b1923522d7c8ab84011e1946f6365853ea283165c0d78588a1c3019c25f84db09be42e47ca85d31f312c660cf80871ada34f41c1915d021645040c14a91833e2d748708a9123522d7c8ab91bc952335b4688838305122c641d08a90a1c30fb45af810b21c246f678691af8b2e0752870c2b700ce067c0438383235d2d7e15b8067010e3a9c6dd838321260a24870826e96bb2d7c2ab8b5d0c3e1a1c37251bb8c861b9a8dcd1b91dc60cfc73851b9810e067c8da91b79ec63d7474e8dd7055a0e0c0858289030609bc896d12d0e8546d604382b7067e3abc69e8ea71b7603ac1c181e5006e0a248958270a3633bb47db91ab23623db28d9c7f50f3946a615b8067033e45748d49092a3630adc033819f010e3e1c75c8383021646be8498183227f44fc3ae51ad856e067c1c19093078646a63ac883f0f312d7e8d48557165e2d7c1d88b2107361a3c30f51aba34e3db28d4c55716b9469e19f8eb88fa31e7c3e851a5909e1cf28afc2ab01ce424c144915ea3470214073828d0082025a8d0c10502da055a8cfc08f036a46428cec1ab01bd442688482709fff02447ff519b80a2403a8ccc5472001465e14680e72121465603382288e4f1c9c060514f80ce453a8c9c101099e037a8c8c101231f134406f4a01a1b2026a4f9c9f3076e28028c6c2eb01bd462e1f681c6a313022487d518782de01da8c2c6f90e11460e3d987b4a3030a1416f51638822458a8bfc00300ed42e685c80c0a2fb0ac48495179820245e28bdc7b50f9321443e4517981220af406f44a9812612a285dc0c1217605628bbc35d07d112b604984aca2eb01bc15f80dea2e3067c0439170a2e70cfc8525171821645be19f90faa2db)) (q (ReplayFast.packedGroup 6 0x42e2814c0e521b5177603885dc800b01a40024863832e42ca42fc2b32051217603391ac84d70224135485b855a454a428c08b22c5213e15b9170908f01a4881483f8986433241ec197234120ce03891929053065c8b24827832e455a412c08522d5207e15890e480f7018c03d407780c601da03ec06300f901e603180788b871a5c2e1417d810e05f2113c067044d026e042809a84db0224136417f810e05fa0c1c087030511ce0348472812f021404b448f8116123a238c06908e111d603484748303021c0c0422d80ce08b2115c0670455057e032815e82b301940ac415b80ca056a0aec06502b9055e0328156891b022c24644918116124204cc08501310276042809c86471a6c19143218d360c82192c69b0649146e34c851a8a331a6428c45178d32145a138c08904e1124e04584928d8f1a5436345158d321452137c08904dd171634b85c48b7f1a5c2df45c18d2e1702409c84710251f9642387e48f13211c3c44807908e201a379c83f0de51d4641f87508e5f20fc3974801909e4542375c84f0dd51f1e427881e8f53213c3e347a78f521e9a3cac7a90f291e0e3d487828edf1ea43b747ff90021ffa3f8c8010fe11f9e40087e68fbf20043ef47d590021f523e2c8010f89105e4198416903b20cc40e4815906620523e9c8330fa51f0e41987c2901320cc40446fb90c61bea40bc863102d203e431880e8f3f1e7c41447f78f3e1fda3d8c79f0f611fd63fa88268ea71fd43a947f3904a1fca3a7c8250e9d1bbe42886ee8f5b21443d646cd90be1b3241dc85d0d9920e642d86cc8d0b20f4342483590761a123d5c8390d091bee41a8684882f1eac20b40158df6005237bc6f700291bce37980148ddf1bbc00a46eb8dd60052857c0e900c644ea849c383033e0acc1de505d80c606540758173007244ea82cc06722f9415e0858065215d413e0ca91b6a09b1a6c88f5049835a443281ac09120b940860489056a017024482c4ffd80b241327f9c091209d3fae038900a8ed303fc81044a581261292056c08d015902a604680a8894f024c25344ab812612aa11cc06f04710a0e048828284f7024413d427d812209f213fc09104fd1d860488ffc85030244140416b80da05aa053c08d014d029604680a481570234055416580da05923aac08f1fe5062e047818a8313023c0c4418f811e063a23dc07108f511f6038847c8e8b108481a473d80a24092060c06f1fd5020e167911280ff01fc0608f731f4e3bc47c782ab010e07948738f2501da020c6f9828904da1da43fa871d012e00dc02090e31afd020e7d390e71e4a3bc47c78cf9010635fc0b3876d1cbd1bb6824826c82cf03b40ca81e5010e0aac033810702e600e48788709109e1bac39e8755002a059c8db4083809603bc036808282cf05fc86790930b5214141c286af2001030603f86ed01821d1415690e702ce3b8c6e28ee51db6021414481e522b9059e0cf91bf02ce1d846b6513ba27601da0b3c2ad00da07948b68166a37f021c1568f5d1aca46fc6eb51cb8356429e03690a6818301fc06087459dce3d8c7bf8087033e0e0c15b81e504e21da43fa8745236e1db472751b7810e041c0be40c18dda01fc0608ee51eba35b40cf90e70ec33c341f687610eda3922874c5b700651db6087876380da059a3b0c0eb02e644ec878475990661db2060c6ed00fe46dc03691cb0182351c76d8163239a38523a1c0530e470cbc09e416381d6079404482ad011a05cc8788709109e1d841368285050e43a476f40c180da058c8e680c082c70ab40f2810720510306156808903ca0e0c138876310a21e5c3b987230eca20fc3ac819f00ce01b46928e2501d60fb406090cf22a60efc25f85cd0cce18ac3678e690cc6032406c874302c5472e156806d1aca3b8c78380eb033e0e0c1f691cb1c7e47360878166a39705cc39f81c6a39303ac87851c781e21c36046870d014946de873807e82d301b40b451b581e2460604682a301491d0e00d838301120ab404682710ec62144052877323011bb63768742a30f01b40d581628e87097c7d046ed80fe1d0c3768b18a26f094c79e46ed855a02240f290e70dda44dc6e28edb05124576136876310a21dcc895513783ca0ab48ae8de901ce0a2489b517f851237a28b6c103205145760f2915d05120a1c1298dd0a2bb0ab4044838304e21d8c42887732256372c073913781120e0c13887690fea1c748148001012d44ae156912a8ddb1bb412f8eec8ddb079404482ad070609c407786ed050a097c3b188510ee60ab478f912b81da0fb416f510584da1d8c428877323960b7a873c06d035605a2814c089033e0e0c8144743855a3d7477183830e863c1c1f680ed07060ab48738f6c8e7f02243a7874b104a21443b3873f22d9439e04482531e720784143904904e1430e86187628e87022403681ab02c6043c71f87431bae039c144803f22551d0e07b902f074a1bb203fc07f0e86434a871cf5304a63eda869c25f1f6d1d0e3a18ee71ec63dfc7578087033e0e0c08582b703ca40a681482708ebb3cf41298f868e53039c033806b03be0104113875d0fea1ca437d8739018200540af840908d2402c7ca50298ed21fd43a2817c8e8707ac3a18b1984be3e1a3a1c2ad0e8639c419f81e50112019c8498759107e1d94136828715233b7c1298eec8e87079404482ad0706) (ReplayFast.packedGroup 6 0x45a60b78e8521ae3c7a8b2c1b702d1458e0788dd71e3e40c412a8efea2c305f48968270881f0a8c86940f19bae03ac0b181e5011201fc0d680f10686103c88a828503a20fac376440f81d60eac72c810719ea103c548ca911e95447e0f8821ea21b04bc8868130a06303ac1548287219d339e0f280670552022481882871c6a339c08391c900721c2438590ad220e1bac396822721ba09c42d4812f02621abc1c2910da23a13fc37d877aa06303ac0f282a9219e09b471a876521fa47226ebc16300fe44346eb80e71a22097c6f44dd783ca02241d58dd71a2233348184dd78756097c12b8dd6a21b447c03f91572219457e0d683fd21e9457616786e0881f079403382a901120a1c82e8045103e09b43b2875122021bcc106820b044e16a418186af07e21e8c4028837081e16fa8abc0f122a7012c811463b8c7636328a8c0e103a144ee06e83de99cb33946e59031851240c289bc3eb22fe1bb26ebc1e51bae022482e86ed05123742895c03f012d447e88f8d54a1e70aa4879826c886f07941548287103e10dc136511f84be3c7a886c3431af141ae12a8d609e0f1b7c16783e6886f079415487652202089c35787510e5e452c0338089086d3a7682c873720ad10de02280150416083409885a9063a10dc2df84ff213d375e1f88cf520d535962e4845699d71f9c41a454387020fac1ef41eb8fd2157c2a4416382c63c1c076807f03d635942a18dd7051200dc04b87191eda43f467580771c7e05c48878e9c8a87150c7b65103a1fa01da878c195007242ba2a1cceb1c7e443c74e8543050a434a86dc0f5097602a2869c05308b9150e15480ed02e2150c867c1e1007609b48b4807699d7018c076819519d60aa40448173020e00e403b87090e161c3c8d288010e5a1d3c0bf8131039213f4801c55f2005431e02081e12117025c894826ca0bb022414381e10dd9058e03f81631eda0eac6eb854301ce0a240df8ceb01120784818d06d0dd93ce63d383f082c7058c03f8f391ed93e9e20f841d0d253e3e14280a49e730cdc0d683530e863a7471f825f1aca03ac0b78039163301dc851905682c73db40f58d6500fe0ff40b18f39152301548da434387fa03c4137c1ad03a1058e154803b050e078413687650ea2082c18d81358d960dfa03fc07f04de04d47738f7f1f4e07941598383066e2a4209ac16304de01fc09a83431f1e2c647c34f3d8ffe163a58ccddb1e1a0fb477287311e7a0cdc58c8d6d104e41747538e49021e01648184b199bb63c341f691370e630aac394c0e700820a34863413580fe09bc1a18ee502c6376c3948f8f066e1cc409a8d6c8f3b03fc2774135806e039c0cf80870556019c09a8757213a1c5c89184bf013212bc07f84ef09e216647cb84cb0cde3e623aec4b30faa20ea09ac1ab033e0aac19b82270456003c0f481e703be04d472485d5821e059209ac03701ce021c67782ab00ce175489e87250e2e1cb43d990fd013205f40bf807b20e20bf4833911d026a13f421c85148bab173401b80e719de12fc3ae87090e164694396817d02fe41c442982fd223a04d427e86fb0baa433a3aed0d300f51cc63ae80e70556077c1468227215a1dc416f83eb205d1ca67c783651d4e0cdc07382ab033e021c08587291ada00dc8788067044e1d6c84e903d0e22448c0af84bf00f60054231840921151ca615582530e523cf21a1c26f03ca0aac0b1807f066e0d0c6e2828904da1d94880905886870794155879d04e209b41c182891be5058e137807f066e2c64398826f00fe058c7728f8f1ada0d0c78683ed20ba392419b80531f1e0aac7c390db044e43c60ef90e584aa3cf286dd0ad0ee244ac142845d81ea02921a1c2ab01d60d0c0d58f8f033e021c19b87431c92041c22e81df1e7a09547c350d3897e173423290cf88fa3e5222ec1ab0e86392401c80eb0556019c1138757213a1c4489184bf00f61bbc204845d211741047ca474380a6471a1a1c0f11f1e067c043833706ca3a9c08590a502de39240298b5d238e3e5c06d8743005e0c5c1b786bb23863e54263916082c709bc155873100ce01fc19b808903ca0d0c0b18d7f19f23bc479280eb104e06540b390591d86397c3ab909d21be448c13682871ea6043c029808d22863f6c2638fd51f6e043c0368357069e0cc40a1851f0d2607c421280329ef709c486f879682c70794155833720b21d5c86f827104da0e0c1428d471db6058c4138e151ce2043c845816486870794155833701e23dec82c875721be0d0c1364f7b866e03c40f282ab20b21d5c86f827104da0e0c14282871dbe01540524f73820e217a398c26f00fe0cdc3988b199f4e3b9c7bf82b307060794548c2710f3b1d941b6d101044d0d961b2868b06d91cc658c826f055601fc19b81e520b21d5c86f827104da0a1c8698383152109be03f83371dc63dcc7ae8f6307060acc0cf87311bae0a2413787650ece42f4858879b0786424c1f583ed1e0e07543ce8e9d035643da3cec10b02be060c2b485971ef51cc67718f73033e3d7415983831ec601fc19b81eb1aca1cc478383ed077a1e5c86f80f50f391cc677187311d3a06ac0cf838301e20acc0e8879d07d61d9c3cd83bc90af069c42b46f583421bd2003c08b000d1bb615486eca18f021486350cd810a457a85cc085232d28060428a00a12f019c84b50b380ce))) (q (q (ReplayFast.packedGroup 6 0x100c81742ef85620794888828504da1d9485e82ef205e09647db87351d713e5e0cf819d1d853e560cf81951e493dfe071803700ed3d8e1f5840521260cdc8e591aa9ebb06ec1ef4f4380c6400c4004f159eda3c3612d807e9dcf0b040dd9190963306ec58c4ee58cc61984771c5b30c3d0276205847080ff027403f8fa0810706dc03680829d5f0594724c02f2081378619b90589bb7072404c8d858e2e1d2a03fc09d00fe3e1a6b8cfa708ad33ce01b90ae8687137c1a14cdf89b6470a20bc4170f552c66167902c8f27136c23e41638b5a187a078c72f0e3101fe04e8eed02c60794155807f051202740788cdf1632010c6bc919b1f7d01fe04e8eed013a37a40788163013a01fc09a8d790f2605cc0b88e591d7233be0db85d48fe3014c8c047eba1fe07223c9c0f50f26014c0ca91928f2733d40b38e5886871b7c8a6413581de454a04ec07f026a02747b18ee71efe378404383431e2a06540728cef1ae21e4c01b87eb1c9e443c3f88eae8fd71e4c3f54cef9bc23d8c1588f1501ca33541298f4299ab0a2c86347eb99e61faa58cc03701c6422a3f5c107006e038c0f280870562019c03b87090e1642b488386eb0e5a416486e826d04e21abc2d4828b070a443204ec13500fe058c15587eb01da02747728dc503ca0a24136876521fa2c6470a910f1ce2097c6a3803702e201da58cc0ed007e2c6204ec09d19aa376c677817302e239248878ea699df00dc677819501da0eac85780770e121c2c8d2872d0d9a1e546c28e49221e3a9c08588271fda05f26c2c107209e04bc6b6c305070d335615581e519aa00dc66f4cd599aa059c6d2910f1b7605c481882551ba111be26791ac866305c40f2806700ee1c2485a90ad10021bac41490dd097e10242379136813b027412f8d6c813b3c347718f5d1dc600d40f280ed055605b412f8d111a4a0a24863804304da35846c2914b0662148c38e8143013a00bc25784529e1b3c347718f5d84be344469e803f221e3492786c1e50556019c12f810b010e03b468882891bae09b2771c1e50556337c12f8d1099bf03b458cc28921151fae0b1813500fe1fac7728dc51db607940d690491a8e03fc88247eb80fe03c4786834387fa06b487b41639dc6058c7ae413580fe097c09a8f631dce3dfc6b883431e2a03d43c980e9032a021c15881e500ce02341d58b1900ee1c2438591a5215a441c400872d20b2437413884bf06121abc66f8eaf069201b40db910f0f0e037c72787eb059e041c0988fb10dd605fc27f84cb0a91337e04387f182161fc258cc0f5056207940338035007a3eac25d80a9050a09b440f876521be173487e913d202a456c2328fae8fe30ac40f2806700ee1c2485688010dd6471486e479382e605c4727910f1d5d1d0e0ac903d0ded1bb626784ee826b097c03f81351eba3b946b682ab010e03ac3768e49221e3a9c0ce810b0e863c34872817100ce077c8ac803b10c61c2438586ef097e42d4856840902b2465423685cd23863e523a1c1ad0e851bb60758ee5010e0aac03383ab020e00e43768f0d032a05cc8e487090e161c3c8d288010e5a1d3c827817f025e04c40e48305070e13f42af87930fe21522376c0f500723b9407580870556019c04681ad07fa1bb4753819d02de2c648e483370e12200466f8f9909963e5c673c59903ad337e25f82cf01be0f9c03886df1f2a131c7cb46ed835a435209ac0f522fe0794154825f00fe0eac8af80ed026a337c6a386ed1c2a014c8878e7102e2209c0cb833d1fbe0a1405484bb1de600f403b8709220e46fc138413581ea457c076917f00fe04d4673910f238e05c436590f3050e465a879c1e5055209b440f90f30eca173433387510c0a16f412a8e93007608328e3c053032a03d48c9cf8f1fbf03b407a81e500ce0aa4044826d103e43cc3b290df0b9a199c87e913d00ee456c25f803d08ca13c425d847d1fbd339e8c98ce6a37f0e248dbd0f910a546d68b58708a35b106482051a180621152376c1e5055205cc8e490310e123b7c88380550dd9465e12a8e9299cf0954673519382e605c486b8e08a2bf01fc078915f1db545fe0b18ee2a2fb14b40af515d900242a28a6c2cf0cc518ae016821e826b03d409a440f87d20e741f3413580fe058c078813504be014c076819503ca019c1548089229a443c69e810b0c56103c6b0462b897e079403382a901120a1c40f826d21e617343b286670c56363416786630dbe362c2638d87202a36148e1804908121bca8a6d12322961bb2835c5630abe05648a6817e9baf06543b390df21621d3c89e817f039212fc2a0855f0b1a362c0dd858299cb0cdc1a98e9d1a7904d60f282a9026a339413682871bae34940b690d71a7938d68ae83de9baf094c71a816d21ae3a4a672c1e505521d948808227066e097c692816d22ca34f221bc1f3063d04d612f8ccd1a4a041c21b906a81e3058c0f2808900fe0eac6eb80eb01e2339407f8134a2e303ac1448037012d45b603b80371bd145ae0f290ad220e45a61138271066e458e1c083dea26f17348e18df6826b375c0788134a20b03ac15480890512441209ac07f035a058c8af81d101d60794044913681e303c478f80f501e201fc0b18dd722c645a4712805303ca0aa409a833720b21d5c86f86ed9f1e09b209ac05301d6079404480a5050a1bb41f583a70269) (ReplayFast.packedGroup 6 0xcc4234c25b1e3d0cc60d683ff22a10bbe7d38452815f04340f580af01663c5403f825b1cb2041c01c8fb703ca019c1c182710eca43f488086f300fa437420484610b9a11ec7e241eb80fe07ac0868f1500fe0cc4177825d1af2443c69e810b05820fec0f280b1016633948b0838107be0f8406d81bb0d9e362c23590bd2202056486e852d0b9a11f46c342ef84ba34946bc80e1016602c405784691aaa041c0f2916107020b0403383fb21ae093469e8d6105de011419b83df07c2036c0dd86cf1b1611ac85e86f302b2102429690411b0d11ae05a80b301c21d94410826d050a0bfc33386730c7511a60d683ff03a10cc62348f15021a02cc03f846b03ca35fc1c182710eca4404198810f200511ae12c8fb703ca02cc1c1885f04e2040c3b2910120b20cdc3b191a688d33c547d58f1503ca01fc12c8d7f1ee63492198c1e51afe34f41c1873520e609c214fc64b0dc104360868f0d1f0d05de0ef91592142089a086cf1500fe043414f81770662371401b82b103ca01dc384910708d10cc60bb8eed01e60b0415883fb049a3b7c8ac83310e12064c8b5433185820ac40448067219e4564142870905fe20048b58dd703763bda0bbc331034206540c982c105620794044806708d611dc6e58f31006e01dc38490ad220e416486e8271066e17341c0817707d21bac36f84091e66174c66f8f2c88ef11ac12d833103260b0415883ff08ed11ae12d833108d62a4404681a1032a3334798806d1dcd11ae0ca819305820ac48ac870922d60ffc78f433188d6141419883ab05a237a478f8cf319ea4022282c46b06620b0415883ff035a11de8b5870922d90cc60f282b10a0a09c41c082c107f63e8423b824d03ca0ac4282826d0662022403386850e121c3c400916b0e9e06ec77f8e930dea3d62198c2b1011200ec1458dbb1b96042c1984685a2b201dc01b8dd088ef3e841fd82c1056206b48b583df049a1c2419b91591d3a3a4a235c46b05621a1438481e5220e09b4142825b1e3e37cc72c8cf508ed37ce07990b699f301b40db80de8deb0724085906a8d0b456412d82511e9511ae16082b107fe06b48da915904b62a4214fc29f082e01fa234c26d05163b7c1268eec882f096c776429f821a3c5403f829f01e603f420b8df3056233547a9824d1f6d105e7ca82b103ca0e0c2828270870b06ac20281d0853f043478a82b103ca0224033807f08d2052420b819f1f2a0a7c6f9803700ee1c2438590ad220e1c5c396905904e209b419b81770516472c04c86eb1ea6397c25784090262144c21a8fcf00ba172422c429f833e33e47ca82b103ca0224033829f222a397c083803900ee1c2438590ad220e1bac396905921ba09c42d486af070a04c427f868503f20d2220bc07f1e2a043423482b103ca0224033846b0a0a09c41c1838519f237cc01b80770e121c2c38790ad10021c5c396874f20b2437425f83370d5e105c72f91cb1e4a02640e484af0b1a19d42794417a34a105a282c2b10112019c3b290df21fa440489e807722b6437425f803d006e11942e68df50b0a37da235c07f1e2a043423486f505620a7c2358f2519f211dc85b8e5e88ef0ac40f2808900ce041c01c80770e121c3c8d286eb0e9e05fc0e485051e8511ae03682b103ca022403391151cbe041c01c80770e1242b440086eb21ba12fc204846b08ee3f5237ac2b103ca0224033838304e21d9486f912521fa440489e915900ee456c86e84bf007a11942e68f550b0a3d5a20bc1070dd605fc04c81310b5211ac2828435082d11a615881e508d23b0c1c182710eca43f48ac80771d2600dc37a446985623e5c852833f1f6e042c234824d1ea511a615890a5067e079404480670076456438490b5215a2004375815921ba12fc20484690b9a470c7ea46f5a24a36ea14fc285053e433c7a9410d9e2a01fc08686f503d53be632986e09baf132c3398ef88deb040437a4d8d87f60f7a37ac25d0dea34f486b8d788e7f199c31c46f59af20ac437a8d1119aa09346b046f587f6042c0ce82c10562079404480670e7e35548b083811bae09b414282ff19ca0f7c0dd8d8b0dea132c3398d8c8e7f067416081ad0e7e06b404682c1097e037c00b82a101493ec685a90a89f4306dc16083fb06a60f7a6f0c6430c3933360ca819d1d091cfe15881e50112019c39291232202452c8b4410d80fe040403f810d03d707ac6a342ef80ce20f439c909d20b107ae12c8eec821b3c5415881e50112019c03f82ef1bc23e547d08ccd1afe35541c1885f0e7e09c408681c90ece437c858913d10a607ac0c04fa18562335412782591e95378615881e51bc235fc1c18f73229e09c46928d3d0eca3ec48e54de18562335487182b103ca0e0c42f827102061d948808fa11bc2461a7d0c25923564162177cf1505620794044806700fe0bbc7ca8fa11afe34446aa8383229e023439f82711a7a07243b390df00da1634858913d030212fc2a0855f1b1606e482280df1b0e0b0c2648d8c9f433c5403f8fa1056207941c1885f229e09c4081876522023efc801d0591fbf0cdc3b14fbf84b23ae2177cf150562079403f82ef1afe0e0c42f914f04e2041c69e87671a4a06ac3cd8f6303a13ec68808de09f573edc0f2885f020e39627d0c2591f6d3e66036919c85df3c5415881e500fe0bbc6f9838304e21d9485e87351b76)) (q (ReplayFast.packedGroup 6 0x210a1bcc379074a22428afc4570979454e2e0915190121e0273cc30306410de61bc889a912b131431e87f522450de6200837906fa22ec34a90d50126024444b88951cf209a44588163115a081c88e4e7990ee009c00c813d012239e48a98dfe9cf321dc06180190122454473c915382a622928a8c16d02e6408c699511d83e644728a7c8430efa44728a5c093011e15dc2ab45498916152289bc4fd0a2d443e049808f221d449643b88950256228a834c6b120d1446619091158f061f82887c5070ab1176e2ed8692a21b20e43818668a21320743c85105907220242df50ff903a183287ac7070c1920c64188838a1e7024c0488de0a1d316842e05063a0c6219a872c3050efd438e1d6906ca1ab009c066816a9d0b3a1483850cf8e021452864c59d2001431e34d86fea18709a442990f9070d07ee0fd81fd0d2542fe260841108ea45ec24950bb80ce077c37550a9898a10442e98474a143042c7cb508b8116130c400507381ce03b4682420b83be082a054c0f3053202a2835c1b307320622824c60704f9411635386d4a07f03f4818c1ad01bd40be07e81af01bd40b626e847c852b0af414a901983de09ea236c10b033a019489e872521f61bbc880846d0459013e0279022a02b16842e1500380ba35c2362c69510aa1b127f2c2d920113f7e38188489fbb0aac1578e409fb715142464fd580b2050a7e7d1030e313efe89c80969f57024416380de9f4304140858d909f2f019485d4f9580ba00ca7c8c40d08163eba7c3c2a905be430c8994f7b85520784143826c9ee7431417044d58362045c0b5442189aa10827b1c197217e05727acc1b307320b1c1ef4f578732402a7aac2690c4e3e427a9cff50da53d2e2cf85c09e87203c40147ff8ffe21aa0a3c111031105060a3801b02813cce31386d49e631a6c42944218842470a792c5bf100e206a22dc7010a351146228801f08b53c5641c87030cd93c361818eff8f060c7a77bc7d9100a16fc33f85149deb141c2924ef387620e2a148c08501120a42778c44b0a49183e41c881d0c1d3bb618583349dbf112c2e54edb8d3e3b4e34a86c29d8716b430c4e9d8936154a749c7d90aca1fec2c74e85a0ce145a738c2c707c9397e2d885af0065385628385529bef1a242a94df58c9a037a148c2d905210e5e1cb8dd7823a06226e8c2770c350e3634d8853060a43e41c64dcb8d461b0a3f7c7d30fdd3716182838c9b7707bc13e4d8b8d2e20e26c3c4d109d6037a6c2c4d90cbd3586163839922311eee03387bb0f6e4274688c72500164652666c08b098a2002548c545000d215e2ec87ab902a1eaa419c057014d0f0e1c183c28ecf11cc8c2807a8e6b06bc07f918e8e3b0194296883f207e057a37ac5b30c3118ee15683ed224646cc1de45eb807a1204239918500f115ae2b58d5501c6372a2b5c0e901ca3442282c04b014d11de161867309a6197a234c0210315105e0d881170311101633882fe8807025c6c281c8870b0474186818886af0444137c1a90311043615881e5211502be0c4818d023e154a03fc07f015e0432114c0dd09e102be057807f0452038428280e901c611a4666826f066237a2137cccd10ae06ac20190f484533c541588067011202bc282826f04523b6c0b981711dda3854738810f221e450c7788ef703320d5c77a84c70c750d5e3b184771fd508a61378505015e01fc202822919de2a421a7c1b702c908a603f80af1e2a141413784050562019c0448f950452105c06d81bd021e15ac7db8fdb0c76132c2638fdd1faa1d8c23e8feb06ae0d3c2f583848ad7101420b80db037a043c7ca8fdf0ad5105e2ea84168ad70ac40f2838304e21d943b391010f3608b41e185cd0d9e15ac3399018882f3e5408082b103ca019c20b838303d609c425f914b0e3a1bd40b88ed30996131c76a8ecd058619cc419808d09e236ec257803701311bd61c182b103ca019c0448e850e6a3cc2114c26f1f2a01fc0578f150a0a10146b081b9082e08a40b881b90de935fe2dc90e89ac317542688f950562079420b838304e21d9c8588595030233d62a0858299cb13442c4422983ca0ac41c182710ece1e6c742810b067e08a41e185410b2a4322548c46902e21bd612d8eb88c77448c84e90028c6f173423e45ed8bd617b434944179e4a05c4761440584b639640b98f1e84df01fc20b807f01fa141478a80af15221014137807f015e3c542828a91080a096c42f8193035606bc7db82b103ca019c044838323563f2c37a8eb88ad70ac40f280670706067c0f582710eca1d9c88090b10f3608b40c083c30ad618dc7f24405856207941ff84050c763eda548cccd10ae06ac5484ccd880a46e237ac10b0de9215e42b8eb89523100c42fc0fd03a1215e0b78e588a0b01fc282825b1af1208616082fe8e6b042c19f86f590ae08a2342c6b90dc118ee1c18f7b1ec5141612e807e88ef0d3c1ab846b884a0e16211869283d702241598383221102be03f80af021b096c7c340af821a02c405980e11e2a01fc0f580e901c602bc76d8dc5070a0cc470a4385811a00e41c282c107fe06b4419916b1dea1c2403e84811de619d425d859b09d90e16778846b1ce20e14776446b867e041482c873702ad02be08681eb01c601fc057825b1bd102be057810d03d603a403f846906630a8488a40af821a07ac03f80af01d2) (q (ReplayFast.packedGroup 6 0x3f820f4c0e911c201bc03692090a6e148c43f886f11163b2467e8fc11eea119c23186a30a521b0442081e703d20aac693c25b1f592386010801711c2238e291813e91c301b42ca859b1d9205c479448dd8b2a3f023b9c0d7018a1dca467c5ff09e9104e03884131cce165446748d58976029a467ce250826035c06284f50bfe17e446e88e123ee238c35086c1109221043e187e3090610b421e88cf0a4a13e483e88d48827104c2408e251a4e035c062806f09ea47bc2b58e5d1c76174c2fc88e09a4f104c240859500da382c731859b1c4e47fc6938e2981ae0314012801709e211542f8887a9a4f03a425784bb2456369a20ad0a31051104e0358d270b2a48821a2c06b00de346c155825b1a3907a60cb909683cf07a40f386fa867b174c15c87250f6e11d40088415082643ec1a2833d0d821bec4204e258b1a488270dc021002e0e8c09e4e118d8e222a425c6c7090e1f144254e0f810e40a2706c021002e1c8a704c7c90ead230615b91728ee717e427a456b81ae031427784af09ea19d433391ef00de15ac71e8e651c9a13244608e091cc212dc1ce8da1010a076c3b9828d04aa38ca704c06f1c7a174c15c84c901ae031427784af09ea199c06a802308224754303860923ce391a460c06f1c7a39942e982b9099212bc33380d500462304730841123aa181c30482831c8d23060378e3d0cea39340758e65057212bc33380d5004612dc6d080851c1a09ec723828921ba449c412456b895e19d433384b5097638244608e0f1b4a39a404284c90ad5383e704808b098215ae70692010ad5383606980c500c2008414283a50312075c3b98e1d1b3639447088037057240a23b9c06d00c203ac155908f05c21dcc38b88251b26065c6c748c181a60314037806d00c2008471c8dfd1c7e365c0758fdd098200dc4608285074a28040c481d7033a065c76b48c180de390471f80d5004609ec30e8e37051218244604e0981a60314037806d00c20e841ce81d70ad6386471c8dfd1c7e365c07481971fba022c2608037140240a41448e0f072638da2b5c06d00c215ac7068e511c5239a46d480eb055605c40cb808b098237fe01b908c8ad701b40358061099237fc2b58e251c12393c6d28171032e021401b92369bff174c15c84c901aa01b40308023011610448ea86070c1209f46ff8d991c86386c01b80e302e2065c91bc07721fa476291aceb5246705c478d4fc5895e01c4037806d00c2120401e8f6b1d6e3c7415c80e9032e01dc384870b199a1c5c7e284b70132379a6b2c025002e3592918c0d30042005c0a3839f028948be1558f8f05c148b601c8098a45700dc7e78098a4530e840c44879911621fc35186c710862104197877d0fc621e419086830a61489e038806d1d0605bc7115225893618627b1c33f056e3d8a911c3fd03b148868fb853ea43f077c8f5521d8822123290dc19d214111a60698468a433035406983f507cd485e34a885590aa1b1a8b0d1610d8d485610385c481e302640788130a4270ae41558d7d0ce235ba3b3c01300061d9a908c59f0b7d482e036806b2415052e0a7814b0de1483e8ac8709044a20022f5c40b0bd541563149054a417481c9058d1f00da01ac906c16d1a6d482e036920700d6353a904c021002e04fa903d20702e205cc70152079c3e05bc73e5205845a1cdc0af520382e23c82900c0d3018a074a8ffc16f02e2389a8fec06d00d634fc6ab816d1a4d3cf636b8f3d10d547ee1f787a710d947e6038806d00d63adc6bb81711e3921ee443887b08ce21fa8fbc0d7018a180c27a51f58d5a167c80051f38d5a33ac83e51f18b1e1f8c3fc51ef81ae03148c351ed825641fa0aed0a302b947ae1559096800b00148ca47db8fb60fc28f4c28323cf0e8413e51e5836205928f1c1df23c30ae48ca51dfa076470a8eec4dd238545de1659176a3b7106c25247658d721b8a136c6f30eca09b28ecc2af01ce1c928ebc54f07c5475624786390fea1f3a8e9c5450305459e0d382bb22cd47460ce810b02bd473e2148692a02f154480b51cd856208b216dc5d3011618240f29097232a207c3af82db0f3e18e28e5c44f00b2172a8e3c4d90c2210a425349e793ce241c0958a42a19701b486551c5908620142df51bf8c9246e635b86e0a36b1a0419151ab887a44762d085bea1ab1ae41e686e49ff710ec2df4f25887a3bda77fc49b09793b8e2cf85bf09661f5440548cb8c4e1684792860a9163015c05648ad8126024477148a99f8635f42408fc8914b1a6c88e48a39ac63da42408f6a91433d6c7b686091ee1226e403882e912f16842e08eff101922468408ffb1e950de644d88971152232c448837921aa229445088b104d2024443b81531d4522864528093005600640488163115a14dc45188771142115c0a9843d1d69232e46588ba9153232c45488ba8e0b1adc38251a78d3a46761d586e2a32f1a6418483bb2185464e1468dd8915322a4452515f8b3e1a5c8004cf3832a33ca454c0d1019a457c2c1889706f243548c988a90aba229a8c9c87702a63aea8c3c66f09e9457e887918701260234015801922be034406185fd09e9461e06880c309dd372e83c85908e031c0483f48cb8d2a1b146e588ca9dbb37041458edca2ff3fd436a517b812602440b1808d005600648af516d887e16fa8b5c83522d31f7c28a5161a18e) (ReplayFast.packedGroup 6 0x26216dc03f026107a6397874083cf0e440c440f1807e0394078415d80d601c46bb86cb090a1f0c42486c7116d052e3468524809301248de80d70092031427a84ef03ce05740f4807100de01b403580611aee358c69b8d75098e0694296840b23de19d490988a91ade174c23a87bd117e343425b8d7919fa0b6c14e8d688093079c0ae81e900e201ac295834508da21e4035814b00d6166c024825b1a990126035806d0b3634b42968d170a52131c15582550e46104c8398048917f021415580e70e5511b61a281e700d6166c6a743458a5616340f3815d03d201c4035819b068a347c6bb8d75098e102c23688bf0e46343245fc71f01ae03140358061010a0394021872b242613c4257809888db01ac0388d7700da34dc29684c701ae03543de87f708ea15c42e685d30d9e11b46be434583ce01c4035834510f3383469147239cc233f21a2c1e902ba079c1a2852a88db19bc331434580da01ac1a28e0d1a250d1612a852d098e066c2c680c5002e11b412d80a7096e1c8c706819b00d6018468c83451a3a3494076808b1d92423a391c0c5002e3e3a236c46d04b601ac7068d1c88db01ac07682ab082601240a5ce0d1a410126069806b00c2008420588bf07420e9c6db81891a3233fc68a81df00920214236814b2141104e0358413073e36dc68c828d19fd14ae0f3806f00d6008400b8d630e46346a0f3c52b007a079c0f4807100da23642c6859b11c203a40cd8d2910f23ada6dbc021002e04f2694c58d1c1a01c40368e0719bb03a443c48e180e2008400b8e230e463c7246cc8d9237a079c03892011e39236606b80c509de14ac0f38071037e46f48fc91ef1f8a3f22443c33f104d21e60b887eb8fd601da3b9c70900ed15ae146809a8a5701c40ae81e71f7a46f40ae81e700e201b4763859b1e4e05c47de84830d960cf63e1888b10921b1a0f3c15d00da12040f3833d0a5634a475a452b867a079c240815d00da166c7068e0502e2388219ec1e7090205748de806d1d6a480491941e783d20574240833d03ce149e296887e83cf131c06b80c500de01b475a8cdd1d321b2c437888b0ad613d444486c70b3621244208e810e0603a40cd887b0b9a21fc295852703ce47ac336456b80da01bc74c84e50cde3b2c2e98773110d0cf606b80c5067a21ec2fc84f0867b07a40ae84810ad621e4365853f098e035c062806f00da01d419e8e9909e219bc2cd8e1b1c163b2c740832f1b6e0ae42e9819b11c20dfa439c33721650cf603a88790d9614fc24081e9098e05740d2852d02e221cc46c869501ae0314037806109e219bc2cd8f03067a3caa43cc48102ba035c062806d1d6a21e42778d2982e2233e2cd8f1a8ad701b4702852d0ad521e6240815d03d2035c062806f00da3ad47b484f11cc619d47ce456b898e035c062806f00da018472a8e051c7a15ac27881a50b3619d47058e211c9a36840b8808500010576012801702ba115406b80c50bfe13c20aec8cf02ba148c43c452980da01ac0cd81a51a5905760f48529119e34a46fc852d085a1b2c0ae84870f86212436388d882bb233c0f485291a5237e429681a5098e096c0ae84bb00de01846cb8d9b096a166c6d28d93011605c4000415d898e12bc6fc81a504b614b40378061010a038c25a859b04aa37f471c8e1d1c5e37ec0b89159241e05726fec0e3006e021403780611bfa05c400080771c561c2c1468717013537f603780611c32119470b4dfb80c238747278e2f02e220fc8c291589bf312bc03684bb0b36363c6fc819b1bf6096c7004dfb80da01ac68980e3006e01bc6fe806108ca09546fd4d2980d614a4467842d03d201b4694852d0ad6344a694c1e90a52233c216856b00d6131c0368d131dae12d425d81a51a4a33fc06b80c509ea01ac0378d1b00c247bc33a8d291a3a42a43db91d89daf02140458cff09723492764c06b00de346c0ef834500da344c0d280610e561fdc2b890970d9e199c06b80d500d6173431486631a51399e0ef82269ccb18a42eb4d658c520edc82245299cca14a4038806b0b3601b46918d651c0d3996294807100da381c0358d232402359643a81711c45233e06b80c500e2009400b8e6708a6115c25784bb1aca379c467806b00e235dc071859b23f248aa6b2c025002e399c22984b500d607a42ad806d1aca347c69b8d790a5a48c46a285571cc935966b28e672411359601280171cce114c25d84af03d2035c062806f00da01847018e3b1b3a0694296803701c6359471884651c9619d427a859b241621fa733c1e900e201b42918e571c0614b47338e1f1cd3166c9004e6780da380c0358d1f02e221fa732c54511a5398e2638061034a14b4439800181d60aac4008f970e12000403b4e618042005c1d3813c9ca3174c8f14e4183ca425a71fc207064a38de8a885c49c4f0ac486e4dd581d601c40378f371baa00ec1468fcf104938961318fec9c17031400b80a688cb0aac0ef828d08c933f6062801701491196500809b08ca1c648809194882703540358023050a09ec2098d07050e3422471c7c3090d104e144828d1ab107a6910841300d607a42ca8e0d1af5238619b8085216521e6365853c83d3488420981e90902482429b807100da16542cd8fc71d9e3cbc0b8887883d34884209859503d214a42cd8f288a53148c90441e980e2008400b81e911c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b46d68e890a563a3205dc0d7018a13d4333806d1cd203540378e811d3203a40b9825b23de3aac76582ab2392174c3848711215a1de486e91e310b63a9474787fd1d7d005e012813300ea012400b85950b360354069806f00da0cf405d80b103ce05cc0ca8199033639cc7628e9f04aa0e441fa83df1d2a0cdc0bb41e780da034c0108e870342069c73581e71cfd0cf624080390b2a166c036806f00c20cf47408e771d0e082c12d84c71b5639ec04280e3055644f438b825508da39d219ec17301d200e42c687ea802f16542cd806d00d6009403a80491a7e14a400b8753067a340200bc4c700da01ac06280170416029c3918d3b095e12dc695840b1a7a041c2a2848d215605fa19ec06d00d6009403a81330b36165469f8529098e34b4024803f01ca0c6e035806d00de34c4030825b1a6a0aac89e871708da0954697422381aa01b40358023011202140438d331a0234ac14e839304f500967349221009200940b7886f00ea120419e813300de01842c6859506da03a427b8f7504460c6a27bc049004a05bc293807486db01bc0308f291e060694263852d04b600047884025867a0124082813300ea048c1b6816d237a1b2c29e85250a0e035c03580250b3616546ab825b0a5a353446984691a8615146aa84a5096e3414839857086db04cc1b686cb11150db619e80750092048c038806f0d7e21fc43d853d0a5a14bc29286c10d121a3442488410bde1c0c7fa86230da62234324866911110cf60998049085a1b2c19e816d1116212c19e80e9009200e409986cb02da222c437842d020a01d4030887f10f6117c29786c11086201403b85f50e12220c37585a50b7d0cf609986cb009201d4734836d085a13dc19e848689ef012403a81331cd20db4037820b04b613dc43f85951c5214b42578f091e2e3734075870c89ef012403a81331cd20db4365859309ee384228ac4fd0a29164e2c9888086db041409180d7018a01bc035806102de352c105825b1a0a353401f90730ae213bc257836c8ae301ac0378d4b05560214030858d0b2a47f40d284c70a5a22fc87d87f7066e0cfc2b88d510d9e4862438c03f1bb511963ab822686db21c40ef82ab0ad6119438c814f06d9233e83c859290f3165467a48758aa2062a438c2551a911ff61c78ff28f8f065c0768f968ea7021c042808901a601ac01087531a0634241c981888ea7021c04580c500d6005c39180a7096e351a3a8c3371eb11c368e4870b0e2e48b218dc197020a3ec41708d268447065c074810523920aac38490fd216a42b4414846708c63442106c5110d25076e1d080a4826704cc02481231cd2482a099d22100d601b40998d3700ea21fc29685951af504ce09980eb01c601d424081db1f3a082c6ee41db826603a407180750902035c062867509e213d40ed84bb119d076e2cd8dc682bb1d4c1064133809200e403b815d04461c2c38b87090f8e012401c807501ae0354062806f00da008c10581331d2e36d42cd84ef09ea47bc25784b50cce19d475e809b1d723aa426485d3055e18e430482850c0e09f475141338e161cb406b80c50b3613bc27a86750092041401c806f00d6005c01191f70a72144c22581330636076c1d2821f04c110c67e68fcb0c123e22111c04900da1c2c38b803901ae031421884ef110212bc25d870d0446156c8fb87fd1c211c3673e83451b6910c6387874f00da16342ca82231cfa3aec0cd81c8844701244378709216a01d408282231e420b860d2852d02b1088e02481050e1242d4385803900ea01bc0308829107a065c22f852d08c61bbc7b782231001057638490b500ea1204024806d1d6a04140ae859b11ba3c6c296882882bb01d4240806f1ed21c443bc87090f8e42b406b80d5018a01c4035802309ea47bc333867511523e7426485d3055e0b8486e8639050a41247c140758092035c06980c500e201bc036815d086201d47b58eb702de166c27a91ef0cce19d47e48f9f055e03ac8e487110ef20b8c1f581d68417031400b88d480eb01240ae843104b601c403686cb04aa21d40b780751d5a3a44105870d1b71082e036807100de05bc74d8039051a077c155872908da0fac38c87512202082c113831b066e0dfa386c0d3018a005c386446d851a025a1f9c2d907e510c6038846d1e3a10c412d8f1288630124038846d1e3a0574038806d1d060414091922700de3c148e487090e161cb438b80eb007204c428988791e4e10e421880991b92095477e90bb011621c425b8f2c90f301c4012801708a612bc25d80991b911f0e0cb8cdc8e47034c0628021002e48a4052446d81a601c4036802108da065c0ca81991cde079c760452b868a44e48e4446d81ae031423684ef095e13d40ae804902e601c4037852b0cea1c8c7b58f6104aa3752391c6750cce05cc074803901aa034c038806d00c201dc384870b0e2242d48d287170ef20d146dc8ddf107a216c15582e3066e37c41f583df07220e048278dc28a57035c062846d09ea13bc0ae804902e603a401c8017097612dc03b87090e221de48c086750cce03a401c807100de0184337852b0e463ddc7bc82af19991c8e07480c5002e48ba295c0711f5e022c038806f00da3d847568fa91e8204147c890ba88db0574024817301d200e42368485a2061d32236c58d02ba01240b980e90391104e01f834581ca) (ReplayFast.packedGroup 6 0x36e22e2c43f0a2a34ec2e24e7f887e39fa7c7c12b22313a1634c8e84960b2c142ac4f798e061e927bbc0db09dd3dd6311855b1c353dce08d87629ea70b647a94f618d6e1b8a7a9c83120123d0631183ab20c93a967528fe889531334254483185b220c2749ce9320a53ce62ad83ab11193cde281855d20b5388e0958e229e5b203c41542d785ae0b4c3934f2b81961622794c4d7094d3c9e21c90529e2f188c3704f138ab61b92788c5d323d53c3606180d109e93c2627d8e2a8d433b4c34f86a50d422dc2783c16506c93c1626b84d91c353c0e2d386250c192c1626b858895f72bec582855d16012bee2b2856115f53bf6181877e9b5736ac25e4ee3897a03d427a4ed7857a09f2765c0dd0b053b2620d84a68da721843694ec78aca1aa482a4d439f963f042588dea8d0713e43418d429d8b47ec36a4eb98ad21b4a6a1cd430a4919f6313860b0cfa1b5275ac6230cd53ab616c866a8fdb119c44047e58fda1f9482d4eab883612aa754c8530d4e18a42b28f529d4b1f943f6439b86ba0e6a751c2eb04c131962b08c648eff1a6c3bf4e058d2e381274fc3b722353a6e90b8a789d33119c0a98eb69d2b141c748c05d1d1f01642924dfd8d3637f2744c3b72011381e3198e0721324112743c3130d6a1a4a73fce7f22393a0e21e91ab1cff45a44054c6b89fa13ec6354e778256145a73ac05d08ad39ce27e8e2a9cdf10fc77b4e6b8ad231b26fdc2371bf510de34d84368a37446428d4df19be2202a1bac6b506ea0d9a0c2c18507b21554734c6890dc9399618186af0df5398e2d386331a0139868a883249ca308d41b24e4f8d760daa696c4fb1a5a39e271ec0d903a138e640391aa9c571a648674e29825623ea711d11923d90bee17d918c9c371acc3704e19840e167c8a98e0c9c2f1a6c1038db89c23081c706c303063d382e21391ce9c0f169c319860a9c0b16848824dfd9e1a1b326fdc6bb0b2537e634485549be31f7c28d4ddf8aca401a6eac4290b75373626684a69b930f5c35c86e49b8b10fc8294dc39e7221b26dec3b721dd36e62d090ea9b6f19bc3704db5899a13d26d7c6a90ad243ba6d5c4cd09591b060498033027a1b026bcc0db07cd31962b28c649aab0dcc1b24d51822204f26a5c1b307c9352618291f49a8f00bc00f81429a87048c1904d418d560edc36a4d3d8d36439228cc5191a771f7c4054d3189b20b246984d338d6e17ba698c283006212b2697c1b1022e062a696d1150a2d34ae2fa8a7c9a531f7c28c4d278b3e4412692c82d0cd1348e3658d4e9a3715a468d4d218d4e18a43694d199a32316a68dc4671fc534663148c549a2f189c3198c169a2b189c3198c569a2704ac4884d11a0561a4a637c56918dd341609588f89a07189462c4d0188ce175a67ec5a70d5a1bea66ec3b11739333621e9052867b0cf460e47018d321c0260dcff511b9087610e85ca91c3394c72e86d11cb52376314904491b306a406f48d5842e172a469c78f1fd907ce0f98324913f001c44f48bf88ce28b244ac1f5058a0a0a446c6b30dc9075e0d481d6911744bc36a460f8d2e168430748898592198223fc05d08fd100e072840283d7067c0f5488380ce4332236c0ed08d921c6072887091031a9c732487f810a476243dc43b1dc51c760d2871c87870acc1e142db820e0b6a2b5c0410ad521d60d091d290df0b0481f485b82e643c2135c2b304d52146076885a909713044284847856a211a41fc069107d03160da80c4909306d443a4841836e45da41ec11723c9209607590728ffb0edc83b47eb83763c1a3bcc0f5014d1d9e032883c8ec3038c412431b836a0c6a3a9c2c70ff91c8e30990348e230b143b0470d80aa087a383c4a9094e141c360c41b0a491a162e980048cdb021c0448dc48cbb137c16480de85233fdc1484293840e0a4a32dc6a31da5169634d87068b270c4c1b34587900e17022b8c3c70dc514be1e687648a5719b47ef86c68a531a441b5452781ea02aa27bc4d90592185432f40058ece0012234c1e523990db635686a30d52330a1a2c33d18361894610433d8c52189c60a40d5806e035218dc11f23ad088e0ef82b7044d03be077850484170134087813e83db141c2aa41e7836a051a0bec46f1f3d04ce2f191dc81af07d481040d581c63efc03b40d387ca1a141ef40c589ae15442c340bb8b6e126430c407583da08e2030c65b01ba1972024c05701490096028902280471a842cf91c50d81005e2e991e0800f005c012813300ea012406b80d3018a01bc036806b00c24804011842d0902011c6988d2d044613d4277825b23de199c2578d351a8203b415584c90ba602ec39184b71a5634f40838195000e151444a85411a7e1b3c2c340bb80d601b40378d3104b634d41558d2d01da12bc11180611a0212f4814831b1a5614a423485511a7d008e0998017240201b4035802500ea012406b80d5018a01bc0308023017634c469682231a7613bc10584af096a340469e803f098210441a28715234a1ea4246848f0a82181c2348d2b020e0654814817d05620e041418d32817700e403680d7018a01bc27a84ef1cd2199c25780bb0416079c73b8dab04b609540718e7b1cea0a341558f730ad5079e10580d7018a13bc257825b04aa47bc0f3817301d200e4037806d00ee1c2438590ad0e2e0d146d78e511b79079e0b9803900de)) (q (ReplayFast.packedGroup 6 0x186a949c80f0ef54a461ac8692a51f0f740b2528d822600ca8a9c36706d606dc8a98164a5171a5c81b41e78ab2079c2a9519d8c464672944c6232219468600e91a0a50f014c056502f89be40ba942c64f1c354a0e26f84d70de91ca61f682ad0e510b7e16f9158a503386c77390649e2f1aa478b86d68faf414c27d87d6a4ff0eec18483868a93140c2a4527d8d321a6c4934115822204542aa527b8c821bd2878c68921e12dfe5e88b7f07762cd2342c4c90d0921a6071807a90c3018432f84df0dc919f616482828cf321a440e860b0cfa19e4430486990d220e433b86d4a4f3133c23e48d1a4021b92462c1b91a6a162c1e48764917b231445e820711a10566016813c8217042c0ac52778ca209e430d527583f609ea939c1b3073202ba938c0370f851dd60fd900a85bf1dd416f4485890a072a937c2b7100149b601b8078a4d7031c06d84f09d93133476452698312499600d926487130c241c44e01836a062269ac1b902d134767008d351a3936fe04480871b7d499e3d9874a9f0f07841438f86a4cb00bc22a526382da367238fc7b10e3d29ae535890903862862825c04d209549860b48763018e497e00d9022801b003492ec013212d496e50981c3120149665108a730386244292bc41b1e514956265858e8c7f132c31f525389361562928c5770aa901d61668074a49f017410f44298d1a15542ac84291e51493626b84a4913719a444d85be8f571eac2eb456d8ada1c9a925c4f5092e12f2924c2631ad9191626686450c31491e1e58406a48b205443450ed91ba43b47a5524380ba47127dfc6971f7d41de2a28ee0a0c71aac83190768e43018c39052418072041c074817f23ee01e291fc0fb00d606ec8c7523d89821044238523b820e06540bf41fd84fe09ec0fe86189093045c424517d834a45f291cc0fb0b2a440a444c615111138060b981711c0148de2d6861aa467190c30d47c18fb21f02789c3ab1e2537462d98dd0a2371aa4831911aa4630c4c1b552039d76480c6bd522f9f76174c7da522d89121862915c305071114c627d8530a4533dac2968f6ea44f1a3c343836aa443052c2e5446d807e11b21e1c19f0785486e0b6921a9a631854698456b81ce15aa895c0e52255483e033920e9ec7019c7b1463b833218ea202c2c3080943462e990a921a208aa90dc197230148663ad870f00ee000c8ca5213810e486a22dc69908b50b9e17a82e701bd3e3e8f683051f1d414602d9051027d483635986e1059e2232905c04d2045482635b86590dc5481e02d84529beb073c900464b8c9637d224ac4950aa540be161902ea4030f441e780dea3ff036406d8660a3fb186c38885ee9d8b0ec476251fb811a024c25e4c9586d208ec1b74c819902329c2ae8c949a6b05cc0b68d34a3f31a3c3438368a3ef1ecc38551f5819a16221b6c69f06d924e61d88938a3df06ec1f251e787ca0da287fcff121fd479602d814297472e8c5e94ef384d23bca147c269051d47869038d4f241a347a8ecc48b1c0d475e14383eea32711247bec5090a493cee7be91931e7547567d98fc10da23f0a8e2c0932389474e1d88388a39f0af4161861aa39b0af413d51c984d20e1a7bbc0c71eed3e6e7cd8de3051a3d128e2c41b006546f620d91ab899a1292548c19f1521463606e827aa30304140ac4b13858e0a0a546cb131519109e21384a4a0e70dac1a783669f073e0c6b484811f0931ee063907286db0db463d517f859e19925d1cba3075a2dd28bbc3b107e145ce7948558a2d31aec87fd1150d25433e86790fe96370ec458d515386d6454608d8692a25f032406383e496272b6c1348b12a24f187c323827aa2330c3c1888032a22b0c5488a50db80ae436a561c0c901961992560cac31582157455e5115862e00ca881c4d109dd00060338000a1ff2e041dd8b36a0fb140c2b4907ca1e31a441b34b1f87620edc58f50e5925615a44944fe3875a257a4cdcfe3133615a44c749a3934643762ae899896f31af43494b2b96f20eec59550cf876e0ec459350cd8d6a431a089c113022a1a4a5a9c69f16a5076606580db03b1431e18b836683d707940f550bb87622372855c50d094d38de18182071c6e0c7a851c28d01a931ee3538c7aa1430af413043e78192031c1f35099a0460982847c5a10c152f7e21f8bde9a0318946804af195e210ec573507985b23b125a9c6a90d562d4a6e1cdc31a8141ce065858aa0b70edc82ac86111b92f7e21e8bdea0931894335504589ce138406f503f8d2e372a7fbc4450a493c5e8908532864b1a5c103832520e11a062ad8f16864b201c17e8325063e048c3408ff70a4936e610882190065205e3d487148cd71a5c37f88531b7220b440b866b050e3f8281ac69710a920d63588303106940a621f843d17b91fbe3f784b2a04345fc4154faf911a3ebc2c147c58f8a202a803d0c710593fde21685c298d315842b28c689fe71a5c37f41f38d2e07ca7f4c6cb04c13f8e2b0856513193f862d0860c8a2b10f428a4897840e225a7efc69b040e3f7683882fd100e3f3e18f86810b813de616c8fef1ef20fba7e5c6ff075620b475aceb520c934967928d249f8b0b248324fbf9072168487f4fafa0ca137c4464fada06e40527d4c0310a2138e671c90709dfb10f473947e582563bf2243cef70f82121a2a5c5030aba1f942a54f918d2e) (ReplayFast.packedGroup 6 0x208e2f691dc8f9b0084013800101c2444a31fc1171b22067c8678d970482040c0108027005a00046d4887301c2037c26784d1099a368c6d38da50ba61b442a2925d10461f3431f884b2587181c8f48d98a4bb13446d384cd1b4a1514858817e90e736a4967887299bf497423a4873822e36440438241033e433c6cb80672586448c3fa802f10e6369c66f85d308f6368a66fc6d1048218fc30392cc90e74b0c0178cdf1b4634d48678d970ba6045c6c880870482067c43952c38992131496152cf80024b3c35d8168a59b045c6c8819f219e365c120802d25994b3e2e68da9022e36440cf90cf1b2e046c08c8241005a1a4c2d992cda3d236642a7802f259713247f58da2a19f433c7be52c989a2369a95ec49307024af295ac19522f303fc6c94f7d800205a2120c2a7256a36a401691790482179411c4241a2f209046cd82ad1ef94ad69649178a3a321d46d251798042365c15c8da90002134c8bc51c18db6184c34947998dc21a1c30c4351857214b42e991d084771b3c6c98197066e03840618d9b000205c46ce83511b3e4b2c1f683c10f3243f411d92cc9fc70b0c8894fa1a13a11a2689c01f2045214606d847c8adf131c4288da2800318dc66e8d9700ce064c2b78d9f035a06cc0dd92d51b2636446d380e9010e00046d188511b3a096c2378d9b1b420aac01e908c90a3132c26192b4800315bc6cf81b31b22021c0d68d9301d206ec6d381b71b1e3e8496a8cdd1b2e064c263852d05c2000481e8d9b0e1e4564970456fa58e15bc7f18d8f0356364c07481b11b22021c0dc8da70326036c06383ed2382072c2c684f519ba365c15b80670326199c33788511b52344c3b851c18ade3f8c6c781ab1b2603a40d88d91010e06e46d38cdd1b2e0adc03381930e921d3c4009219098e17349678da28adf3f8c6c781ab1b2603a40d88d91010e06e46d38cdd1b2e0adc033819301b6333c2b78d9d0d964b646d184c710021dc412d8d9b221a21427f1c0db018e3f8c2b781711b5247046c94fe399ba365c19f82b725be3f8c6c980e9110e05dc96e52e184a2365296fc739213a33746cb833f0326230411180eb25bb36541288d9aa5b719cc27a52d5835a06dc6c981711b1d4b460fd8282a59f130c2108da4a0af03ac31b4fe3835606a46c790571b213df67f18d9e8c6f2e7c67f456fa5a6018c2b78d93035606a40d781ad1b1e36446d38d9f19ba36746cb92d104b64b3c31b456f9b3a15bc3f9c2491b2d15be06d92d302e2363c6ce86cb01d2064c03181b71b3e0aec0d88d91010e1c9c3f991230fea06e46d386d125aa18fc3038da71b22064c06d853f0a7a16340f6856f0a8a3694256841b1ef94b668d690410a7a4b5e2118524a5ab17342e9847d1b4518de15d86d1010e064c06d872b109e1e7c296863d0c6e368a969c4c9098a368c3a28da4a5a3036c063866716bd4b3e0758d9aa5930abc96452cda2b23652120c2411b394b2e15682bb1b3636a408084d322e94b261228d9aa58f366c962c25b1b3948161c18182845b068c032833f240a1c9487d9101001e08b2902c009001648128e8c22d0e6e4742899d1330395454608c9150a58736942108da2a5830fec3f5513382e205aa2a1c2a9050e0b7c2a191329b1b36346ce52bf9b3a08ec6ca52bd8c0e0a0a129c2531b294aee0cc82ad10014ae633784f6a2f30aac1588d9b22f2366295bc4d30dbe16542c452b59b4a36a42f184209f2b3e9c7ca523f850e36620b5c16b1b1d3a362638e8d1b4d409600d9024a19f0d546ce4fe386a23672720c7451b452e8e033872b212e1f4400984928a9f0224720406d80ba064c0cd8199032e06546d38d9f1b1e3644268859500da023c08b85890b06135436e854f06b607c45d14ec9896a3b22746c4c11b4a024c91f4e4d99fe094e1298d9c9c8f08ec6ce4e339b2e33761248d9c975f064c0b44ba39f4e00ca5d0c0171b452e7e12f8d9c8bc3174c20584c908e9176e2f085da853f037c268829e96ff38cc72382871c992df666e8bca96672ebc1d88b8e80472ccc5b78b7100462e8a5b8cb7f17420eb45b84b6f96de2f341d68b9e9667433c592802316472c8c59983bb16f92c8e1db83b116452c965bf83b707622c924a6c9391fc625ba49cc939129936ce8678ba29b5b36b414582871b6536b66d682891d19272647889c90256270a959d2351ae94ac62bc829e9a27132c4004bbb83660482008c01108e127a64848a45025627a249cc939127527c668989f0976b1a4c1ca861e972b03ec9054b1b876e2c6a5a5cb4b172a0eb45da4b97972e2d541d68bbaa55f0e8c0a052ad86120eb48615185889647ea717c28b051238ba84dc697213521a601b918510d14aae772861ca5533c640b88eb29ab705bc7294d0b81a2033488785370b05342634d90089a0f34246ad8d07050e342a6adc2890516356a1bcc0cf019a0de41ef51f584d23cea8c1c0930122187a6b3c52308ad356606891f4907f20fc8c188749a1334246ac828d1acd052e225814b1dbd4a9e3658e7c9c0315647008552a54b02440498162843b113c10e52a381e6029a89cc5b104263b7a3b0d1390ec14a862a8902682b704140ad529fa30a48f294ec4b701ea1334278529ba13e16fa419c4bb10654a6611c8260a52f068c8c049a3949204ac4f7499b9336268c4d350858d560eec84252958b66))) (q (q (ReplayFast.packedGroup 6 0x4c06e84791b4633746cb81eb1b1e06740818001057a0b046cc8d9f03ca0e0c19f8351108e369c3ab87b310f2060a009c4791b4633746cb85d303d6363c0818021004e000438e801301c2415c33280df1b360cfc26884cd1b3e36746d38da507f6458c41f401388f2368c2648cdd1b2e174c0f58d8f033a021c032824122461cac84e87bd0e6e09346cd8253002e33fc009800308ea054c846424d83d6363c66e8d971b3a11e46d184c9033a09040438065224642742e9824d23c6365239bc4791b4613240f58d8f033a09040438cdd1b2e174c859471d88f2368c2648cdd1b2e174c0f58d8f033a021c12083372166199623c8da303d6363c0818021004e000407080df09a213346d3871d1b4918ee26885ed8b2a160a1dec4791b4607ac6c78087033a040c12090fb0a5a369c0329123236618ec2f683bc8c7f11e46d181eb1b1e021c0ce8103048243ec2968da700ca448c8d98383212618ec2f6c3eb235e364a2eec2c1058e366c6cc90570a9d13a66cf8fab1b3113760f58d8f0042009c0008ee70202367c8ba833f1b2d11e62678e4886a701ec001822686831cdc23442ed8e8244040f282e3867e089a0f5c02f05da36a41a0877703d60bb46d482cd1b2e0b8c1648d9920b20cdc7be42e383d60bb46d482cd1b2e019c08b8d91059e367c1648d99070607941618d9b20ae0b8c06e80870482040c01787572202437c3d9872504e2060c260860706a50d060f582ed1b520b346cb82c91b3207941618d9b20ae0b3c6cf80dd022e364408d8119048217342f68da3068244fc8ca42ed83d60bb46cd82bd057e36646cb84dd0eae11e42e68e2688f313743ab81eb05da366c15f8d97057a36640f28ba103d6037423c44dd822e36440f582ed1b360b046cf82bd1b320e0c15f8d9703ca0b8c06e8241020600bc86f87b304e2060c303860906a715042568da485db0bb46cb81171b2207ac1658d9f058a36641c180c900020d4c1f583ed03a2364a1a9d0571f0e4afa129d0570ba6487c12942ed805e4b2c82b82e3022e3644043824103d6037401780012082368c2e990b3066e05a2171c1eb01ba032408b8d9102360464120802f0042009c00080b1034206540cf8da71b26367c58c8b9f059636a467f8d970bba368c34284810b2a368488190f7096a156446241eb82360464017835303d617746d141eb85c636a4013802100020d4c06f80e103d6367c8678d97022e364412085d309920bb2171c027004200041a980df01c207ac6cf90cf1b2e019c08b8d91010e046c08c8241005e0b8c3ad86070ee2369431f84dd09d21a4c309840f1b320cdc0f290590eae440486f87c90e4a09c40bc866489bb00040f584dd1b3d18fe0008119023607ac6cf875b0ee236942e685ed0c7e368a3b8c61109ba1a4a3adc2e306a607ac6cf811b0232176c8bf463f804e0084000835301be03840f58d9f219e365c08b8d9104821304176d2b5010e42cc19b916485c7009c010800106a6037c07081eb1b3e433c6cb8067022e3644043811b02320904081802f005a1b6c36f86931b4e068431f8da50986422c2a2872722461cac3b890b1213a1f4443a83810cca0a0c6cc854f20b2173419b865f07be199c1f582ed05c6366a332c6070b66444a31fc61110e5137636d8361081d0d4e26e83531b3212fc06581eb1b3e433c6cb81171b22090401384cf010613446d18da91b4e174c0d0854e89bb2e7c67f80eb258d0d4e0f58d9f09ba36741a98bae89bb133408b8d91010e090425f90cf1b2e019c39390b10e561f4419c8103005a369426e8283070221d496444dd9b4a12fc043824100ce1cac3e886071d8613742a292c889bb12fc017801b0926124420684af08aa368219cc4bf020600b426e84df09b2368c6d38da50a8a21d420892bc83d7433c6cb8067022e36440438241020600b40cf863f0f9a1d6c85881eb097e137426f84d90e56368c6d38da50fa2151443a841107064b0c24941eb8eb642c431f87cd022e36440cf90cf1b2e021c08d8119048200b400081eb0b9a17b46d183411b3247a419c86070c2a369c6d284c70a8a2e8a1a0c19f0482040c01781e50706153c713818309821d5c2a08da521be12b43038270867347a430986150d26156492e41eb804e008400080df0eb642c431f87cd022e36440cf90cf1b2e046c08c8103005e00b42748f2903d6369441191e9206636642a0920483d700bc31f8f2923ba368c3e681171b22021c120819f219e365c03381190236009c010800101be13a439587d10eb61e6c8588103005a333c20881eb23d219946cc86cf0db20e0c1e1869303060d0419c859d233107ae03380010c0e124c2a0925d0d26184c0f5525d8db2162a794c63f0f9a045c6c880870482067c8678d9700ce00bc08c811b004e008400080df09d21cac3e8875b2162040c0168da71e5236942a28875070636648f486072227124c20887769e53364441188738aaa12b2411c0670c0e18540f5c1eb1b3113a62748da7098e1dde8ee8da289d300048ee8da309d213046d244e9a22613a42758f290c8616223adc02f0232046c31f81171b22067c0438241219e365c03387cd0e4e009c0108001097e037c4398da70eee1d6c01680ff2322364c6cd83ed05c6199c4118da30982369488985cd1c4e366430a91e8a227197c33186110db21a4a439c4c71b46) (ReplayFast.packedGroup 6 0x91c6cb84791b4607ac6c782410ba608b485f8d9f0c120b1c6cc425381ba088c00b8da703d6363c08180b120ae366c26e82c3057a057c6d48d990e661f241764223848e365c00b8da708f2368c000822320ae03f46cd80dd0b2a137416182bd0b0636a46cc85d308d23824176422383d6363c00b8da70026364401080270446065c0d18d931b3e1cd42cb80c901ba45041e781d68447091c6cb84791b46088c6cf825305820b1c1678d9b1b3236a404481e51e21094e129818304b236a2129c1eb1b1e094c0a983370446367c23c8da300ca090439290fd057e091c6cb80131b2207ac6c78065048200b42a790971b32077c1cc8f571eb2365414a828507d642446cd42bf88ce456c31b42538446367c00b8da700020afc95b8da8844711e46d181eb1b1e091c6cb806504820cfc12982bf1b52060c39290fd22020b14233822306a639346ca42c58482091c8598d96857f094c1238d9708f2368c12085d32166096623c8da3048e365c2e98623002e369c0098d91005e008401380010112022c4578d991b4a135c2a884ad01be31ec30b8d3284a7091c6cb80171b4e004c6c884791b4600bc00080dd04a602240458d991b4a0b242a884ad1b52162c30b85d31a6622ba129c2471b2e07ac6c7806504821c9488082531b520b2482c8d9884a711e46d182410ba608aa123c0171b4e094c1628d99059a36a40448241057e366c82b81eb1b1e01941658d9f03461cac3e882ed10021d2489191b30e4a42f406e8103000209646c983ed06723e5c4149263048e33fa19cc1a30b06162c2c686cf0396054c1e042ed8026364423c8da30a8215444258da484b3094c1628d990112090415f8d9b20ae07ac6c780650596367c0d1872b0fa20b346d480dd002e369c0098d9108f2368c2cb8259204e36942a0884a84b3135c9504253802e369c07e80131b2211e46d181eb1b1e0194120802f0042009c000873509a2364c06f819701f633fc0b885950b0615042a88da50116104489e91550f9200f401d848d1b423654257847e81fb0084013800101c2463a00bce3301fa364c00b8d9b08f2368c12c8da90ba607ac6c782411b3a0bb4074825285db0694296800c81fb005c6cd84791b4609646d485d3067207ac6c7800101fa0bb43328337067e36346cf433988f2368c0f58d8f02060af41608d991b3e0cfc1a0917c81fb09646d480171b3611e46d181eb1b1e040c1c080fd0582367c19f9167236245f207ec0171b3603f423c8da304b236a42e981eb1b1e00041768665067e367c6ce83fb03a10bb623c8da304b236a42e981eb1b1e069429682410019096600b8d9b03d6363c0d284791b4614b4120810300020b0c3e6818321f6096419f8d931b3e0ffc42f418380263644017802d0112022c6cc81831b49096600b8d9b05861f340f58d8f034a11e46d1852d0482040c7cb817124c6094e12c8cfe802f005c31b424d8c2a19f20c3c5d30019005e82b81eb1b1e069423c8da30a5a004c6c88241005e00b400685d31b52005c044808b1b323694164818389b2185414181870959005e0f58d8f048206946ce84791b4614b408180011f2e43ec0b88337067e364c3658d9f07fa0dfc167839f07bd00363dd800d08e9004e23c8da303d6363c0328241010e067466e8d970672366c12990570b9a004c6d3852d098e1cac3de8cde802709346cf80270672366c00b802100020bb406f80131b5233746cb81eb08f2368c6c786df03063a3407f8cff1b26209c19b840e8307004c6d4824d1b3e1b7c01383391b36005c010800120ae0bb406f81eb1b1e067404380650482040c89e87b306a20cdc1f483810306150463d4351810e33746cb81eb1b1e067419c8d9b20ae094c2e682412165093619c8d9b19ba365c0f58d8f067e093219cc0131b520084013800105860bb408080de85db004c2698da884a7004c6d484d31b36415c0f58d8f033a0904043806505da1cac3fb913d21be33746cb82531b3a0cfc6cf8337002e004c6d480010672369c1a88d99081e33746cb81e508f2368c0f58d8f0a5a0674120802f00021b3c2b985410a8a3694256860704e20e041fa83de86a311e46d181eb1b1e00040098da91b36005c129833719ba365c19f8d9f1b3a0ce46d3852d004e008406f9057033a0904043806505da1cac3fb913d0f66040c01783510d9e15cc2a085451b4a1854256435180022b0c1f486150702474219cc3f50fd50bb60f58d8f19ba365c129833f1b3e0cdc6cd8017002636a423c8da30002131c6d386df081d094e6cd801719ba365c23c8da303d6363c0108027000209346cf8253097e3a3406f80ff19fe209c6c942539b3609346cf9057002636a40f58d8f033a021c23c8da30482040c00090fb0a5a4adc6d3424d802e415c0098da919ba365c0f58d8f033a021c23c8da300ca09040108027005a0004126913d2246213c31f83bd0f661f248d9852d1b320e046d383390506037c30386151b4a1044249854118f6160c367859707820fb46c9424d83d6363c0108027000212fc06f80fb01fe33fc4438d92802f415c0098da919ba365c0f58d8f033a11e46d18241020600bc00080dd059e0b246cf8d99067e0e0c176863f0306131c26085411b4e369425686550b15004e66e8d9703d6363c0ce84791b4609042e984c90026005c6cd90570e6e0cfc2ee8d9e802f)) (q (ReplayFast.packedGroup 6 0x2ea129c3990635091e8da85c08483190c371423b9c1a41bc6a0422d889a1492115c263070d089e017801f0279088e523812b13d907ae2ae8c84834f319c2b28c8a830f32346348c9682f300bc252416b8d121a441b44151907a14fc35a8368829f16cc2d68604823f167c44d40fd89161fbc2a440c58562153a05ec175070615642448e06816f189433440b5a25a05fa058c26924fd01c60dd858880db126c30f402988ba12f2009c68f0d0e0d9a006c2cf2061002e0a091e0801303b407e4007927225341db83bb129d000e030866309b2187a000ce331b3a0004155825b1b35000600180ff0002001c6d280091c81001e0588d8f173e13142618006801302c46c78003173e132426380ff000f36a40098da6800338cc01480b11b1e000c07080c9173e33fc006800100e236540ef80090e12441c8568227066e367400392c51b36150c6cc800b07fa364c43180870169002e5cf8cff000201c46ca81df00060384064802900121c248568227066e001c88392c51b36150c6cc91950162363c0368f59241e06746c840078162363c0388d9503be002438490ad044e3674014800301c22e7c67f806302e2001c6c9880107fa002a004c0711b2a2e7c67f803b0162363c00180e1001201da038c2551b39002e0448087001636646c88751044d01b60588d8f000603845cf8cff0112021c05b8d991b221d4485240299c6602c46c78d9f0346000c0708b9f19fe23040588d8f00062e7c67f800982e245e2001c0090006368c0a780bd1b4a36a40018da3099e0004038811f018a3eac6cc860919ba365c0f2806d258e0aac0068e270eae1d7c86f87c90f3e09c431c83810cce13c425784910a8205e4014411f817a369404580031b46133c0368071258e33746cb82ab20ae00040a8854f023e13a20a8c0031b46053e2e69278823f01b49638cdd1b2e0aac82b800d000242cc19b833f02d503166cf84cf0002069c0cc8da71b261e4c3b485990e0a162205ec0031c8101b696980c51b5100162f1902c800700340008005017a000a002c00d0002001419b816b030e00140f58d9f000206940cb8da71b2636742ca9222800f0cdc0068001029e05aa002c187173e33fc963905719ba365c1558007001236a400284811b4208ac3af879f00da047c8688da5099a3b240c186070e7d047e006800102a2047a036ccdd1b2e001c5cf8cff258e0aac115875f0f3e061c82b80091b5200142408da1001a00040bb8d9500da364c0b28d8f034a369c26887692282199c367863c830f0034000800382ca000a003c5d3000d000e0018007801236a2001c0030b9a2e7c67f92c719ba365c6c782ab20ae000434284c9030e001c2a7852d1b32369c2ca84d1203e16247d587048007363c9638cdd1b2e0aac5cf8cff20ae018c0048da90ba613240c388af212e42cc400800302a61dca0f5c1a31b1e0cdc5d74183896a13c20afc7f50c7903f6157872480f716b42e54009a58a366c6ce80c50492365c12a80fb19fe365401d82ab019201bc6c990570cde134c00680010d9603f40c18da302be00242e6807b0cbe1c24303910702ca3dec6c78d9910c64ae40458da48307178c2c281330c0a10942e540098556415c006800102be119c0b28d8f02e2218c8ac80090829057e0ef82ab20ae00340009195215a1c248ac8171023f05946c740fd801a15bc6d380132286363a062cd9d0fe64b146cd8d9d04be095467f8d95055601bc6c9866f09a6003427a85951b4e15bc0588d8f110e218c6cf8089010e366405ad06b1b2102c6006800102c901be07f866f09a62d7a014c3e31b2100860cd908a802f04047f140139b2633fc0b880b5017a02fc009806f002e365c6cd8d9d0042367c96083372149008605a80bd00de23046cb40138042000400982c3232100860068029003200ac0498da50982368c2f191de802f05c405a80bd001a00040378d97104e221c00383371b3e456c3f5870f07d61d3c899858d002d004e6c98cff1b36004c25f800101be00846cb80b1018a08ec07e8d870bca198a07ec4bf00021622062cd9f07da33fc0b880b5017e391c6ca85e505be030491f40b19b2633fc0108d97097e000400986df0b1200046c385e5068500860098171016a02f405f800d0002209c44383371b3e1fac1f580170b1a361c89983430e9e173490c40178dbe12fc2c44013859a0b3c6cb88871b3d00360008027004200bc0f58d8f08f2368c0098d91023a047c00684bf0992131c2608da91b4e36942a884ad094a184434986d9202203146c99045059a0b0c1678d971b36367c5cf888719fd00360098d9103d6363c12081030042009c00080171b4e088c058800d1b52060c26f80df01fe467c07d8d931b3633fc0b887c6801b11e46d182471b2e174c00b8da7016203f411181eb1b1e09040108027001a065c39a8d928163088c1238d9708f2368c0f58d8f0482094c05882591b52174c1168d9f058e3664713875f0f7a42a42f08da5201a3682058c0dd0446091c6cb80171b4e11e46d181eb1b1e040c05890571b36137416182bd02be36a46cc87390ba63e8212cc223048e365c0f58d8f0482040c16782c91b3e36640d1833f2311094e11182471b2e005c6d380131b2207ac6c78241020615446d2808b04a609646d482cf1b3e068c8b7425984a6004c6c880171b4e15446d285410446) (q (ReplayFast.packedGroup 6 0x17bc2fc86230cd22a12304c59f1ff509b61d3911504da1b022d1c3ab07622a1c2a1c6b90aee1b92274d0f91fea141c915817524a207b4543855b0d521b5a05ec17b074e27bc1d08a0b060a1a6c1d28a1f14ae2a0427480bd13fa0eb42a185a314c916969288a868b47141c1828523121e41a43c3878f245605d42ac81ed09ae1c1a2a1c6b10a06150c3c39069121d02f654084e9074e27bc1d08a0b060a1a6c52b80bd005e142420d8e010b4502f654084e9074e27bc1d08a0b060a1a6c52b80bd0b47299428185a3150e1aa480045a382f628ec274848b074e295c28185a50c16188c4f7869b0d72168c37045a5874e16944f740bd8a3a2a040bd8c67017a1ae42bb86e10aa6136425340bd8a3a10b40bd8a3b0742282c1d389ef14ae0e9454386a9017a29f42fa845514f2006c70085f90912232c54245a38ab64012274c5a10b4e34ac53c40bd8b4e0c1450f8a87076218cc70381c50daa122c4328a650f1e141c05e894c84db09d40ff417b98ce13946428a79095e22d445c83a114160e9450f83a713de295c1428a85191a08141048cc1150e1aa41d888370c5e4134274842d0c62219443688050f1e1e9c30485bf129a35b489880b50b4605ec154826c8c631aa436a86d71e66188c2b48a8114ca126c37a462f87621dec3be8ff521f21e8c36a86d71e6635b48bb91310c6218bc0cd863889d30ec4354904d0d06048c2928507121e29942b486d71e2e21b40b684e8906f0c1434d8a7d0b3e42ec43288050efa20dc60d86829983321453c8a85074e27bc1d08a0b060a1a6c52b8cc114fa1ab4366915f1a4e1e0c21686829983319c1d389ef0d364a242ca91b8992f0f042f74c8d874e27bc1d088a51415321622583a114160e9c4f78a570bea085c2ff8a7d1dbe052c03d8a35150a1ab42ce8123150241349498d0098f70e9c4f783a114160c141d28a1f0b3a1684540822b0c9e186c71289fc98cf319c53883a713de1a6c4674c6794e20e9450f81c3121d30b68af8a78983729f4216844b242229e2600c0a105492fee0da818c8f1b0eb43c68b9e838307045f6c5f514f11bf62b590c50df92e2e58d8b8a975f193c37a45918ff61e8c0e1859120e918e607686388457193c3b2822b252916467898590975b06b418d4ba3811a0a925d0c3a1074a44d45d049f193e2292a5b7c027027927ce32886f4859705ac1658528842b28844f9420f841e08540194a2196de28841dd89f49347268c4874ba19ce20a925cfc3ad07112dbe1d883ad13fd02d61d880b496bf375c830818896ab172c03d8428965b06cc18d4b239ca63c640b68eb294db041407842b7a4ca3802159c2b705663d6a171c1df0e560b8a425c84b14d92b0e47d8a0f038628aa50dc0c104720b3491b49eda38e154a05ac94d226245dc0ca80b4929f2c8c5b7494d876248aa49cc68b0d224b42352c11d031d1a7e32d8ed30d4a1a7c5aa490b96a61ac45ba4341832a0d02006c0ff001911ae0ca846a918b06ec95b42e3856e0b8a460c4c124391cde080873685db0d7417644058202101244dc1ab02c916d62da92769113038c936488789b222221b6c6cf06d921e60428dbe832306c40c8483381ea20ca3aec6990eb921d634c916a830b15fc0c2487388324b5a431cbed180215945fd434181ca0722085c19d0215089603388630682089484648638f7a1c4c03b4183899a060a42fc1b31f55185616486151b7514a63448528909f1a1c34782b08eef167c3bb484b9216070c50d48478f8a3f9a41fc5651e7920a634b8f14904f0eb43fa46818dfe1fec88686810b1d208e314910c8fef054c3fb47778eee414a3fbc3bb0612446a3fac30920d11fce3bb8ccc8fdf08dc6aa47eb8c521a9c31f47cd8c5218fa3ddc1ad07f20742006c4d300191e7e94486e08f3b1a5c2cf90371ff51e6e33786e68eef34ec2df47738b3e175a3b8c5771c351d7e7c58ded05123e923adc75b198218cc662475b8c4e18a465f4751998633243128cc68e934aa46b947419e463af40b88d7c8e7f021403180e31bfd1cde26992da8e571d5c38b91a28e3f15f477c471d8d720d9c947836a8e0b1a5c34c8be28d0b126c0f3850f027e016c0298efe8ccb167c69092451101195e30f86190592198a31fd0210cd118f6314811e87fb148c1fe46398112442a31bc59b0f39183602d8d66812b02546d68db08c1310b451d844b223a29e22f0c62911ba49142ec45dd9cc23d2a2c4cf011d2e05c46b1458584c215ce16582388adf306c401454f83aa4782115c3ab0455150e1848836816b0c748e981071ada474c05a8f7a8087010c220871f0131140634d8fdc89ff081c402877d1f9d13a63d3917689bb453c88b4491a0522f9c21d8c2c88f3065c0e4446b82e64902234c12b1421109611385bb20be007409e44158d6e15e432b86e0881f06240c781b50aa50ff602d8d4708ad025604a8dad1d160a3475043fb812a0a2479d43e3806e01040218d5e878311ac82043bd803a00b409f4353819238f21a8c05b1ae10d06263852d08e90ce635b86e4863738d437242ed836e0b2c1ef42df875a0eec5d642c589863f6a15fc2691e0507163069109070d070634d843d1e4a349481c8e2b119e3c543fd9255040a082427f8501038a070416a86f0857b04440c540a780a6029a158c46b08f50a5658f8b2c84b300c413d82810592) (ReplayFast.packedGroup 6 0x2f5c6e58a2907560fb475a4a9f9b8a163c5f74a97901a1c14544d2891c3528a67f2907120ce371454f907120ce371427d85fb074e2f646a48ae492e3227c35b841511a109d644f86b30aee223427383d111a23c1405782748fc310fc77b87fb105a163c7ba8668863b13ec83f8f4b0d5a0c748af4247901a180c12347838d161a3c1878241201648ca33ec2830cfa0b1c371466b8b6647f22bad2171469091e514824717062f8c1d18ae7074a15d4550432395a20c24335424799fe203451482470fc22a5c5448aeb154a25c4182812b040e0c8c3c088091e961e0a544c7e109fa33f2335ca890cd627aa54bcaef12e63e3c5f847e1874628a23c1c5fb17f9091e5c38b85152e13f41d18ad912a2081c0958e770fba1f844048783048d33fe1d28a2899fb277c47d812b1d0928a6512880d1452280a667c74523f928a65148705199e28b427e8cdf93be0c142fd8a2f22be1ab45134ccf874e333a147c28f21d1333e6678a3299bb30749428c16999f271c7a98a0e8cd7168433590c32002188c8d34cc98c4619aa663d21717fd203651a870510a90a3e147880c998b227c6c34427858e07f4213877497db37845f6923299830c1466047a1805a3ea2213c689084e1e8477c4cc187462b9264fc6531c35323622791cb0a490d0e05688b100a61492036c49b00da18742d9834297d3126c03692730aad2f7e5f48bdf182132162bb868d0d0e154c3088bf898f71acc2838e1b111a07b470a8611072e1a4a633c9df040e28b2619c693185b227c6bf4c1b8c9e37425fcc5770dc11e967568ff310590fce3d283f297db16dc9264b9f8c9e46e2581cd3509aa07b23d2c7a50e063ab2135c39903190106020828b03c2025c894826a95f745440b24a218b4e34024a6c40b08811fce21e859f0fe52366348852491ab0c0c71148cb875a475c7f648b787420f9245ac6971a4d1d56283875490db186430f82c924e920de163893890573d041f747f99a6a459444647e994b6293c2b48a728edf023c46c45f195f617c4581428f8ede0a3a143c2871b9d0fa637083e88f43153426b84268f2f03341cf83e48cf3189c33c475b8d2e1a6462843c39fe214920cfc19f07860e0c3cb87b303011d46349850f8a1e143401946fb8da249622c5c6e30b151b5606d84a48d3b034c37346838a46050232ed23b23ee08aa320cd5b1ae518e6388909506cd18c6048865c872f06cc1cb462f97b230ac21e8c328c17031c06d84f4842b08545108a0c8be32c3c2b48afc8b4b39ac64f45a38ac215745fc406b80d601349464575840e22922a4c35d0ae513a6111890c870f38bc00042758aea155a136c6e3205e1b92115c03901d205cc03b421381120aa439241c1820213d20bdc75b0ea102f634b86cc816b02f453e85f9016902f61158a7902f6295a05ac0bd1476295c05a8a3504261a7435486b1150e27f40e0826d045629e2136ca49116e22ec21e8e7314ca15dc37286e1059e0f74822422b94ae084c3568d2a8383295c10986ad14fa02d45248a85146a0e9450f83a713de22d445c81c114e108763fc858e842702d45248a5709f6084c7158a35016a292421e8bec842702d45248a5709f60e9c4f783a114160c1434d8a7d22be29e4784842d219223520bdc6ad016a292427d83a713de0e84505830522bd02f605a8a4914ae0e9c4f7869b10761f7c7938a34816b0e9c4f783a114160c1434d88b71176295c0bd8a3b016a09b45428a35017a149427c868d0a0e1424115827514fa1ab42a48a790b9608741098ff0845728ec532869b14ae13a454040bd84da2a140bd8a3b18ce0e9c4f783a114160c1434d83a5143e295c091904d0ef60e1c540822b017a29921c3c17b14760e9c4f783a11416048c8268781101209b45428a35070e29f430485ff14f10e1e3bd90f90f0220241368a85146a05ec51d85f10c8229e41c38ffa8a9318242cf909e89d308ac4294275a35649ea136ca3504da199c302826d14f205ec51d82750cd2188c21d83a713de1a6c27485bf236e0e1a274c9ef0d3640da1c3c3a114160e9450f83a713de168463d8a81150e4a541d8924884eb0e9c80389ee84db02d452b85f5042e29f42e5807b146a1ab42ce8a811a023cb405b422b8a061fa42a4855b0ad22a1c8df8cfd14f902f613684e8816b0e9c4f7869b10a6295c05a8503017a0e9c4f783a114160c1434d90f9045616742d986fb0d5a29f2115c3a5016a150480685a313fa295c28180bd074e27bc1d08a0b060a22dc45d8a1f0c3e098c13a838707622a1c35c822b14fa16943568c2c8b4b112422790fe8b47295c05a85030a8202f40bd83a713de0e8450583050d360e9450f86b10b4643e437d8fed0b3a098c30d861f09b2476a2d1c3a71e6227ba05acc670742282c1d28a1f14ca02d4136c3ad0b4627f205ac3a7074a319c532890f0a0e02f430389ef0742282c1828a1f14ae13a43bd87a1209a0c7c13689fd20d21e1c3c78b9f016a05d42d2426d94ae05ec51d842d14ca141c51a88030f7e02f43058fe714fa0e8435d869304da0c5c700426d94ae05ec51d842d14ca141c51a88030f7e02f43058fe714fa08dc45b88bb083645a400d826c8c1716b42d98a790c1229f2136ca650a0e1d1420d83a713de0e8450583050ef60c7c100882b100628d405e817b147622dc45d826d089e29e43048a7d0d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e3c1348ab0857f203415f4c698c02091a612cd1718492e661348ab6830f31c46548569030d07ae63481eb030d183602d860d005e04fa5b2d04321c1298628f8692919f214c7fa88cf16ca32845cc8d93194d19fe21e8699107238ac404867f0b7d0cf619e8c20946328c477e8a609b33052c8c2844b232636ac02a83c32272117226ccbdb0d7236642bb8bf915b213642538a291b3700bc0c44d9987ae150a6cbc6b917f134ce4d68a21135115662838d33083615626cac2cd0dc5364e1dd88dc9adb3d6437343b5947a29142338a248693140c6b64155876a05541a44d918d6e363e60986929b1b15dc8dc4d6588963bd2699c50722e607b2682c44915c911a6682846912c132d63b191e09957209c5c74c89996232ac6b28cb497d7322409f49df9c52277a5f0caaf08ce2aca537c24717d516c676f91850b62052a50eca1d038629ba5b4cb6b16ce2da45108b50878f0f1c5f0490b8d46242a609c68b1a6509ae0d9826a8eb7091c60946958d2a1d6a41bc395106d361e2848ff6844b131c112475d88721d721fdc2d107f535fe07692ba9adb1a6c7324a218d5a2882534ca17120e070c5344d678d122e9a26bcccf094e036c0a384d69a671a44699925088b3016c22c4d5b81b633726aac6931f4e14849034d498d22142c2848a9f06692e3621e843b17191e5e06787969a8f1a447fb8d46965b141c2bb9251165a1b926a3c30f175e08b45724d3b87761fd25d6cbad0dc92956523907f14a90fa626884d307d131963138cae8b4b31942d24c6f9dd63edc6b98fb91e32394c5b8c5450cb92c965928b70834f069c2b08c6e838b0c240e249ed8d0e27b23c7c78f0f4e232a699c577072e1b92695c77b0f0a0d1a5cdd197173530de21c8c3693db1a342bb89ed17f1349e06582fe9a4b48dc0b186530949340606c8afa8ecb0f6c32687648b6316bc2d88bae99ff15746524c89a0be044a5edc6b907ba2f6a2d2c5a51911135e0f684d7199d33f6018827a99bf07f430e4cdd9dea49a40f64ccf8a0e079a664c0c71e5533062838692992f013429243d587b6037a1e9c3d307aa037a5d7c13b175d319e27580de982f133c1e04bef8376037a5f6d0d509be14ba57fc65b15fd2ebe09c80329717073c1b982f7080d2dde087836a9683044409f4b1b963628d2594c8630ac215a45f7438982a60c241dd90690f0e418c3c7855b071205d40f64b1b9db6091c3628b4085bf2c6c5948b1b05be2dda58dcb8b075a2c6c5a047e18fc21bd2561c1fb0501280e34b9104914b15fc44681b303d921861348fe0884f0904370842717d9091e430824713be0e7450188a518ce0e944e34a2b8c9e16cc5d786b7199d21861d1824690ab21843714247941e091c42a8a2d0a6e28ac5618697207e3ce4836485590aa28b2603cafb06c9215634b8854980b301c6029064980f06ec76583de980b1acc36f886101b23eba601c0c904510b9617282f101bd2ff6935831a97eb032c06d81d097e30d641304be3985a18825f0c3cd06f22bba5eec57b0cbe1b9a5edc57b0dc92f667d383c2974b1acc70d920d174a0c6a3edc3ad03861f6c3fa4bd7954a0daa5d3c68d0d22325a5d2c0db0cbd227e1c78bec8787227c1e14631913e18c23b7c89f0edd1d4644f87508a1f227c287426d913e09b2107c89f041d003644f800c90bf227c42f42fb913e0bea5c3c89f21812e1644f8f949707227c9214017913e005a14fc89f053d2cee44f8e5e91a3227c4684b19913e4a02173c89f05cd2bbe44f920095d7227c6fa464b913e192a573c89f23892b9644f911895a3227c8224aa5913e445254fc89f1b711b0644f86c0952f227c7d5486f913e21ba39ac89f0e69289e44f8b1881bf227c06f4033913e00ca40cc89f1fe10c7632182770639203640c8810863b2fb43704247944a091c4068705145a20ec83887df100e277c2fd8a27063a28ba42ac8550cb628d2544c5771d39215642a8bf6848f0e7c1234a298aee49448558556848f091c511c6030ae921d627d86ad0b3e21d23f0c7450bdd1c7e32191bb0dc21a2434386b90aaa3d6491943239bee2fe213ac6430aee2fe464291bb0d121ae49198f5924a1091e5128a33048e20343f08a2304ea0e9450186b30e0a28b4838880720ce1c7c1d189c7144e13ec514832313d633242974a299c2e28c238fc71f0746271c514842d20a648545744a2989363b8a13ad14b04e9288e5198a0f101a1c147a989c71406203451683a7144e13ec66f47fb8936155a0e2c26903891f863828ad10fc22f843fd855b21051fee3f08a9717cd1f86568880d1452156c5448a23087e1f845fa8dc50fba202490885fb182d1f8673787fb087e156c3f08a9f0fba202490885fb18092a263829083180528a65448a29101a43545688a030e0a2a945ea8cc1167613ec358900122be16845ec928517b52a965528bf50fc22fba552c43f09f6371473f87dd10122a9490887e1180a4a146034a89901a1c145448c0e95a328a44068247144a28b45118a27087e1acc2bb86e507a237143ee87d315a22b66057855695a312242594a298e0a28b45148be717ba41c48338dc517e92a9673f921119b928a61238705152e156c2bb86ff0ff628a42c78be094531c14516907120ce28a45d28dc5174d28a6501880d145a091c54b85770ab61c1483890670dfe20b43fd8a9f17aa) (ReplayFast.packedGroup 6 0x22b646c83348cd70e7c328d2171b660f843b685c30b6917966a485248b87166c3a445b5921626ea119c5f5046617ec29e452b8d3e3032119c8ad073e0e9c1198d490a4a14ac10885b5170612d493245b58b6627cc80c861e8a5708cc4568d490a4a0e8c1cf85fb0b660e9c19a868b061e0c44436876315ce1d14028866b0bca1944168901d23c214aa119c33302760e7c1d3832b0b8608cc2da83a317aa233e5ca82608b8716cc45688190bb6186c388827b239a032484c400787460e7c1d3800704020ccc108821b04323c346c0828118a217ec2e18da716560f844068061158a2cf441c86ff102a21947dd8c2116d232245e345c3878610b410a85c29013018464145c387c207546f083e119c620e440485c3202a167c65e884b119d31461d38007043636041cf821105020e8c90b820107c22c6c6d98dbb101a314441c9039101243a46764dbb800e086c1cf821107463c3410c833304020f0c2168dba9b7f2a045058a1f13aa3bcc5434dbba42e36cc81c8cbb193a31dc5a9883e9b532e741348ac69b3f3eb45a54d8189da001c1948219043608441d3839f074636046cf8da91ae236d622b868704b136a6100845d24960324652859d1b5a27ee5218a7514f627ec50b8a770d32416a6d3c2df129e2c7421e8dba9b3f0e7c003821109da3604194821904360ccc1d183e11bea35e421682150c0a1b241d1821b19c640dc1d181d504361a4c2ce85bf1bc13606108839f074e17ec2d982c90a723c3410c8211066612d41e14cb19b5216dc6584d799bea1492626c45524ca2b9c2db8c4c9ab712f430580fb170d001e003833509da3c346a3853a9a3331446d9867f156d32e64618ca50c36473c65c4d039b6a12f21a2c6ff1d0a20b460a86691a05001e29d8c8109da0e8c1cf83e1074e16c409d813903aa1db468c8b95000e1d241a2852303aa1db41f087490c1649e4672814703da3602003c94f0d2e001c59280610eda07543a0860b19ca051c0f69203030e1b443129259119d34667868c2d1a322e5468dc261239e2f5268cc0c11ade345c1668d32990317ec29f4bd582020bfa50dc43f17a903e681180f91f351c1e75592571ab61c1a4d8c5f500f6286c6ff8ca500a2473c13041f581ba032c69982ff03ea09824b9c061132225cc4ce89ab135a26c44d48c211a3530be6a78dbf1e352a767c68f51051637ba4bad1cd04c1230e61788c292c32cdc4b68a9d12ea2ee2461cb7b1b3e0b3413046618cc2230a48bc0dd1af123be4c18989122e20c44b048c381220f8447588c3119a23bc4768db31ea92e4e21e8b9298bb061c0d3862511ba32025ccc59f0bae3d0c2e04b9398ba2e645c94d159f76305660a8d151a31340e62d8c571c0e3182676c43d18b9313e6258c530c52313a653c691194d319610d807a98a32e7465d8b6d158e38246284c5f8b6e096612c8c64989b195c06e8ca4985f03240658662972f16dc6d34b7b85860bfa406c69710190a5614a8b96963f19bc2764295852a0eec58f8b7a982b31846818c5e834f069c60a4b3d9816303c3ad8b3d20b62ea2606cc2f1c4631425a5d2171b663742595cf91207236b4606843d0b3e315258ecb4b16560ec41db8b1c901b1a64676880d1899389e3438da69ba32e745b68cb306123742712cf4b202a32fa164c61f05921862711c439087a30d2617c43b087a30ba704d197196537465ce90c3158d2ade6e88ab69bff01ec573886c93071a5c34c898299c7075434b8a6919c537de06c80c71b3d37d63469183103137865348f1899070cf47dd4b7396e6054c6414dd198ba430c5c942bf93220afc4d64dcf80c2485c6d9817b1f75371690b890e885749e42154dbf89023c726ddd039129d36e6301853e9b03266c6c08fd109023f5a6d8c0c90471349e06e8d269b5b1a5c8754da9a386477421080dd19bd369e89386189b4b00bc6494da381b2031c17f482985b220a26d0c7051279367e17f929899731c441304cb188fa463431044a998d63a12215c4a90855128e2518cce994b09ec6994c938946380263ec1a51ddd319624c861e984318946324c1d9e9626ba582cb050aa9242e48589bc834f069c649855d18f930560d38ca4937f26fc4a4908512b530366068c15183a43b46104b9b867a1d7c4e346418c823aca562cac517362daa555c43b087a2aaa5cdccb9189e2e6c6584d9d887a3eca6b7cf0d185935ae4d6843d1311343e2919050995332a46874d5fa3b6195a4bcc02f08ad25de13f81fe92eb054c04a45e58bca0982310c7450c4124568438ace868b24544bb433d868a0cf249ec97912ea25f4314893c97c7271c2d18deb1e9a0a2c7c4495189e2134c5c380d117c5188681686208a572434295890e927b254449e908512f934ce001861a85930b2413d4d178c3618740498c2c9813016c22b4b2981c603a46e34a319f3e3e742408d6e867f3ee475d833f1edd261e4c38a311355218e017801f027d168e59488630b463022612c039006e00021a2c345184932a66b5828b1abd245648a8978839703a40e5490b932e2704485844b8c4e18fa0f5c44b09d9061e0f58186994f1a3c2154ca18f2640b470d4b8f82a62db2558d165132734d4372491592ea245482489729237246c4cc8993127e0eec4aa49939326246449f89550b4e18940e2491b89f63a0c15fcd33123626a415f8956901b)) (q (ReplayFast.packedGroup 6 0x10fc28c916c82f7000c1bd817b0c090afe291860c8467213c310417b8006097c0bd422f812a05bc683417b80060dec1d18249045e0b7c34f83450cd60e7c1f08db316361494285876315020e242f1823302f62d4c15f43898d1a1a245d384cf0bdd0d161d18003045e0e7c1f0837b0d3e36cc16f8b1b04920d1428e8389064e176a1c4c39f0dea282c52b890f13fa2a1c1c4900c868b16cc29286890a12142c3b187e10c4604cc119817b056e2d4c31f42df80060dec29e42bf82f6112c15bcb73137908ce75f8d3909023b020bdcc8702f62702117c32f000505ee0a98b7481f31c1c15b4023a3f61792001c0030c06000c01184e50a7d008e117842d01f205ec00183a3073e0f8430185ff24ca008c8cd8232852b2e1419a42338ec619046e2422f800617fc30183a3073e05ec11780030a76139458d823307c23ecc2958b1a84672c744a7843d004508be07c85e503a3485c45d40f9800617fc07c860d0a4603e6001860301f214f20e2c43d1be216fa07cc139038a1d8c0bd85370d7a0e8c1cf8003066617fc58d813b07c20e9c0e892171b662e5428f8ac309ca11742e180f883a305ec0e285370d7a000c09d81390656147c33786931a2e024461641c59b72000a0bdc5f9000503e649089af130210ec54e4007915a149410882191be9000e1d1839f07c2001c119800305be03e40bd880903a218041d3839f0a6e11440e28335043216d20e2c3a7073e1a44345868f0ca105ee07c83a3073e000c16f8233074e2c6c10d822f242e307c19e8c1915522cfc5c485a7038903e61d1839f000608cc00383a7052a180407c8333042208640bd82df07c2202410082571b420b7c1f086410e0a05a406c8ca50cf22cf207cc00307460e7c16f823307c220241d1839f00060b7c11983e1074e0afc93080f9066a1a3c1878ca506a62c8c47d40f9a222271c02680f8857f001c14a85370c02000c11983a7073e0e8c15f83350d1e0c3c65c42bf8e0a0b7c1f0876d0b8624f214ac3a3073e000c16f823307c20e9c58d821b00f6485c030833d17562aa46118cfb1061000e11980030436086419483450c0a0a543648d70852b000c40683a3073e08cc001821b0cae001c1d38345052a08641f0845d0b2a230c2e18661057d230e26a8763023605a42aa802f1b5649aa406c0fb009d195e1d1839f00060e9c10882330436086419483450b6a195a33cc59d1b59198633f88ef130a262c31489888caf0a5465883e113f63ed46ce83b48b6b35c46da8450868b000c10d8233000e0c4629b860482f70f0c6bc85370cc1000e001919b073e0e8c1d3823302f6180400385b5066a1a4429b829500061a2c34784510ca20f84561880d06221d8c2168641068a0afa328c4b510d916d6003817b000618041c2c5370c190d1681b8344857f0afc4d54345a23a48444d941d18c020e9c1cf85370b6a1142001c00702f6180411983a3073e0e9c00181d1066a1a443458ac3068a166c888833506221d8c456829507c2194432b83851646246c4d5465796462362328c8ad052a0f846ce838580c234521a2c1d1066a0c44003817b0d161d8c1cf83a3074e08cc30088ad052a000c1f08691158620341878df70c8249e42ca8b5f0aaa261c4b98e39182a19e20e8cb9507460e9c1cf83e10466001c0bd86010a6e0a541958123000616541de8863050216ec6fb880d0d921a4c08984f90a222b6424483448007001c0bd860104660e8c1cf83e1074e000c19a88ad0d221a3c1878311052a329406480d902ca07441c285950aaa194432b81fd1f65195e591890683fb10f40fe8a4b147e15a451e4651964624320fec43d148a292c1da86648007001c0bd860104660e8c1cf83a7065614dc5ca80030ca2187438890a103f9194646184d30b72195a001c3e1052a048c001929d0ca216e430b8df70b36429c3a4898311b2214c7fa890b0cfe1c044c8490b930a23744c548d9923e35ac54e4679a21a26fa328c61b0e22346a14ac94f164a2c743f982948007184400188c282f708cc1d1839f07c205ec1178dce8c1f113c682422f874e0e7c30785ad045e0cd4348868b061e0c444d8422f8c1e16b4119822f1d8616be2698656845f016c2d7841b096a114a001c887000608bc0ff460f846618122dacc5f181116be119814f0c0a460c227844915ca0cd42908b7882f708cc1d1839f07c216d490b806102f636cc7e986050b961a3c2d783350c1e11ec7ec460f89022e546c145b58466319430242338bf608cc2fa8b1a84670e8c11992170bf60e9c1cf86510402086c2da86950c1e10b46cf8a808c1f0e8c1cf83a70bf608cc3288201043616d433c82190c1e00a233cc695242e303481c8b4a8c1f19441d1839f074e17ec1198201043616d42449217150229e433c8b930c1d16d6328825707460e7c00385fb04660e9c33086510666084410c88d9242e36cc1f085950b3616d42e184d518dd236676483c28cf3485c6d99039196632dc33c8cba8cc3485c06780d10cc119ae2168a811c0a29e2328c5f50bf619ac1d1839f04660e9c328833506021a5490b8d188ca32e542fa85fb0cd61a541d1839f0466485c6d983a70ca20cd41808a8114f238e455b46518746001c2fd839f04661942335c5fb074619ac8cd839f242e36cc1f08523066a0c443b18641121d19ae11980070bf60e8c4568b950cd5) (ReplayFast.packedGroup 6 0x3f604a83a3242e03f436a8dad085a167c47485e485df0bbc213831085df0cbc17746e9983a26da36cd0371c491b5681c80fc8b4308e42b98d9486131a5c21d89fd150229f452b8a0b14ca1abc2d083090a064a6a2edc6872465160e4fe8a5714161f6c538449f971e31da22ac9fd14ae209c50542ef8d121a1c17785250c3e115424f91da865f1a2434382ef0a4a49948d08ae704f6195430c4095865e0252124c57b07bd02561bd853d06f6025429f40ad8aee3bd43838e14812b02b490b837b012a17fc1b8817b049216546db444f9ffe425437143278b2e2eb2124c2470d1214942168a791c0a32fc63f8847242102561d3809483770f7c42a4095873e02b41b8817b06f6485c1d18327012a14fa07ec1bb1795025612f824904b6095429e8095165a15dc77a901b1c2a11246e640958c0a163491085c72326113c04a80fd04fe142c090427fa4d605a207ed26b03190256458876301fa07fc01988e911d623b4312809481fb1d8c7ff827f212a1b9c1a98a850ab6287c458842d01fa246c2c1878d0a99160e66c8ce119a249c466540fd85b22ab45668abb01fa2afa056c3a701590b7e2cf82de8a9b3f944ea4509a40e31921f9c27b2016036406e86550b161ba215bc7751a621b8a0ddc509193902b61cf837102f60dec1d180ad0376176c15b80ad06e20e7c0bd837b003a0fcc371900b246e18121f9c2b7015a006c1b8839f074605ec1bd825504be0cbc0dd801d064e195413d83f30d1a187c2a6831b018e02ac0c1805e87e71a4c8e38e00856f0e8c90b837106f605ec12a825b04be0e7c05681bb003600743448687056e186c36a827b0aee032488142b78d12190c36c82b70aaa02ac06381888377007c00e875b05de06ec37086e3249a402c30e41bb829e06ea177c01f0d0e23740dd87990c36160c37341bb803e007432a865304f6129430f40ad873e0dc40bd837b07e602b4321842717f214fa056c3f3064e0dec05681bb029e33020ddc32706f60bbc30240ad87e60e7c1b8817b074602b437086e303760f7c06e82c711a7186c30e85b7094902b61b8817b07e602b486b899285df0bbc63240ad86e2188c1cf83f3015a097c12d825506f6485c1d188d3012b258404a893c929706340d981b50dc9234e1bd8605073e0dc40bd865504f600b493a80310a22147463246d59ada155215bc6890db215542a9817509aa0ada2c1d00b058e0f7c01886d487e70dc40bd80ad073e0dec1d183f30b06176e13a853e8b070dc40bd837b0746160c2ed853c87e70dc40bd86870d120cbc1cf825f04b609541bd92170746406c632853d232614fc46992510aee154c5818175056e35b430d42b78c4613dc4b083f3012b27546838095056e05c47bc878d92ba0eb44a543f387e62a6c3c68a9487e702541f982b691a73494469900d1d85234e13186230caa09ec0168763127a06fc54289d5143e0b64756891b105a2574469894a927b275450f83f31509247e7ae86e09237347470e8d4d02de39ea0fac30b04360dc47768c650b5a355435c805b0bfe4a941d19051108611245d78d5f0196408c0fa490b870e38b2106cfa70419237636c924d0c31236675189768a4304ec09c85208c972f6c32548cf8d721c74465d05f22a5230e2dd8d10912311549328ae7172d213e21c843d1471082e185836b2292082a338cb9512ea19c2426c7110cde345a421ceed027204ec616830b073e0e8c2838da5175e08c40ff82791019034e30c924d094a036c0698f06901b1a7c78383650372105c0f648098d1a1a7c8fc84170fc3450c2aa4671a0e6098434386710c351e56015845723f50966616825900651a7e6a591ef0aa9128e09d81390ca10bae3888643119e0bac8e680310d3d0bee32190f3027604e461686191a2e0e7c1d184a30e3e12845d7857f04f20bec06f878f81f609823adc4272356389a350c2750a711a7e92684a50dce036c069469d819a1e5c8c1816523f11a1611f907284170c2c1b383a31dda0e7c89a820a8cf31ae41ed823506cd19ae108850f19262a7a330c80f10a5082e1b5820b04c1195e61680331c16186430f865504f5148632b85bb00661a4c29091fa852b35241e1869320be0a5232bc4451c1600a2328c6b90c8b30b43499153046220621a2d10f06891836185868509360cd410882c90d1a1a1c9298e9d082e18348fc463f95322acc85d8ab88c43150c5ed85771b2e0f6c6c28ad88c1b1dd403645db86e205ec32183a304ea13941cf832f084e1a243438525237a18622c1c643084e1a1c3228f7709de160c064869c8b8732142838d910c0916d69358146884f190c213452b8aee32145448be91cd105ee0bd85ff074e000c1bd85c313fa16d4001839f0b8605ec1bd85f91416275453c852b14f9170e1d3817b0b6a0e7c2fc8edb13fe283453d89d714fe420444888430f1e21322dac5b50746000c1bd8a1e8b6b0e8c76d86c5167114ae2cf86970dfe1b343d18795119636b2284c9af16da2e743ed8c76889732cc61a8cad1976476464843e1986e1d6a1c4cc1f0c6630621a2cc2d198105ee001837b02f60d14542417b87460e7c001837b068a36cc0bd8bd31ef20e9c567417b8746000c1bd839f068a05ec2fa825b071236cc1f083a713aa0b646788fe4871336cc4b68bcf166e2e0446e830910ce1e248348bb8868b05ec2fa86a085bf))) (q (q (ReplayFast.packedGroup 6 0x4e454f8842800f02b404a806b00060c2c07c86b50c020e8c77680070402084410c823f037a0dac1b386930292105c1d5859d0aaa156c6d68a7b045243bc34c867b1e2e3102114c6a90d4e31ca0fac467173106f6287879721e103e629e80ad07460254035800301f204e429f81bd047e141c40680d9028e16542aa41bd815a333c04a806b027204ec11484d7093a000c185830903ea122488783a7242e0e8c14a823506c60d7c30284eb01be166c2ca81bd02ea0bac34b8cb3195a32ec13c8e0685d7214c87c8dbe852b141c40686050192408c7514229a21e000c335884283eb04ec09c80ad012a01ac00183a7043607d426b844906f103e60568507012a01ac0018eed000e149410d80f881af000c199820a81a70c2c77682110436086414a40ad812a01ac00180ad01a608a406b81798d6a180418583bd0689035e05686030a6e13b2056d217015a08a409184a8815b0e8c90b806b01a602b410d820101ae0bea056c53f0746485c035809500060e9c06988bb045204ec17585ff01ae145c487928709d6408c215823124f219bc2ca859b0159035e0bc869708961bfc1b6881101ae10ec61c8c3b1cc630c206bc36d07121422056c0d7015a1a5c22586ff0ab20db443283ab0a921b5c91a8ca9122915668ea844a815b02b4608442b8452147c09d809500d6000c06984eb204604e418583a720e61a1c46c842b175d145e11482eb0bfe0afa225cc3d184e1e7466142eb8452181409d8139242e22ec59d82ea84530254035800306160e8c776844b0c061ad411f836b06ce44bc0db822907c9112e069809500d6000c776821b0746485c225820105f630345ef444b812a01ac00180d31dda485c45d821b0432084410083a3078610b417dc2fb02f309e422540d382f20ccc04a806b000605e4069830b074614f430186b5041608d493585d523cd124693583e482f302540358003074e3bb41d1921703ea034c185821902f2080451a8a79181a40e20bcc6b5047e0dac1b38753036e0f9406e82cf1a2e05e430e40d380d6001c199809500d6000c1d38491000e04ec1d181390d3a30b418580d3109a19c2284cc11184e2fdc5ff86970ad21b4a13ccb7d1975034e018823103fe09e433780d2892301ac003813b0746025400181390d3a30b41d381f500060c2c1d3845922a61ad43024459846208d46524007812a000c1d381f51dda084410c8007112231321bccb550b96023c59d42418c86247c12042df979632cc5ce8b6d255a2b1a07ecda9196502b66598b9d158e31dc656826908ce3e4a035c06b01fa02b418586b909b20b7c29d830989ae382c66742df80d602b4185809505bd02b607e806b074602b41bc86030d660c2429d84d7199e0cac70543798a7e02b407e853d0aee07b42da8147062306cc3cd40ad81fa01ac1d180ad0c02180c35983090a763bd445292690ab10c262bb8bfc815b14fc04a80fd00d6304c19a821b015a14f2177c6b906d2450c37242df9dda086c18840fd81fa14fc30184ec81fb01ac04a80fd05de0c2435982df0616233c118823f068a0cd216fc3090d66180c16f434590c6230a184c53d05df025429b82ef06120c2c35c867917b64ac490b84eb1176037a184d21701fa01ac123853714760c2453c4311847e233a17dc6970db10bbe18880fd81fa180429e40fd81fa485c30088bb027604e459d821b05d7148c2e540fd8436180404a9217066a22b445d860e80d703f429d806b06161a2c1d3878305bf0e8c1bc40fd80d603f460983a70f0613b213fc82120c903f6035832b00d60c3c347868b0d2202541d383f3065221b430d88ad0ca6476a035c095074603f413f82eb05f6048c1de886308b20bbc30186b30a7627b42bb914b0ee21a4c035862309f22ff45ed85d509220d144c489ad12fe0b7c4da44918a76166c1a28a7709224aca1a2c669105a1c0c6c587d90a2e290a17dc27f01fa025419a821104320bbc359853b13da452c3a842ef81fa09fc1d186a1012a09fc30282eb84363194828833484ff03f404a92170746141c6d2910f04fe0bac09c813b153e0d143288c2d0d660bbc91980c105f50bbe2e18a1f0b06243a175c0fd0a0e369404a833508fe3bd213fc09504363194291833481fb02541d380fd024609fc1de886320561d6c28482eb0d721a4c2ce853b17b617541b582210a760bbc35c85c50d2e16543cf45c58b2a1b843118669221a20bc34c86771026176462544a9895229221bcc59517f90bae13f80fd10c60e8c90b83a702460ef43ad850905d61acc29d8bfd0af615e42f642ef94ee12442df880b0fbe2952175c69514f2292451d883b18d610fc694427f81fa02541d38139027609fc35c86790ca2109c04880c3019a254213fc0fd027604e41d3827f0d66147c29b8693185a03341bc8fae84ff03f419980fd027204ec1d19217117630b404a83a704fe190c91982eb0c3109fe30280fd0a46319207ec095066a080410d80fd0d7209fc11f824722a616746d68a5d1486213c739427f81fa025419a821b047e1c7401392650bc903f604a8335043608041d1825701fa0bbc30186b30a7609fc19391e111fa240c48385c511fd0bbe10d82010746485c50f869520e2201c3c484550dd103f604a833504ae086c10083a3074e0bbc0ea80fd0d661fe44a591e110ee0cbe19a821904220e9c6a481210cad) (ReplayFast.packedGroup 6 0x121e25e8497038111560e6924686cf2c4c44a8366889700643ca40bb903200cc6198445017612648168ca687cb0f940b5444987ae164a215c091174510a60168315046241ca1f9c0e51bb50f76283857d092906760ce8c7d1cd906760ce81a11d750f6e2b28a4c87ab0164315813c879f468492743ad8d722f6c32190f307590ef628389ed1b1d0eb63b28cc50dc101ae60d806a874f167c1a4438988762f921c2c59f0fd90b7e1e686b921aa0dec29783730caa08d416f8c0686f70dcc11b87ef218e450a1bcc0fb09e10dc68118025009a3bd2193c5bd064d071618b81c4844b0694112436f811e319a1b6c69725350d46001911e868b1aa441f433583da051c66e43339b363732197cdf90dc10ca63278f60864f10fc21d8a6e863b35742408f48861319a4259862324590bee06e878a84f3141c13c8cc085db0f1458942eba18e450c1b242df86e61a1c34783cd0cf2215215bc1b903d90a56935818884f3375c58242778ec23dfa124c49b0b5e4892114cc571886119c5f341c58d72071210dc7a103ed08661f982808423193c91b41fda54a05e20fdc3dd07a9079e2ca8ad107b61b920e2c3dd02c20dba0dec0a1097205e430e417b84ee176c18e41798caa194c06f40f98d6203e209dc1fb0cf904e61e7920881fb03f451e8503147d03f627e84fb149903e66758f3681af35946cc40d3820213ba003c0d901b60f445ee4003873e000c2fd80068047485c50f400781a6000c01186bb0616001c11b83671c9e06dc2fa921722a61754776820114f2167434a90ea81a7485c01180030d760c2c003823706ce393c0db85f522a617543468eed0a4a0804216903914f1008e001817b0d6e2ac42fa83a714560e8c90b844f0bf2034c34b802281a703f44d7849f19ae0b7a035c64f252a2e7c7b082730491001e00185f9000d008e54281bd143d001e1d1921706e2001c1d38a1f150a29e434b81bc800f17d4001c39f004604ec0358003000e14ea001c0f90d6a0c2c1d3837b0c02000c09c821920e501ae00380f902761ad4301802306f63c34069853a800f008c07c837b02760e9c35a830b0c72180c3008003074614dc0e2806100d6048c0bc8385077a035c003824504962fac27c8053097a166c2448b9b03ce07f433f8c1521362ec20fec2290cfe305484d8c5a83cf01847428c1503fa314c59982ed1f7501ae07c837b0d6a0c2c3008eed047e232c03541c581f20dec300813b0c0614dc1858023119e188411f81791dd904ee01180f9074605ec30186b3174a04ec0e2857f0376032480f41c5980a2e9209dc3a301f2008c0bd86030b2a2e92011c023038a14ea011c1c501f2008c35a860306160dec78681e7027204ec32241e781f2008c3018003038a3c341d38c5f0746079c35a830b06f63bb46a48a9f043608fc1b381f5a25e45141f241c583ce000c01183a7074603e435a860306f6180429b860d03ea035c22c859d038a271c5168a0f1fe620b47f78a32838b08440e2928b0b7e10f450841c5824608a40e28c6117220ec434b8c61188e36bc62142298d2e3c5433f885305b23fd431f41fd989e1d0447741f583ce008c1d380f906f6000c30186010a6e183435a83a306163bb4100823f22a616740fe87051b5a303c5538c0b175207d453d41fd8422170440587df03fa291c28a8a6283fb07f481c421194f6290c53a89d1142e29dc34c81f58c5220c20f3c1e70a76079c07c837b0046180c1858f0d094603e4011860303ce3c341bd860106160e9c1d186b51dda352410082510d2616746d681d514d229dc7878a1705b227420f3c00301f20dec011830b0cf214dc8bd8bdb15a1008e1d3800318be03e41bd817b0c02091c35986030746008c348868f061e0cac194886d0126126c15b8d470c3614ec311865503ce0f7c6fb807303ea23bc483843d090d07d60fa8a170d2e19fc8868bb283eb07d434b910d20e219fc3c48b491722209c62141f594ee19a4886882f0d321e245a28cab1881079e2ca888c804703e430180030c02008c00c91fb1e1a14dc22b402381f205ec359860303ce14ec01181390276147c6b78692804703e41bd817b0a760e8c0ea87f90d66180c00186010046352419a832f085a080410882571296478474e855b03ea402c03641f5848e4194311822912ce25a449d89630d5e07d2114c22919c640e44d28a691b9508a681c8957075a250a0f3c0f902f61acc001837b0c0214dc295822906660d441de902b03ce2e542d08693097a09843088b18845305ec07c86b3000614ac4a583a306f60c9c29b87f90c02180c19a821104ae2a7c1f991e10242260c346861b0c46243447c883111e1086e0b08bbb19290866118852081f314fc07c84e50005082e2338eb683cf44446f9805304c236c405240f98c0a000c10d80f8837b1534429878d0f0a115207cc5b10a7902b6906865e812b030c811406b8d6a1a12001c39f0005001e0f38dd50d25000e04a806b000603e435a8601015a0c2c00381bd0612082c10c8bea841702b404a806b000603e435a830b000e06f418486030c020e8c1058231046a218c2dd8693092205ac9358afa837b000c35a830b07463bb41088219047e06f41b58693082e10a2003c09500d603e40568007066608a400186b50c060c2c1d383a3041608d422c868d0d3e0da408788088453000c283910f1b4a)) (q (ReplayFast.packedGroup 6 0x2a42128d00d0c3a0886269866283cb29a445a8a6a83270c5c83041519a9605420c3c3a9016f485c00980b70c020b7c2fa85ff0b961a6c4f740c580be0f0a05bc6010a7d01c63958e6680270dcc00986b9079a4354175824506e6004c35c83cd21aa0bac11a8735080d004e0c9801306e6031411b83cb00e2061c294853d01f602da0c3c18702c9064e00980c5078a0bb41e5807107ee0dcc1d286bb085208dc1308201043e006c02c816523c2243c47b891109ba23ca062c013044201c41e583c90c0a13ac2f24035805a006c10f401384420dcc1d2807107d614f4176839d080e0be417482790b9a1aec11b837b0fde10a4863883d04f6059493580db032616bc0098259059241043038035089a4a7412e825110f20d8c59480c5017e0d9c0f28f89098e3e120f2c33720b2079440f875721be09c476e83831bc60a2c7a243679ed6131c7b74363866e358c6b98d45235235a2062c33706c642cc06282b31f010d8e4518d631ece0acc390427986e609e420342ed8b36088213cc2f90c0908ce1b185b0844301c429f41f3855642e2038c3a504661ad42fd81f306e610a4176860300c201c429b814107d6088409a825d04ae092c13c8e4b1c7638c4398800084f3272419e875e84430dcc03882330d6a17ec0f983cb0b620eac29b8141044247841b3890684430fe40f9c39d06e61ad42148233074a0a0403886030bf6018429b8141066e0884284837505d61a940f989e71ca623847228e3b10ba384a0f9c5370c0617ec34b81f309d227c441189e883e70e941b9860303e508ce1b980710a6e050435a84290bf60e7413c83ab074a402c119836713ce294453a88bf1cad0d9e1b985370c0617ec34b845b03e50cf627489f10c5227a2190c4e90c7a27a213cc3730c060e9424e822124d6160a110c373048a166c20341a7806e220a040c58100c20cf42d18fcc80e30e941b980710d6a15fc1e585fb044216c41b583170602180c030839d0a7609e40c6858107560fac04083ff04ba069c091813d006a0d9c4cd85f10e820c848378c5c86cf06746bd8f21240642ba040c07106e6148429d8367016e032c04040b7a046009464b408186e615fc1e5825700e21ad42fd82210b620dac18b842905da180c030839d0a7609e42c0852107920fac06f80e101021b0405b85ec86cf0dcc29d85c304c108861d2839d06e614ec35a83c90852402c2e183f706e61ad430185fb04c234cc3479073030f006c80740718d6a17ec2bf835904960e7442083cb079214ec1b983eb00e2410c0c383e5031a069c2128a60834f16048f0899b1af63c84777885b1cb5061e1d28603073a16d427640718d6a17ec2bf8359048a08fc125839d108208841e583c90a760dcc21486030cc601c406f80e1030e0d9c1f281a707d612a400f822717b112a625685bb0bda1a4c4cd851f23c10f9628384a8834f0fe42bf4187874a181c1e583c901be038403886030bf6198c1d5853b06e61ad4214839d07d6402c1f2852f030e16cc19a41878c36167429d81a70be2061c2f08ac1064a16922f7cb65080d17b621883e48aff0dcc2bf43e59f463e2482e8f4c815b02b470d40b7830e1fa41ed8a7f146e296405b8a8287b715841ed42cb85960f922f0c6a70bc1179627180de8bb71e4c210847b0846154a2ecd1211a41172e53e8a8510462a1a2e2c5a721e9163e2c787ff1a41170e35a84290a42087c9278e8e8b831a6434d8af48b4b169453d44958d7612522a6cd0309d90e1e0008387051a390a2a4c22710e5116e27489e920aa27c222ad1f90c3d07ce29b85fb05be000c22a81f30cfe1c042a48bf31c2e2ba20f9c69720e2204c2e181f30b8911562de8455093a19fc3808a1b08b5152633f87011545127635a84290bf60b7c2a6849c88ab1ad421485fb05be153416f8537073a000c0a086b5085217ec34b85bd08aa12742e09071102617142a4900b0e22160a2e2cab515722a845598385155d15262de84510402081c5788b7e893b115435a8429000613842a484e70036037c10f849c8b8727ac57c8af720922a2a2e0d0391b5a167c1c445b5892e134c66f44599a66116480c82608b67126c74e85570d121a34348883d17d20da22d8cafb20be0592254cb5f095115fe3018b65080e0914305858284f315fc13c45af844e361a2c1d0cd1e0d15fe3469227107a2c12009c2370d762e2c3f790f10026431c0b280db23fe17bc26b91ad216e14922acc1a70fd6061a2a7c50724a615fc6eb8150893b408c24e454982ca139c2a480de8a9b0e7417483f7048a004c652454987923942297c6030d1a11642904491887a1242290c6b50d1a1a448a942b7907a0adc25444458a76141c35a86030006146492983fd089a111441e8aa506d6092c2a7451998f63bfc07a901e8a2f13ec28c92108a2b141c74e8cc9203d142687885088a1f15bc9084509a18e0d9441e87e089731a5c754449188ce1ab482987d70fba156c40a84910dc102de25c80b689fb159433244f980aa11721b6c6ad06d9135e3a2846f097912e67968a2086130c2462a44498d7211221c4c5bd0c5e10fc1c444a98a0e2c12251c22d06a1127e41e925285bf14bc1e68bed17b62e2c32582df01bd127611a826083e7081c0f9449980b2087a24ace4f021e41ca164c6bb0b6610a416444918c461dca051c0a30785079e5ed86b903cd) (q (ReplayFast.packedGroup 6 0x3da40808f5f055e03ec6b1806301ea374c01b808501fe3c0407082ed1afe20047b381971d2e045c17784b110923db218bc3991eb50bbe04d828920d63d6a176c0c70192030c26484c51ed63db480b855115a2411a174c46f1ed613240808f5f055e03ec6b1806301ea374c01b808501fe3c0407080c705d221fc87e915504561624175c5d51c750ba607f8f01033606640ca81971ede3d9c7708e970b2a135466483d7082d0b963598e1b1eba1b8a13fcb7b04fd0b7e01792651dea129216bc9df144904865fa83530ede3e6409042cb952e18c42c542c9892e134c76142c1a42e29f20fec66303fa197a15fc601056f485c05a42b181ae1812058c6ab016109e635486271d7109c625a84ed0a6e1142132c9e7206a268a131c5c908a108de38d84c3011603948958727038e080c13282d71ff1026601b80e3013108c620684b101330b1440b8098845f13445f7422d8a464792109c6970b81083e56f893103862c220fac22f03e30e1c4854159803a05620f7c25d1afa174c1228d6283b315042c041c5800602da0dec003016e0e940de860303a106f61ce81bd07920f34068809301223b9466f41bd86e6000c05b8091004e024c066816508a906b67a78fa5051a37b20d3c3771bf502c605883bb1115025600c809483270d341bf411d8d2607c408e8b82830f174c26491ea82f301a404584c10e4905ae0f78003043d015602a877882cf039c1094011a16a1be429684c700220b820b0c7a103e104360d681af111903163398b188177006c4bc40a383b24382050c2c120c9027e23e847b0196344a040cde71a1a12046f2407f8a9211ea038c06300d235da02cce571a3e120472a404d855601c2019c97d1372119c4cc40299902020401480330d7214fc04f8059009a098402bc737163100ce040853f006600a430184ed0a7e148429d822d201d00ce014853f0a42180c29d86b90852015c27685af045a00cc5528193093e0daa02bc53f0052148429d86b90852112405b852500fe015c05092a306860a8c13040a180ae1ae42d78033038a064c1d4829d037901fe29d80290a7e02dc0ea860309da112435c894b0a42149421480b7095e16bc1168033038a064c30383a9050a0284130829b201a18ec03f861d02f2038405180bb018a34346b48103807e0432062c0c519a637646e38ddd02ce3702062c03904ee04340b98f0a8177358c7b78ee116e23c02051c3371c7639147258001034e347a050c29705e20b940bc8f050c39027e113813d154a2dda040c53f0bf6020429f86b5005202dc04f904b009a089c5eb409f84ae14fc29d8521014216040ea81350d6a10a428986030a4a10b4028902304ba031c0708583075644bc1898e8720e63e9c2ce85bb0206499430384af013e0e3c0c38a6924b22874535856f0b7d020605b80290a7e148430186b50a76028404083fd044e028c05d820f1ffa2dda05dc26109da0a842438daa81471ad42148603093209846d185830baa48c489a40a18d6a0adc1b2922706d60e5c743907b0aa9020604080b7005214fc29086b50852180c29d84ed0b5e08b40198aa5219a0dac0db83a103e9020605b853f0d6a10a401485210c0614ec27685af045a128c0198261219a0b045ea40299b7200a2036c793205a1b82014c02909da08dc30280c5047e091429d86b5046a08c405b85af00da0afc28f80810c1614647d7863b06b2386c34981790c263002036c2370c0a075429d84af047e092c1d082850d6a08d411880a3085a113428e8aa501021a4c2ce80bb114a0f7463d854f088a494c06f83ab00da05d4050826302c229a42df880321f20e2c47b41619a9e09dc6e340bb8d6a252c226851d00662a9405d8120818b0314276415182e63c82062c2370c0a1ad411a80b70496091411f80c5044e11ec15f860b19ca17540a88053154a22dc1b441518baa075414282a5097a2e841d08147110e05ac58281510e92480c2d181d5185e1bec4544151933635ec06a8dea818b14ec11f824b04620544051c0a30189054611b8245047e16bc23d8513016e075412584af0c0a1ad411a8231085a113440c8033154a040c0c98693074214540a8858102420d7441984b5054a027c637861304e229ac53492590c7a2872014c0290a75027e4cd8160805308dc11a8231016e1814014809f09d9094691a817109023ada119c31d1e8d07962698e1a830f3c3c77d8f0b1b8e0aa466a41619cb637ac0788f2081770d740b08fae813f027c348850b05de0f5c1d4409f8b5e1ad404083a907ae3a1c83291f90c2602ea040c8550b764a42014c029016e13b41188819046e181411f824b046a061c28f844d0a0e1ad434882b10d1a017c04f8081071e05ac3058afa810307542c080bb1a660da48f0806101020f4c4cd8c2f099a10c44254187846e1a34122824b046a11643058233059500a60c3802909d902ee189883d073500a611b86050d6a0c4c1588e87047e09141258235046202dc2d785bb0a2a02ec0f28617057e12f4029802883cb3a1c18990d30d6a0afc2c086070b3a12f4925860b0c2203842ea836907562f8c2c081d5146222a461782af14d249642ac8dad1f1233546f540bb8c0a1ad428a858103aa3a1c18982b1045a149405d842d02060944391838f0c2e0e4c637845d03aa12bc0f282719e1e3c7476c8f211e3e3c8c41282ad0992) (ReplayFast.packedGroup 6 0x16c0b38d63247213bc7b780a701de374a0b3c0e9027e1c3c3a784cd013613bc0a1c0410b1a16540e4819b1edd04fe01b822b1c75016e7b580371c7601047708107032a016c6b1803901d204fc3a6874b21fa1ecc03c817f01c2228a09fcf6b00b6358c0748ee1032a1334020809b03921634277405b9dc2133404d923909de3dbc02d85051ba5044e01b8e3b095e12dc088c4131ba503862a0900c814f1634053859b1e01029e04284c700d200dc71d80410136066c072915d03920a9c3a68b87217a06c474b852d2301016e01b8e3b007e021426380690b1a010408381a10b363c040728341080645743a58285054e1ecc0bf904f0a820e0413391ab19fa3d6a01ec52d01c1003604d8091144e3dbc01b8e3b008200342698f0110be03b40cd8ee10a8a0724933923a807706cc1c88146806f00f401d80371ed2148c20c84d7240d00de02d809b0226482c6b1803b1ba600dc071858d0082166c2ca8f011ede066c0538f6d0986103425882311dc2050c0e58111027e1f2a088c3eb02223db4246848f0a82063c15e81b31ece0fb47af8405072622820a1c0410e9a04fe87e8f7e814f1d1401e405b850a026c089920b1ac600ec6e980370b1a01042cd85951e023dbc0cd84028077026c089920b1ac6010485b80a700b63cd401d859b0b2a12dc7808f6f1eda0a8414e80e90336130c0458f5f1eb60aa48aa405b81361fc201ec03d00b63da2087d21714ad016e291805b022616547b780411a1e2d0409f84b51dc204547b68545120500f6089859b1e0216547b7819b0136482c6b180e906ce3dac034858d0082120401e80790e121c3c87e80110e9e3a5c0e5810f0eda0594677887d17b63d9c39283b912f904ce7b882af1ebd044e04d920b0266044c0ba88a30286059a0bac04111f504ce099853882cf044c04d9013114505161818d2b1cf1044e099809b0a72051408985fd203d044e0b38145088e12d4099809b0a72044c02d842d02463dbc2e485f30bfa1b242e384f50c16134c164903b1ee2386c60a8175041a07fc2ab8393028d05d63488301061e154c28d85f0828b04cc29c811300b630243648fa7065605120b3c1330a7211442fe84ec822704cc05d85390d92171c0894133813604cc29181670dda13bc88184d31ede38545ca88a30b46386c29f41678266026c26684ee826712bc2898041172a148c6b18f69007a04cc0b38f6b114625343d88713111201e46e980eb06623d7a0b3c4cf03aa0e8c2d7904082673da45ca8d6301363c0409988a3099e13d429f81438bee49e2099c0e9007a010403c870b0f5a25342208f6b08123faa049c003016e05a2020c0411e02014e04d859b03a636e43054041813601046b180531d2e05b49058e3a80a701046b180438136497c04d804f026a3cd46e9825d1ebe1ca41a78f66808306fc03981730b1238ec087804100861d8c0b2849510a1010e03981bf02ce3dbc0b98e3b0b12043c0748f6b01263b8404b85130a4607b47b488a3007a102c001813d044e014c6e9823100863db425791aa812f000c0a0409380e606fc41e8588808301cc0df81671ede05cc71d8589021e03a4345868f033e374c01b8143066e0d6c1898315061608b47b482e905d63dac1b38d01026600dc7b7819b01d208c47b6809302ea3d9c01b8f6f00c6010404b8f5b0566060204bc08504f609341428f71012e0aec86c42eb907a3b8411887451ed90ba6087822d00e6228c1138fea828701cc0df81731c761db42c440419dc23d9c7b782e91ed2016c2918143065a0c345728f350812106c02084711eda3d6c3da854512721f24303849285d3102c4348470833f01cc0df81731c7616243b68053021e0c2c09e41818706021c2b38383010e06040cf90b10ad9098e0a989f4833311ac77041679e020c746b14133907a3b8208bcfb1243503fe0ca81971dc2038641e8e96813703d407d8dd31ac60ba47bf82e9022e3dc407d8d6301fe3c0407a8dd302023d7c07080cb01921c2438590fd0f521c5c175819905da38ec1778f6f013611bc7b4866f0bc604cc210865f08123db430384b10986123a04dcd6300c600dc45183670a46016c0b38f5b0136468c79a409b84c61724257816b050a026a177cd63006e165400288a300b619bc27684af0ad6026c79a8285051217240b58f5a85d70ba408b8f7101f6358c07f8f0101ea374c0808f5f01c206641768e3b000a0baa176c70f0e9e1c2c38b870900c633a4236912b0392071c8b88f35050a0b4c7ad8615210600847b64199833606647b788c51ecd0bae7b5870f0e9e0ba408b8f7101f6358c03180ff1e0203d46e981011ebe038406382eb06ce23148c58f6685d71c240428d7f1ece23147b780110baa3a5a174c0fb1ac603fc78080c705d5045e07d8d6301ea374c01b80ff1e02038417482ed1ede0bbc451811700f20c762c48173228e38ea08bc2ef1ed613241768f6f02023d7c15780fb1ac6018c07a8dd3010a03fc78080e10e12045c40081951dc10bbe1768f6f05d23da40808f5f055e03ec6b1806301ea374c01b80ff1e020bbc3a28f6d098a12c47078ee1022e3dfa176c2e902023d7c15780fb1ac6018c07a8dd3006e021407f8f0101c2031c265819b10fe43f417688a322aa0bbe07d80ff0196031c757858885db358c780888905d716240b982ea822f1c2c38b870905d2))))) (q (q (q (ReplayFast.packedGroup 6 0x16648814011801a3c0400880e3006e38ec082803d1eda13040068f010116010404d859b09da440c0538f6f034a02947cb40118e7a358a006c05d1ed2014c0cd803d1eda00dc71d8041009600440068dd30962104c05c87190e2e157485e805b24363dac74b84cf03623aba006c05d00863dac00681351145010e054804a801b003401b8e3b00ba3da40238053033600f47b68041012205e43db90fd008500460258011001a00f47b6805d1ed2103401b8e3b008e014c261819b008202cc6e980a91ed602440bc805b0f6e43f43e4848d0872010e03c923d0086358a054c03d013602a2059c40d0962104c40b848c80b7003401e8f6d00a6130c0cd808b00d2024489e404b802200f47b6805d1ed2103402980371c763b842a2923b0e8e1f4416284af096210e46e9846b01dd004601b8e3b00ba3da40238053007a3db4020804b1dc2041c2a280110261012e02e8f6900a6066c01e8f6d006e38ec020804b0b1a02e46e9805b01d203b46b18f5f0542444202dc041006e38ec01e8f6d00a6066c02e8f690096163405c8dd300b63a5c09a80b2817312c443840b3801a00dc71d805d1ed2011c01e8f6d00a6130c0cd855b011601046b180630e4a43f469780790aa6228c2868fea80b7003401b8e3b00ba3da401e8f6d00a6130c0cd808b0082026c082805b1f2e374c2968f6b01533fac017801f0846076c207404b801a00f47b6805d1ed2103401b8e3b008e014c261819b0116026c02584ed09ea12bc2678f6b00d20244392913d0f5e1c5c2208413114604d46e9409181d203b40bf404b80ba3da401e8f6d006e38ec020804b01b606c47bb8e97020a016c6e9809101d203b46b18f5f05e64442048c0371c76041403284af001a00f47b6805d1ed2103402984c30336156c04580411f2e44f429687c91ed612347f5847d0aba15a46c391bf189101462fb85388097010402e88ff006e1d54292401183d248ea006c0111ac6003404d80431ed6344c7f5404380a614b4021401180e6017401e80111146133c23e85e30bce3dc437a83c105760ad47b388371eb5004602e80371c763da402980111ed63fac211852500060b5a008c041006e38ec02380b300f21c24153803d1eda130c04d85eb0022173474b804b1ebe014404884d30ce608840fe824681233dc431680a51465014601e8f6d036241dc0b3400d816600dc71d805d1ed2011c01e8f6d0082003474b80511ac602447b588a3025d0246153809b099e3fac23e802b19f23d9c2f182bb1ee101460068e9702ea012e04d82ad05520abc7b38f5b1ee20244041400d81720a9c01e8f6d00ba3da420680371c76011c02984c30336022c020810524361d0c39987c901fe358c0288dd300963d7c052800c8097012c0ee803d1eda093c79a81e11eb60a64054827d095e181c247400d807a3db404d82ad05520abc7b38f5b1ee20034269858d09e903fe81e870f027d029633a866f0265017602980371c76017474b80a5243640f438780ff0456358a07fc05d1d2e00dc71d8053014a486c85e874d008203fc05984790b1a00f47b6809b00a2374c25d90db09da13bc17984d3026503fe029805d1d2e029401b8e3b020a00f47b684c30336022c0208f970f8e03a40bf40a58a5a045a02ec03d1eda014c261819b011600dc71d80412336358c01c80e900ba3b840d880a50a8206448aa808f01360a9c06f84d31ee20aec15a83171ecd02962378f6b2336358c02e8ee10362023c07480371c7600e401e8f6d00a6130c0cd808b0082026c11591550e121c3c15387a90e9e037c460814309a612bc7b884ed055e19d47af405d9ac600dc71d803d1eda2dc4029405b896203c2029c05b1ede00f47b680531ed610442608069011600dc71d809b09a2165427784f5095e017445180ff0cea19bc7af8f7101da0abc89e87c90e2e123c20988a11ba6012c14e80a480bb3dbc2688595013613bc27a84af007a3db40298f6b0822130401b8e3b0976374c20987150f52123c012803d0cea19bc08988a100ba172414d816a80b73dbc01b8e3b0082026c02d81571ac600e407480790e161c5c268859509de12bc25d811082af026c012805b807a3db40298f6b082213047b4818108e6165402d80e901da3d7c39b81ee80b7134401e8f6d00a63dac26084111ed2165402d874b0e6600dc71d80690116010404d80ff227a0a9c0c78e97020a055c0ca808d045e3d9c1d981c6832b026c268803d0b2a12f4277418f8372432a0c0c03d1eda014c7b5841109821ed42ca805b8f5a1f2401b8e3b008e00f47b6809b09a213bc257848d088615042de82470b01014e04d84db0b2a13d42fc8792807b1d140298f01007a016a077c0ef1ac5010e0218e9682ff358c0bac25d1ebd0276170852d0e761ef404e4167806e38ec0d581b103323c02097d29f00f1045e2378f6a8227358c79a804121463d7a053c09b0dda440c9144051832e00dc71d810500ca039401f808b0082026c674921b022e1ccc85e903d0b1a1c5c396874d082604c409784af0962144c7b4805108a6440c2048f6f046e1bda01ec4b70226374c38c871b0e2e0214072872f217a1d3c0538ee10e8a00f2053c0e5006e38ec0a1804105b6144c29d403d807a06d42a8863a807b3dac03480371c76010404d8f6f06ce066c01e913d23020a9c74b81b1170d016e7b584cd0136) (ReplayFast.packedGroup 6 0x14f40b1921700f62c0c94e8a7d23c20a944b68997137a25ec490846705b205f2052c003006e0dfc028803b229615dc33786050a7a02948c98e151dea005c25a919b08fe0982052c0c70a7a07b470a8ef503663b248dd818281372ab443d8ac680a315dc3738d97006e2fe434492511eb206cc2a986871c36026c0c4802f00a2186c6e684e50c09014601b809b0006014204dc5770dce2fe4344839124a1025e2bb84cd09a60c8a01dc577022a00dc01d871f0a56026c04b829503d9026e04d8507012d026e01d8c851826026c3598692813700ec2bb839f006e1c7c64281150a7a04f46468604807715dc04d84e509c202743449251014a00ec37340a5813615dc27284e1013a1a242a98ec9015a000c8a581e7172a00dc23b80a5059a14f41bf804504c10276008865f17f1026e04e8bf909a6026c514409d8aee1a242a98003044e373204dc5770dca00445fc81b306de197a037c03704ea1394514405d87220c6a02ac46913b900de8a58577073a026c01b81cd15d601540e78ad901be223437286e70c9a1954344925106ae09bc01784a7056214f201bc09b074a15dc1ce80371c362fe419786e70d120f441e385530312051c273802d00ba3d5c91b82df0a7900de04d839d0aee01bc06384e7006e2e7c02e8a28806f01bc1ce8577018e2b6427584f701ea03ec273809d074a435401b80a70a7a07b41de81470db6101c6e28255242e07d44ea40a78c0215dc1ce806f018e0e8c27380fb21aa091c01b80a7028214f403c888d07ea4784483890111fe124448440a78aee0cd2037c09b074a15dc1ce914b078e234444686890aa6494403780d90caa051c76485250a7901be2bb809b229625c4052914b0136037c1d283c70aee0e7493591bb00dd029629584e50cbd027604d8577229619cc080801712e2001c29584f0813715dc1ce80db099a2b62048cea51e6d01f634d883a80a7000c0254051857e0ea2025c051125e012c021405180fa180449a40458a0e155477a8e951aa1010e0228043126e01444998053125a3b1c4944053808a14dc029408b8c520e14796866880a724dc493808b124a0244497843f00a224cc31e80528123180449b8edb1269022e93e893712521aa404586c31269022e4918091011624ba048c9230be624c404d86cb0121026e4948051126624dc49590e50bb241f2048c923125201442ed80910b5a0922048c93108ce24dc02889330c5201847e4408d8d963c72025c07d009624d2045c67f124d014e498807d0bf624d2025c9230086014c34b86b300961a04496404b9252012c29b892680fb1afc02240798d6614f2037c57709c628a4188805d866602ba02dc2d713d2119c4804055839e073409c841501bd011e3278139173e1adc02340538c0624ca028c603126a40d42ff892e80971acc248404784224a0c3888d6724e90116494865b1269010e2fd89308083295c2338a34807b00c400f821e806f135469a8f730aa900462bb8bf9059e1b92006c01100824104211847d007a003478080370136166c27a852500a101062678010807b11bc008c00d1e0200440d580370136226c013811b0232024c09040119ed60034780809b1d2e00442968b5d1edd00460218011007a3db47b580410e661f244608541008a3dbc2a28ee1001a3c040d49025031501167b5803d1eda10442608e970022012c23a80410e661f2424785a70c0e23042a08739236617340068f01013606bc02286311eb6014c0238f6700aa3b841ce8bfa80ab0fac311803d1eda33a42a390930d5e0cec42b404789be1b7c8bf40459ed600f47b6841109823a5c008804b08ea010439987c9091e169c46087392366010c01b8e3b020a01a40458ce91ee2228431a85d10c66095c79a80450dde078c02391991dc1014e0068f01035e026c673404780d200f47b6808b006e38ec0828411008a1bbc0ee800d1e0206bc26087c9091e181c46085410136011c7b381a319ce0fac1df83810319011e1cc8b12808300f47b68f6b1d2e004420884c1008600dc71d810500d20034780808b0082056c170810b252e0cdc7b78ee11ece095c79a8045008e123c3e586f303c23d6c1fc8f58808f026c0478a27007a181c023404b806e38ec082803d1eda1044260804101361ed43dc87c9207a123c0ad82e102164a5c30383371ede3b847b3808f144e011e45082531ac20e6436e813a8087011c02580371c76358c01c80111d2e041401e8f6d1ed610442608069001a3c0404580410b3601bc7b880431ede069417087430e661cec0ee87c90f7a123c23a8607114218d47cb80eb01c63d7c6e982991dad010e01b8e3b020a0034780803d1eda022c020809b00861da425d80a51ba6038c7cb921303463b847b383f903ad011e0258d6300223a5c01e8f6d1ed613040068f010a5a3dbc0d78597008e119c3b4842f19ca199c2a086cf00de02944608f7102be1f3a023cf6b001a3c0401e8f6d008210bc0238541097623046e987cb21fa2222025c0371c76358c01c80111d2e041401e8f6d1ed613040068f0100823da4451809d1ede10bc2a088c10f9643f403e4047801a3c0404d8042802300dc71d8e97020a00f47b68f6b098200347808041013612bc0088f690962374c0468047114602747b784d10b321cd427980551d45011e00691571e01004674b84af1ed620cc0088dd28087)) (q (ReplayFast.packedGroup 6 0x562d585a902ba005209cc7e30f0a0c0c1a481530696173c29a413784361682007cf3b001e0a1c6ee41338dca137c371412f85ce0bd42bd88d08243362476781711e5d04261168cb481f303e43f483db14b103de1bb8537005102fe1be801c80df02fc2324045808a01ba077c045030d03b6022822481ab011437840d3808a3d8a05fc0450ddd02ce02286ea802b011400a40aba3c2243a051c5790595026e2b08569169d022696887a10505021e36786030041005e00b8b1880cf18044ce402180ce28fc33f802080cf019c481408585b213fc3d287a31055019e53380210d9614dc0428f0d010e1fe42fd8ca10112019c5db8b2f1d322ef2044cc6316ae3a6464540678042299c3658537010a3c3404387f90bf632840e180ef0112019c526408981463c72043c5bd015d021653385370b7a021486a8d0b016502163658a670d6614dc5318697010a1a04631408594ce1fe429b8021010a2d5c2fd81531942082c645408581da299a033c15308ce2d6a031c8d51f1e2c82010ca6718d2331a007cf3b07f60a2c79f400982e6003c022809b0012066c072822b0e1e1d3c0e4858d0e161c5c20984af0e5a035401f90af0e121cfc1698085015603dc03380211f4a19d4276402184b60222007c22b0e161c5c0cd80e50e1e1d3c0e4841301aa00fc85788fb013600242c684af0e5a1c2485690b500c612fc05f85630986157c90d875d0cba04c409b800f0042048408491950b9a021c069883d1dd1048603180d5033600fc857822b0e121c2c396871708260394387874f039223ec261875d026e008425f809b0012163425780d31f49042606980899dd23ac40448f648043011434d88390fa641c417e80e5007e0a341698109063e00840938307096610d43754109826204dc084843681ef066c072822b0e1e1d3c0e48709216a00fc857921b0ece158c1d9873e815701140cd80e504561c3c3a781c90e12469401f90af209e48ec1d7855f22a9026e0cd80e504561c3c3a781c90b1a1c2c38b8413095e2c7a044c35509a90026022819b04561c2c396803f215e43f403184cb00121cfc15d808587de1e9c6848085026d021e26184c71daa108476840858d321b32022c085108a216402240858d8e011604d869b008a2274043888f0156021c44788b9010a02242ff85f7115622bc14982070b3e161c3b540ab852222ca043c08707422262043c0031126021c044838c808b22e4022809b8006224a022c04501360e7444c409b810a022433687910eb20a4c30088aa808b0e94447401d873a180c1d280f71b7217fc0de85f905f219bc27184e509d6011412b921714fa18dc811801d242e482c0558b1b080e402c30e88d309120dc413281f10135011617c80f70bf236e42ff866f09c613940908261079e18dc2ca84070ea6186c469868d008a155420b800a824306f4060861b0b7215cc31b8406823b485c4d1411ba112101a07bc0f70b3636e208bc01916dd03de07b85f90bfe0be41d28407022e05649578425093209842b9835f06b2298208bd1e1036e45941b085b081ef180c17c8257026a0e9407b8407212a045a07bc257026a0e9407b9023003a0a0430182f9022f485c54089d523ea282a07cc7e90aca03e208ac0c92289019e033926e822723d44fb812b13b10446437826c821b14dc15b40f98aba299a048c54b0122151c07c410b8c26197a050c2c30141041e131925a81ff043487b40ef81464a9a075ce811aa605bc71040b980062bda004c19b0996002205ac0b50bf602d44ac80ef01722824075895f01fe03ac4af80b90b1e282207fc56512a902e607f80b912ad03fe05480b481d703fc07540ef8c06256a075c8fb01d6254c8389067016a255466680ee81d703ac5048537016903fe34d805281d702d407580ef8c02255a075c0eb12b61a5c05a80ed8d661a02075c603016902e630080b592ba196c4aa40b386ee02be0018028815323ec29b867f11fd01be37f88650f4641c43c483b71d120fc416e806e814f1f7c41a409d81b60272052caff1629027606e83e8812f1ac40aa4075945a18042ba406f860635043fe8dfd068e132c0cd921e80bb1abc314809680a32bb402e8b0d00a21804037405180ba2c34463805100ba2c3403a86b300da2c2457e846700962b4c3fc81530d963ada045c7f91d6d01be576807516122bf4583806f1616022c5874097876e41e203ac05d0bf62c32037c05d0c062c32023c64f0d6e15c4023405d9da61a8c57e40518c020ddc014403b90c246748e440378b36028a008d217007602d401b80111b1a19648a58075030a2b4201bc011082a15dc5cf8a2906721adc26c80370366017201dc5fb0023452c2bb809700221acc446920d007613ac14f81b300dd00ee00886cb002215dc01b803b0a6e452c04b80ad00a2223404e920d15a2037c07d80a50c02114407a86b315f60e4418d842918260dac3a8823f00bd029600885770b36025c05685570076452c906888d013a037c07d8ad100a21acc57d86cb23c218042448247120e242443d88fc813b06cc3fd926a80eb000c01b83a880a3025c3438c85013900460018051012e00ec01b914b0aee01d45ed86b90a86079c00b801113da037c07d853d0a0e07b470a8ef5198204740c98bf080eb029402882cd00ea0304001803706fe166c04b803b0cde091412586050cbe) (q (ReplayFast.packedGroup 6 0x140858011004200142ff8e9b0062188c324864305820324245908f1036201c30480748063004425780050bfe3a6c03580c900620e941ce84270bf2057a035c011004200142fc82c1091617fc0ae8e9a806312bc2ff8e9b0c8604f41d6806b0062057e160868702be186209ec643095e00440b0813d0dc6227c21341618c8617fc74d86870d6e1864160815f8912057643d8074806300440bd83ad04824ac4018415b876e0d120a1cfdf1d3504de90b81428157485c0554041a42e0102097d2171519044690b88c88217485c51d40f5a42e2a1206fd21713a9032690b8a80818f485c57040c5a42e2b6a05bd21715ad02b690b8b268147485c46640a1a42e2c5a044d2171415021e90b8a868103485c4f74079a42e27f202fd217162e021c05240598a0e0082018c2730c8e234a017cef50041007e2a98020803707b40104017887201d2004c5df0bd21a4a002c537000605042ca8e1b09a6483435986e50012000c6db8005012a0de407d802e800b1654359859b1b6e386c2698003001214dc36585fb015a1804372801700220014018801f007a16dc22e8261011204dc8f08dc911e20864007401789a604041e38404800b16543598db71c36134c00180090a6e1b2c00280170bf602b4300920d0dca01d40088a3100b244944e4807900361444040826100be04dc0f380f4810313e404082891f0640641ca91c080f311740408289051a3e0c0b58232802f1acc2ca8db70dca14dc0048011201a005c00486b30b2a386c269920d0dca14dc001860108a2115c2738019005f2b4457783d90751005e70d84d30d6600c4015802f003e107420f86010bf611440568bb504b1002600b8257002e085c29b8003002e166c15181410022165435980a102c201d406286cb01460e9403c884f010230bc02c8d75001202da051c595002e14dc2cd86b30022058406280a10896028a062c00308a202ec80183a10896079c18c40a383ce028a050c0051c35022635987f917b62bea00bc08905e2022400b82a10141005e06880db002d028629b80a1018a165427886731c35031615f844a8143028435980df022204bc5ed80c509e2135c12e82bf0ff20a14051842d000614dc0a084af00ea004401086cb23c201e4054913700021f7413b88e28147000c29b81410ff201d436591e101520162044c0110d66056c15280c70146483429b80c9193e0e8404440c98856056c35982a5018e028c29b920d1c361b94008815f03f60f640448d31027a4a142788137097a00947f440a3802215ec05140c781f6031a03cc53700f22842063c5370c02057406384e708a1031e0ad85370c0601d415280110d6616342ca859b0dca09ac2fd80031c36032c06380c9050a1acc08583a1074a2bec1ef8377010230bc005819d07c6100a0afc0df152e3f120adc60302b603d20aec5fb1941056e21581350a6e004435986cb0bf609840f38136815314dc05489e681eb165407a81e509e1055e4f3811313d238644e44155802200820a3ca050256276a0a1c9fd0d62295a09fc5d502ca142c292413d8c861b8209dce9106a103e606e85b4817f0e8c05f40a789f61a6405391ec810f189c4f54067887601d2031c43d00e9008603a80670042293429b8a3f0c0217ec52e87f314bd0086033860300c6285400189e514b60084503808713f229343ed8902810f008409d8a07010e0ec4367806301f2160409e8fb905f644bc27a413b8042296c50380870762377c5264087810e45845324087810e299a010c13f13f200843628a64804304fc5318143004204ea0a1c00313ca27e40318045142904fe0319217027e299c5318a65142a050c1d089cd034e297c31487a50275050e1d5800313ca1a6c0318a1514c60e847f289cc827f485c5328087810e04ea09ec37714c902de7e08d7b09023f1a031c0630006229c05b406380c6019e90b8a6480c7018c0338537027a2d3461f87e51319018e0338537147e04f41ce8063120504f600189e48277180452e406d8cfe01d2033ca4d0276299c3fc808700ce299c043806d0c022d62036ca67010e1acc03a81530bf60df43008c8f00da082a09dca5b027627e43fb839d140d04ee2b285fb133e163c30189a0811703ec2ca901e810703ec269918680eb020c5178075011628da03aca2300ea1a5c4118a3281fb3f2c804408b98d215d2042c2d91d89020e2fd8574808b1a6c82d804480df0aac037407980f2000c4f040798bf6290c00880870c06000c0428247042601e41148c4318ae140c356859f074204f45c840799486004404280a9048e04ec1d0844b00f228145228a3d01fa0c142cf836c80f301e4036842d076a0fac041813504ba095c1258a3d1bce3e7c7a4800d01161cac16a8e668277091c52180870006084c367813b064e0e24614859f0a06119c35683a1171a04f618287ab1eea47ca09dc8b518563fcc41d8a031c0a20b43ea859d0611021600183eb0c06091c52180790bf601b4042813b117a04f4103813f08a22aac7de413f948617ec557807900da02a404581e71525022e19b81530115020e6bb80ff0b2a139c6178e1b111a020c128413d80060fac57c8a8b05b23e7c080827e810b000c0428af308ce02e209dc0790bf601b4123801100063d2412b803d006a39d47ea816100b235dc38680ff0b2a020461780091f8d0216114808517c1) (ReplayFast.packedGroup 6 0x2b7206fc00715c50376003896881b7001c5e240d7800e2cd2065c007127503263658022818b001c59840bf800e2ce205bc007179902ce0038bd08157001c5e140a58a6e008a051c0071a4d028606d80cb01ba1344050408d80461b2c0468d23025e3c6a04ec08d0045024e0118ca100620232044c0071422310c5a1804515e5021603187768043008404280a280ff1abc31285a700621eaa03bc6a70d52294a038c07f02a235ea009c55d0d5a00c48f88530800f004c003853a80c315a42b08a4e8027008c1be801310660e940118013233611bc03885230a3a0e8c29b851307d601f40f58b6509da182c1ce8271095e3c3404991e100961b2409d80611a46387c9538f1d1df6371c78f8c25020a3dfc13b84110e12080c0594061a3c2018468f8d0d14da34da030cc25165201dc384870b0f521c5c0308e570002396467988c1014a384a030c85b082637046f38de9014a2302009c01300c22e54017406180461b2c29b8013012a0e8c0438029073a0e9412e85fb04ae018405f85ef026a022400782c71ab613b2044c9d1138a270c4e589d3139e1a5c181859f0121021e300802280c301840098095038a008c29b808703b2004c930808880c3008c1d1804b0d36004c3648011121a4434311808b0dc1004e01186c90d960e8c29b80ab005e180c3008b650c163c3409f806100264784025869b013a1b84311910d1219027601185370c06182c0308087073a022601185370c062d9436580890382046c27a4089804602d41d1804b0a6e180c27686cb16ca0e9430086c9013a03e420382d1048a0cfc044405780ae008a058c3d5015a0982055c0230a6e02ac3018b6481570e8c08b81c500460e8c36583a50c020f5430185fb02b214dc05582f71be61532050cb87014102ae2c2840681473b8c27640899286251c489828f1226081c4a14087810e43744d340878ad215844c7406b863601ac89d8cf4810317ec011407d8c06008a03cc0310ad20482011c087057e000c01180870bfe037c07a80790101008e03e8022810f3a6c15b80df1fbe057a03fce5b0baa480a03ec0070a7d01ee82987c100eb00c403a40798d360b6478a406b99ea04cc0ec406794a615a467f405f808e3952020cfb3025e3ed2003c39d0006010402f81c500060104003808100d61dfa02fc00702220e7469e80a2809f35f47e1812f1f9101063008040808f347c0978e56808314dc2fd837d0006001c1f58141008239542ca859b24f2396c1d28e1f1cae131c0cd8069025e347c888825d04ae092c0008e4b1c6207cc00640418a6e02ec228837d000e000c0a083eb0b1a16542cd919b1066396c70f8d1f0002112c072819b184a07140848484800f000c00380410bf600144f489f1008e044c1ce801d009e0eec02580bf0446364c43387890fea278a027c041000e0e942fd8047000618040ab40478006001c89281c48083000c003811c8077018c43a401d828e02d2003c0070a6e371400e800706e617e429b80070bfe3a6c6e2803b0746042c0338011010e043c1d280df058248440b78803016e0e743c28d3b018900ee2728007800e166c29b8595024600ec001810f010e1aa404080410156052441e801b00fa140c02387e70a65010602081230a6e000c04084e7009e0e940a5814301bd01062ca859b024600ec29b8c0324d6042c00383a50a4e01048cd80fb0a4a2e1c02c80471a85010609180ab02ca009c049403b8802000c29b81230b2a0dcc01d883d1ee605a43b1801b0a4a036406d926b005a0384216839d074a3bc413d80df1d36001c955816f00bd00ee2ca85370246371401d85250d121a4402c8c17000e011c12f804080770dcc2ca8007024614dc28e800300763bc41d280791d3500ee29b803b0d7a17d474d85370a3a000c1d2807981be0c94040403b9806147400180790d1e01ec2fa83a5073a00ec93a8d3280f749948d0839d063101e629b851d085a1a4c0a785c701923b2474d911d003e200c7fa80f5021e09e40434047821e15a404340418242010469f816d1aad0106091812f02e603aa01dc5370192001c01d869b03a2071403c8303008217fc1d28e9b112e037a020c537010e03d429b80c90582169c33081608077000c29b8080800f14dc00180810a6e048c6e2810f02aa140c0e881c500f204dc0a9803b1d360e9406f8007008e0b0409c80410ef61efc706820100f610b403a4007874a464c29b81d1038a055406480d7021602c424580070d6e0e742278ab1011209a475340078a6e074400182c1000e01fc02080931d9900ee29b8dc503a2071403c8303021e05d43c390690756043406f8e191c220b043c0877b0d6e0e74194881d21f2022401d80c882eb14dc3be8e11074a037a0b7ce3700f105ae1f3891709e901862688cf480bf017c03040a180b2007a042c653014202143cc4075890601d20b3c46100e9058e22f8074827b118c03a412f890201d2063c43300e902c62a084aa814b15040c6402189360082050c4a1004102162be8020800f0044003401d80060072030c0a10192031405880b7025e03240628061019204bc2fa813c80c3181c02f80a1014a0b0403086a70b8a33dc0428373018d058616080411101057e001808082bb018c45a413d9f7e3a6a056c1f70b41004630180110a7d00ee182803a80d70c1418180ac8063119c03a401189ca)))) (q (q (ReplayFast.packedGroup 6 0x3dcc0b4876301b200b408c800f001208e2007c0071ee605240b487630232459409b869321ce1db400780870102417c303801302a20a8414b828507420052009c081000e1d8c08c91651ee604dc349808720be181c873876d0292004c130828507420a8c14d8015804600346f18f811ca63c6407281028027000c043803504c1003e9308007810e003c0408007003e01f400986cf14a6046c00a8c7516a218a41db811502d608847dd401582ba294a009c00f000e01f400f808100ee000c0098213004200bc0288173007e0c0c27d8031007600fc1818c9b11b60094314805d025a049c11d80150f5500be0108565005e3b1c01887d70a62018c3f38b6b10d63a7a017c03902b62d9a010c02f0042036c01cc0631d2500862b28ec700620084087402f82460214086402180c61f5a00fc07d000e1b3c009800f022e290404080770006084c04480450aca3b1c6de8b488027001c040800f002601f44848021003e26b44c88ec71349007e03b801f120a0edc01787cd132900be01884fd121900864a4893f1286251425c8940803f046c06e80f9097203d2009c00f0212001c367800f00262e548cd802f03b2007c79085690136046c1db807d02d63c6200fc013172a001c367800f233600bc0ec801f00c23aea00fc0070d9e003c009919b172a00bc0ec8081013e05b472d807d0496020c05c806702d605ba009c07d010249e400191e107fa001c367800f0c1604540b5822119ca01043a086d100e1001e040800f0006004c02980110072052c02a8b65000e31c44ca81c323c21a0c046400780ae003c02980110006007c01c8b6500aa045404080070742010c01091e1009624fc4c88e191231008609780030a3e02c2003c00f00ae014c008803916ca015408a860b025e020400381590042188c216852323c201aa02bc00f0a750156008808b010604fa01cc053003e020400780390212024a01cc00f0a760164029801109da12bc289801f006202040a58eb700aa395c08280f11bce04d46bb803904561c2c396813080ab003c29d80530022020409780030d06147c78680ad172a182c02b802104c20154003405980a602040a5801f0062004c00780031d6e01940a6815301fe024c0b681c302e2395c0288b611aee1a0c2ee824b04ba3ef41048205001a3e7c063806e80a7007c0098081001e29cc02981c314b200c403e927916ca3c72029c999001e007c040803100fa49e45b281471e39007e0098081001e007c02c8053128a00444da89a90d3620a448e83a102c2438c05a4059803e02044dc401f810229fc009808114a6016c00f8081001e32645b381c300b1016e001800f15aa055c02cc15301fe39f200fc6970296294c008800f003e237c6518b6302a60c0c75b877f0a0202f407e8163027a0494094820503f20b5416e809701a9007e0978ff30b21004e08d801f019603ac04080dd001e000c00980f5009603ec02d842d00b2008202dc0750f8a484202cc3a70aba0872010c00f00220454305812f010201640508021015a055408f8055874204ea009c0110006084c08b84fb010a043408780e100260c0c03d842d004201fc090402180220084276401f8102003c00f80d7018a02fc008814b00623adc5b281070139007e040800f02a6007c0a58eb70062047200fc00302a6336c05980ab01be02dc181859f0122029c08b80590062007c75b40438202042a01fc06d16c100965b08d2d18d9003e0409279014a000c021800500aa16340078025007e016c6bb8fb50072050c3dd87c31e3900fe00180a502820014005864102861eea012c00f00860154052800500063adc759805b02861eec005400f814a000c021811313d200144f88055001e003401280d30ba63acc75e814f00fa4532012c0a5000a16340128eb6801f04d400180c1047a090c00782a51391009609a80731f6a379c0a1803f0f76009478e816d032e23fc00b83f281a727a402d80310ba605b46e1811a8087015400180a5028200147298e03029e050c23e87bb1cae387c0cb8043026a095c12e824b000201f47188e4b001a039c8a681df01de3972021c003014a050402a8e53000a050c3dd8e1f029e11f472b8e0300be347c8f080e9008600cc2ca88331cb63094296811b14a624fc0a2816701d9015693c8003000a029402a81411c0602e468f8e5700be16542cd88331cb6478470f8b290a5a131c0218033023624fc0698144817304d4000825704ba092c7188e4b05c6003202ac9f102260edc02a4041808235ca044c0891889011608b8b4718b202e40228c5682e701b464c40259f7a00946bb416fa45e003200fc7450f26007a08fc4f503821e3a035ca53023e2642003c00700d505ae003816a80ab001c02a4023800e0852002c005004502a6054802281ef03dc01140fd81fa008a0b0c00714d503fe00380ff0045041e0038106806f001c01b415f84e2008a0acc00705ca008a0abc007041d055600381ba82a3001c6d1414f800e245a0a5cca1004505263fc8022828f001c92c4143800e0f9a09fce1b004504e600383a8826f1b2401141338d6a008a097c6b30045048e0038bc08243001c5e3411d800e286208dc0071425045e0038a108223001c4ee410f800e2f22086c007177d042e00382fe8213001c0ea40fb800e259a07cc00712d503d6003896481d7001c4b740e1800e) (ReplayFast.packedGroup 4 0x2af428b8ac8803f021c0408e3f18f232bc00f80b68047000c06f8b11151e2c0400fc2d900623e7a00ec01d002a002404380a5000605044f8801f08a2008672a806307c1007e00480a5003a000c4f88141002a021c04084af24f2006c72b8e550066466c68f8595006e20cc0af8e5b23c2000472c883d08220264709401d850a005400480870102029400183a124f2006c00789e713d213a4054801d0a1e04ac1d88110801f002400a8081002e49e400d80a5010e112c25780030282395472b80692336347c2ca80371066003c27084e71cb6387c6128001098e066c13b8a0123c20a9c67c822111c1006e00180a50282021c03189e7008e04d412e82570496004c0064017802a021c00d8063002e28e200dc009010e029422880030282020472a80198642279a00ac009014a000c0438213010200645218a45148e0ed42cf8014803300240528a4a802b1984440400981020022009c007066e392c000804d1c61003e0398b2901d212ec046400980fa00242de800700063c340144009810e002444280af000d002600380030012239c01440098012001c09980030852003c00980290032009c01580c3019a033c068809511ae477c86581d300f1004e29d80070006006c0478028801f001c0018d5900510026003800311ca00a2003c07d000e)) (q (ReplayFast.packedGroup 3 0x664f889c9067a279c4f484e900ee018c011400da4f212ec02f400b8026000c0048007014a050400e81330852021c040800b0e1a098405180f308fa0124012400b801a004c0018009014a050400e8015010e020401382610146054423e801b0016397400c89f08017000c0048007014a05040438081066e0cf415c805f0002347c71880bb01c605dc0b280370015009e00980030012001c0528141003a04cc21480870102493c01e8feb004b017c19e804e8027000c00480a502820074040813504ba095c125800d0026272419e81ac804748442cf8803100a203c41685d71d5a00c408d401f8102008c043801f1596) (q (ReplayFast.packedGroup 2 0x16000800500223c32004c0050a75000603e8009010e02940008451003a005404080030282005c00c8020800300740048007010204cc001800109c204e48a68663046a164a000c003001202940408087002a007400c8141095e004c005823f048a39747258e31001a49e4157800100360a3437e800f003d) (ReplayFast.packedGroup 0 0x324043800100120014003800301ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32379 : (runProg 6 (evenMask 217) (s32379,get4 s32379 0) p32379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h78 h84 h94 h100 h104 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s32379 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4966 u14 14) u78 78),Z864,Z864⟩,⟨(R u94 Z1644 94),(R Z5686 u100 100),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7042,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4022 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1074,(R (R Z5052 u14 14) u78 78),Z1074,Z1074⟩,⟨Z1822,(R Z5813 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2946 57),Z7194,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1235,(R Z5389 u107 107),Z1235,Z1235⟩,⟨(R u57 Z2093 57),Z6714,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3333,(R Z7413 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z623 u14 14),(R Z4857 u76 76),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1447,Z5519,Z1447,Z1447⟩,⟨(R Z2448 u107 107),Z6853,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3568,(R Z7643 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4990 u14 14) u78 78),Z917,Z917⟩,⟨(R u65 Z1698 65),(R Z5704 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u125 125),Z7074,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z289,(R (R (R Z4076 u14 14) u78 78) u100 100),Z289,Z289⟩,⟨(R u94 Z1116 94),(R Z5248 u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨(R u57 Z3020 57),Z7227,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,(R Z4782 u76 76),Z436,Z436⟩,⟨(R (R Z1311 u28 28) u30 30),Z5423,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2171,Z6740,Z2171,Z2171⟩,⟨Z3382,(R Z7450 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4880 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5580,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u57 Z2512 57),Z6893,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7691 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),(R (R Z5014 u14 14) u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1734,(R Z5755 u107 107),Z1734,Z1734⟩,⟨Z2852,Z7106,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z317 7),Z4238,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5291,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z5866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7258,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4806 u76 76),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1359,(R Z5453 u100 100),Z1359,Z1359⟩,⟨Z2295,Z6763,Z2295,Z2295⟩,⟨Z3445,Z7515,Z3445,Z3445⟩⟩,⟨⟨Z768,(R Z4903 u76 76),Z768,Z768⟩,⟨Z1578,Z5633,Z1578,Z1578⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6922 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3653,(R Z7745 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u84 Z1017 84),(R (R Z5032 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1768,Z5787,Z1768,Z1768⟩,⟨Z2875,Z7146,Z2875,Z2875⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R Z1205 u20 20),Z5350,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2058 104),Z6305,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7322 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z531,(R Z4828 u76 76),Z531,Z531⟩,⟨Z1386,Z5488,Z1386,Z1386⟩,⟨Z2404,Z6800,Z2404,Z2404⟩,⟨Z3517,Z7581,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4942 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1601,(R Z5665 u100 100),Z1601,Z1601⟩,⟨(R u116 Z2644 116),Z6986,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3715,Z7800,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R Z4972 u14 14) u78 78),Z884,Z884⟩,⟨Z1659,(R Z5692 u100 100),Z1659,Z1659⟩,⟨Z2735,Z7047,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4038 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5196 u100 100),Z1079,Z1079⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7202,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4746 u14 14) u76 76) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),Z5398,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z7420,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u78 78),(R Z4865 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5530 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),Z6866,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3575,(R Z7649 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4994 u14 14) u78 78) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5708 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2830,Z7081,Z2830,Z2830⟩⟩,⟨⟨Z296,(R (R Z4096 u14 14) u78 78),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5256 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,Z5851,Z1921,Z1921⟩,⟨(R u57 Z3030 57),(R Z7238 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z454,(R (R Z4790 u76 76) u107 107),Z454,Z454⟩,⟨(R u94 Z1319 94),(R Z5431 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2204,Z6747,Z2204,Z2204⟩,⟨Z3388,Z7465,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R Z4889 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z5592 u100 100),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R u57 Z2521 57),Z6900,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,Z7705,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5019 u14 14) u78 78),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1746,Z5773,Z1746,Z1746⟩,⟨Z2856,Z7112,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z321 71),Z4308,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5302,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z5872,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7269,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z493,(R Z4810 u76 76),Z493,Z493⟩,⟨(R Z1364 u28 28),Z5470,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6779,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,(R Z7524 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4927 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1584,Z5640,Z1584,Z1584⟩,⟨(R u116 Z2602 116),Z6939,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3663,(R Z7753 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z5036 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1776,(R Z5793 u107 107),Z1776,Z1776⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z7162,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4704,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1213 84),(R (R Z5354 u100 100) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2072 104),(R Z6409 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3263 u125 125),Z7352,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4833 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,Z5495,Z1390,Z1390⟩,⟨Z2413,(R Z6819 u28 28),Z2413,Z2413⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4947 u14 14) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1605,(R Z5670 u100 100),Z1605,Z1605⟩,⟨(R u116 Z2648 116),(R Z6995 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R (R Z4981 u14 14) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1672 1),(R Z5696 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2757,Z7057,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4056 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5209,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1895,Z5826,Z1895,Z1895⟩,⟨(R u121 Z2963 121),Z7208,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4750 u14 14) u76 76) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5411,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u107 107),Z6725,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3357,Z7436,Z3357,Z3357⟩⟩,⟨⟨Z651,(R (R Z4870 u76 76) u107 107),Z651,Z651⟩,⟨(R u94 Z1476 94),Z5548,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3594,Z7659,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1714,(R Z5723 u107 107),Z1714,Z1714⟩,⟨Z2834,(R Z7085 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4108 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5271,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,Z5857,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7247,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4794 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1328,Z5436,Z1328,Z1328⟩,⟨(R Z2210 u44 44),Z6751,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3422,Z7476,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4893 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1557,Z5613,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z6905,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7722,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5023 u14 14) u78 78) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1759 u100 100),Z5777,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2864,Z7127,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z326 71),Z4568,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5315 u100 100),Z1182,Z1182⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6057,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3231,Z7277,Z3231,Z3231⟩⟩,⟨⟨Z500,(R (R Z4814 u76 76) u100 100),Z500,Z500⟩,⟨Z1372,(R Z5475 u107 107),Z1372,Z1372⟩,⟨Z2336,Z6784,Z2336,Z2336⟩,⟨Z3491,Z7531,Z3491,Z3491⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4931 u14 14) u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1589,Z5646,Z1589,Z1589⟩,⟨Z2630,Z6953,Z2630,Z2630⟩,⟨Z3670,Z7773,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5040 u14 14) u78 78),Z1049,Z1049⟩,⟨Z1787,(R Z5799 u107 107),Z1787,Z1787⟩,⟨(R u116 Z2911 116),Z7182,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4734 u14 14) u76 76) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),Z5363,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6497,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3320,Z7364,Z3320,Z3320⟩⟩,⟨⟨Z551,(R (R Z4841 u76 76) u100 100),Z551,Z551⟩,⟨(R u84 Z1422 84),Z5502,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2426,Z6833,Z2426,Z2426⟩,⟨Z3545,(R Z7596 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4951 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5674 u100 100) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2693 116),Z7002,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),(R (R Z4986 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),(R Z5700 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7069,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4067 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1105,Z5225,Z1105,Z1105⟩,⟨Z1903,Z5838,Z1903,Z1903⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7219,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4775 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,Z5418,Z1282,Z1282⟩,⟨(R Z2161 u46 46),Z6734,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3375,(R Z7444 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4875 u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,Z5568,Z1487,Z1487⟩,⟨(R u104 Z2489 104),Z6889,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3609,Z7677,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3839,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5006 u14 14) u78 78),Z969,Z969⟩,⟨Z1723,Z5745,Z1723,Z1723⟩,⟨Z2848,Z7096,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4115 u14 14) u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),Z5276,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z5861,Z1957,Z1957⟩,⟨(R u121 Z3057 121),(R Z7251 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z476,(R Z4799 u76 76),Z476,Z476⟩,⟨Z1352,Z5442,Z1352,Z1352⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z6755,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3428,Z7495,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R Z4897 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1562,(R Z5623 u107 107),Z1562,Z1562⟩,⟨(R u121 Z2551 121),Z6910,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,(R Z7738 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5028 u14 14) u78 78) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1763,Z5782,Z1763,Z1763⟩,⟨Z2869,(R Z7131 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z330 71),(R Z4614 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R Z5328 u100 100),Z1197,Z1197⟩,⟨(R u71 Z2019 71),Z6189,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3254,(R Z7297 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z515,(R Z4821 u76 76),Z515,Z515⟩,⟨Z1378,Z5482,Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z6794,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7554,Z3501,Z3501⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4937 u14 14) u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1595,(R Z5658 u100 100),Z1595,Z1595⟩,⟨(R Z2635 u52 52),(R Z6972 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3708,Z7781,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z163,(R Z3986 u76 76),Z163,Z163⟩,⟨Z1062,(R (R Z5045 u14 14) u78 78),Z1062,Z1062⟩,⟨(R Z1814 u100 100),(R Z5806 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2935 57),Z7190,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4738 u14 14) u76 76) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),Z5379,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2083,Z6577,Z2083,Z2083⟩,⟨Z3324,Z7387,Z3324,Z3324⟩⟩,⟨⟨Z615,(R (R Z4846 u76 76) u100 100),Z615,Z615⟩,⟨(R u84 Z1431 84),Z5511,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2435,(R Z6842 u28 28),Z2435,Z2435⟩,⟨Z3550,Z7617,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4958 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u94 Z1635 94),(R (R Z5679 u100 100) u107 107),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7038,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,(R (R (R Z4967 u14 14) u78 78) u100 100),Z869,Z869⟩,⟨(R u94 Z1646 94),(R Z5687 u100 100),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7043 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4026 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R (R Z5053 u14 14) u78 78),Z1075,Z1075⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R Z5814 u107 107),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2947 57),Z7195,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R (R (R Z4743 u14 14) u76 76) u78 78),Z387,Z387⟩,⟨(R u57 Z1239 57),Z5390,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,Z7415,Z3335,Z3335⟩⟩,⟨⟨Z625,(R Z4862 u76 76),Z625,Z625⟩,⟨Z1461,(R Z5522 u100 100),Z1461,Z1461⟩,⟨(R Z2449 u107 107),Z6855,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3570,(R Z7644 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3822,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R (R (R Z4991 u14 14) u78 78) u100 100),Z928,Z928⟩,⟨(R u65 Z1700 65),(R Z5705 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z7075,Z2825,Z2825⟩⟩,⟨⟨Z292,(R (R Z4084 u14 14) u78 78),Z292,Z292⟩,⟨(R u94 Z1119 94),(R (R Z5249 u100 100) u107 107),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1914,Z5844,Z1914,Z1914⟩,⟨(R u57 Z3021 57),(R Z7228 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R (R Z4787 u76 76) u100 100),Z440,Z440⟩,⟨(R Z1312 u28 28),Z5425,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2177 108),Z6741,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3384,(R Z7452 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4882 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5586,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u57 Z2515 57),Z6894,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,(R Z7694 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),(R (R Z5015 u14 14) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1735,(R Z5758 u107 107),Z1735,Z1735⟩,⟨Z2853,Z7107,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5297,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z5868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7259,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4807 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1360,(R Z5464 u107 107),Z1360,Z1360⟩,⟨Z2308,Z6764,Z2308,Z2308⟩,⟨Z3446,Z7516,Z3446,Z3446⟩⟩,⟨⟨Z777,(R (R Z4921 u14 14) u78 78),Z777,Z777⟩,⟨Z1579,Z5637,Z1579,Z1579⟩,⟨(R Z2585 u54 54),Z6925,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3656,(R Z7747 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5033 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1770,(R Z5789 u107 107),Z1770,Z1770⟩,⟨Z2876,Z7149,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z335 7),Z4666,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z5351,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2064 104),Z6313,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7326,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4829 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,Z5489,Z1387,Z1387⟩,⟨Z2406,(R Z6808 u28 28),Z2406,Z2406⟩,⟨Z3519,Z7582,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4943 u14 14) u78 78) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1602,(R Z5666 u100 100),Z1602,Z1602⟩,⟨(R u116 Z2645 116),(R Z6992 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3716,Z7831,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R (R Z4977 u14 14) u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5693 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7050,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5198,Z1082,Z1082⟩,⟨Z1879,Z5818,Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z7203,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4747 u14 14) u76 76) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5400,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R Z7424 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z647 u78 78),(R Z4867 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5531 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2453 u107 107),Z6871,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3579,(R Z7651 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4995 u14 14) u78 78) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1706,Z5712,Z1706,Z1706⟩,⟨Z2831,Z7082,Z2831,Z2831⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4099 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1135 7),Z5258,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,Z5853,Z1922,Z1922⟩,⟨(R u57 Z3031 57),Z7240,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z456,(R Z4791 u76 76),Z456,Z456⟩,⟨(R u94 Z1320 94),Z5433,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2206,Z6748,Z2206,Z2206⟩,⟨Z3390,Z7467,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R Z4890 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,(R Z5596 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2522 57),Z6902,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3627,Z7706,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5020 u14 14) u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨Z2859,(R Z7118 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z322 71),(R Z4336 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5306,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),Z5985,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7271,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z496,(R Z4811 u76 76),Z496,Z496⟩,⟨(R Z1365 u28 28),Z5472,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6780,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,(R Z7525 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z783,(R (R (R Z4928 u14 14) u78 78) u107 107),Z783,Z783⟩,⟨Z1585,Z5641,Z1585,Z1585⟩,⟨(R (R Z2611 u118 118) u122 122),Z6940,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3665,(R Z7756 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z5037 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1777,(R Z5794 u107 107),Z1777,Z1777⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7173,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4716,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),(R Z5355 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2076 104),Z6425,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3317,(R Z7353 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u107 107),(R Z4835 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z5496,Z1391,Z1391⟩,⟨Z2415,Z6821,Z2415,Z2415⟩,⟨Z3530,(R Z7590 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4948 u14 14) u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1606,(R Z5671 u100 100),Z1606,Z1606⟩,⟨Z2651,(R Z6998 u28 28),Z2651,Z2651⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R (R Z4982 u14 14) u78 78) u107 107),Z897,Z897⟩,⟨(R u1 Z1674 1),(R Z5697 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2758,(R Z7058 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4059 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5212,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1897,Z5831,Z1897,Z1897⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7209,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4769 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z5413,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨Z3359,Z7437,Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R Z4871 u76 76) u107 107),Z705,Z705⟩,⟨(R u94 Z1481 94),Z5549,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6886,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3595,Z7660,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),(R (R (R Z4999 u14 14) u78 78) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1715,Z5738,Z1715,Z1715⟩,⟨Z2836,Z7087,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4111 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5272,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5858,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3045 121),(R Z7248 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z464,(R Z4796 u76 76),Z464,Z464⟩,⟨(R u94 Z1331 94),Z5437,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2212 u44 44),Z6752,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3424,Z7478,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R Z4894 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1558,Z5614,Z1558,Z1558⟩,⟨(R u121 Z2544 121),Z6906,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,(R Z7733 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5024 u14 14) u78 78) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1760 u100 100),Z5778,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2865,(R Z7128 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z327 71),(R Z4590 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,Z5320,Z1184,Z1184⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6061 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7280,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R Z4816 u76 76),Z503,Z503⟩,⟨Z1373,(R Z5479 u107 107),Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u125 125),Z6785,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3495,Z7533,Z3495,Z3495⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4932 u14 14) u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1590,Z5652,Z1590,Z1590⟩,⟨Z2632,(R Z6961 u28 28),Z2632,Z2632⟩,⟨Z3675,Z7775,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z3939 u107 107),Z141,Z141⟩,⟨Z1053,(R (R Z5041 u14 14) u78 78),Z1053,Z1053⟩,⟨Z1788,(R Z5802 u107 107),Z1788,Z1788⟩,⟨(R u104 Z2914 104),Z7185,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4735 u14 14) u76 76) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),(R Z5373 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2080 104),Z6509,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3321,Z7371,Z3321,Z3321⟩⟩,⟨⟨Z557,(R (R Z4843 u76 76) u100 100),Z557,Z557⟩,⟨(R u84 Z1425 84),Z5506,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2427,(R Z6839 u28 28),Z2427,Z2427⟩,⟨Z3546,Z7599,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4952 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5676 u100 100) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),Z7003,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),(R (R Z4987 u14 14) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),(R Z5701 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7070,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R (R Z4068 u14 14) u78 78),Z270,Z270⟩,⟨(R u94 Z1107 94),Z5233,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1905,Z5840,Z1905,Z1905⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7220,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4778 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5419 u100 100),Z1288,Z1288⟩,⟨(R (R Z2162 u44 44) u46 46),Z6735,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3376,(R Z7445 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R Z4876 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),Z5574,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6890,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3610,(R Z7688 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),(R (R Z5010 u14 14) u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1724,Z5748,Z1724,Z1724⟩,⟨Z2849,(R Z7097 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4116 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5283 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1963 104),Z5862,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3059 121),(R Z7254 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z486,(R Z4800 u76 76),Z486,Z486⟩,⟨Z1353,(R Z5443 u100 100),Z1353,Z1353⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6756,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3430,(R Z7502 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R Z4899 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,(R Z5624 u107 107),Z1566,Z1566⟩,⟨Z2556,Z6911,Z2556,Z2556⟩,⟨Z3649,(R Z7740 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5029 u14 14) u78 78),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1764 u100 100),Z5783,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2872,(R Z7134 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z331 71),Z4649,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1198,Z5338,Z1198,Z1198⟩,⟨(R u71 Z2021 71),(R Z6193 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3255,Z7301,Z3255,Z3255⟩⟩,⟨⟨Z517,(R Z4823 u76 76),Z517,Z517⟩,⟨Z1379,Z5483,Z1379,Z1379⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4938 u14 14) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1597,(R Z5659 u100 100),Z1597,Z1597⟩,⟨(R u116 Z2640 116),Z6976,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3710,Z7784,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4002 u76 76) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1070,(R (R Z5046 u14 14) u78 78),Z1070,Z1070⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5809 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2936 57),Z7191,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1227 84),(R Z5382 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2086 57),Z6597,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,(R Z7401 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z618,(R (R Z4847 u76 76) u100 100),Z618,Z618⟩,⟨(R u84 Z1435 84),(R Z5512 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2437,(R Z6845 u28 28),Z2437,Z2437⟩,⟨Z3563,Z7620,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4960 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,(R Z5680 u100 100),Z1637,Z1637⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7039,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R (R Z4969 u14 14) u78 78),Z873,Z873⟩,⟨Z1649,(R Z5688 u100 100),Z1649,Z1649⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7045,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4028 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z5054 u14 14) u78 78),Z1076,Z1076⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5815 u107 107),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7196,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5396,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6716,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,Z7416,Z3339,Z3339⟩⟩,⟨⟨Z641,(R Z4863 u76 76),Z641,Z641⟩,⟨Z1464,(R Z5524 u100 100),Z1464,Z1464⟩,⟨(R Z2450 u107 107),Z6857,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3572,(R Z7645 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R (R Z4992 u14 14) u78 78) u100 100),Z935,Z935⟩,⟨(R u65 Z1701 65),(R Z5706 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2826,Z7076,Z2826,Z2826⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4088 u14 14) u78 78) u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1125 u118 118),(R Z5250 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1919,Z5846,Z1919,Z1919⟩,⟨(R u57 Z3022 57),Z7230,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z443,(R Z4788 u76 76),Z443,Z443⟩,⟨(R (R Z1314 u28 28) u30 30),Z5426,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6742,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3385,Z7455,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z4883 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5587 u100 100),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u57 Z2516 57),Z6895,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3617,(R Z7696 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5016 u14 14) u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1743,(R Z5760 u107 107),Z1743,Z1743⟩,⟨Z2854,(R Z7108 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z319 71),Z4276,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5300,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z5869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7262,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4808 u76 76),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1361,Z5467,Z1361,Z1361⟩,⟨Z2310,(R Z6769 u28 28),Z2310,Z2310⟩,⟨Z3447,(R Z7522 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z778,(R (R Z4922 u14 14) u78 78),Z778,Z778⟩,⟨Z1580,Z5638,Z1580,Z1580⟩,⟨(R (R Z2586 u52 52) u54 54),Z6926,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3658,(R Z7748 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1024,(R (R Z5034 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1771,(R Z5790 u107 107),Z1771,Z1771⟩,⟨Z2877,Z7151,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z336 7),Z4676,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),(R Z5352 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2070 104),Z6325,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7337,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4831 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1388,Z5490,Z1388,Z1388⟩,⟨Z2407,Z6812,Z2407,Z2407⟩,⟨Z3521,Z7587,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4944 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1603,(R Z5667 u100 100),Z1603,Z1603⟩,⟨(R u116 Z2646 116),(R Z6993 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3719,Z7841,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z4978 u14 14) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5694 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7052,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4046 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5206,Z1088,Z1088⟩,⟨Z1893,Z5820,Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z7204,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4748 u14 14) u76 76) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1268 121),Z5401,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7428,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4868 u76 76) u107 107),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5532,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z6873,Z2454,Z2454⟩,⟨Z3589,Z7652,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R (R Z4996 u14 14) u78 78) u100 100),Z943,Z943⟩,⟨Z1712,Z5714,Z1712,Z1712⟩,⟨Z2832,Z7083,Z2832,Z2832⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4100 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z5855,Z1923,Z1923⟩,⟨(R u57 Z3032 57),Z7241,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,(R Z4792 u76 76),Z460,Z460⟩,⟨Z1322,(R Z5434 u107 107),Z1322,Z1322⟩,⟨Z2207,Z6749,Z2207,Z2207⟩,⟨Z3413,Z7468,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R Z4891 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,(R Z5597 u100 100),Z1554,Z1554⟩,⟨(R u121 Z2538 121),Z6903,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3633,Z7709,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1756,Z5775,Z1756,Z1756⟩,⟨Z2860,Z7120,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z324 71),Z4416,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5308,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6005,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7272,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z497,(R Z4812 u76 76),Z497,Z497⟩,⟨Z1368,(R Z5473 u107 107),Z1368,Z1368⟩,⟨Z2332,Z6782,Z2332,Z2332⟩,⟨Z3471,(R Z7528 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z794,(R (R Z4929 u14 14) u78 78),Z794,Z794⟩,⟨Z1586,Z5642,Z1586,Z1586⟩,⟨Z2613,Z6943,Z2613,Z2613⟩,⟨Z3666,(R Z7767 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5038 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1779,(R Z5796 u107 107),Z1779,Z1779⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7178 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4724,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1217,(R Z5356 u100 100),Z1217,Z1217⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6457,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3318,(R Z7356 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z547,(R Z4836 u76 76),Z547,Z547⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨Z2418,Z6823,Z2418,Z2418⟩,⟨Z3531,(R Z7591 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4949 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,(R (R Z5672 u100 100) u107 107),Z1614,Z1614⟩,⟨Z2656,(R Z7000 u28 28),Z2656,Z2656⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R (R Z4983 u14 14) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1675 1),(R Z5698 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2761,Z7062,Z2761,Z2761⟩⟩,⟨⟨Z247,(R (R Z4060 u14 14) u78 78),Z247,Z247⟩,⟨Z1103,Z5220,Z1103,Z1103⟩,⟨Z1899,Z5834,Z1899,Z1899⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7212,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4772 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5415,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6732,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3372,Z7438,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4873 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,Z5550,Z1484,Z1484⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6887,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3596,Z7667,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨(R u84 Z948 84),(R (R (R Z5000 u14 14) u78 78) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1717,Z5741,Z1717,Z1717⟩,⟨Z2838,Z7089,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4113 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5274,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1951 104),Z5859,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3048 121),(R Z7249 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4797 u76 76),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1338 u122 122),Z5438,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2213 u44 44),Z6753,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4895 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1559,Z5616,Z1559,Z1559⟩,⟨(R u121 Z2548 121),(R Z6907 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7734 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5026 u14 14) u78 78) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1761 u100 100),Z5779,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2866,(R Z7129 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z328 71),(R Z4594 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,Z5322,Z1191,Z1191⟩,⟨(R u71 Z2016 71),Z6077,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7282,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4817 u76 76) u107 107),Z512,Z512⟩,⟨Z1375,(R Z5480 u107 107),Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u125 125),Z6787,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,Z7540,Z3498,Z3498⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4935 u14 14) u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1591,(R (R Z5654 u100 100) u107 107),Z1591,Z1591⟩,⟨Z2633,Z6964,Z2633,Z2633⟩,⟨Z3677,Z7776,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z3974 u14 14) u76 76) u78 78),Z159,Z159⟩,⟨Z1056,(R (R Z5042 u14 14) u78 78),Z1056,Z1056⟩,⟨Z1791,(R Z5804 u107 107),Z1791,Z1791⟩,⟨(R u116 (R u104 Z2923 104) 116),Z7188,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4736 u14 14) u76 76) u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1222,Z5376,Z1222,Z1222⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6545 u28 28),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3322,Z7377,Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R Z4844 u76 76) u100 100),Z599,Z599⟩,⟨Z1427,Z5508,Z1427,Z1427⟩,⟨Z2429,(R Z6840 u28 28),Z2429,Z2429⟩,⟨Z3547,Z7609,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4953 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u94 Z1633 94),(R (R Z5677 u100 100) u107 107),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7010,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R (R Z4988 u14 14) u78 78),Z909,Z909⟩,⟨(R u65 Z1694 65),(R Z5702 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7071,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4071 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u94 Z1110 94),Z5245,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1908,Z5841,Z1908,Z1908⟩,⟨Z3018,Z7221,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4779 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,Z5421,Z1296,Z1296⟩,⟨(R u108 Z2164 108),Z6737,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3378,(R Z7446 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z4877 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5575,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩,⟨Z3611,(R Z7689 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1726,Z5752,Z1726,Z1726⟩,⟨Z2850,Z7099,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z315 7),Z4216,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5284 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5863,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z3069 u107 107),(R Z7256 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4801 u76 76) u100 100),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1355,(R Z5448 u100 100),Z1355,Z1355⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z6758,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3441,Z7506,Z3441,Z3441⟩⟩,⟨⟨Z754,(R Z4901 u76 76),Z754,Z754⟩,⟨Z1574,Z5627,Z1574,Z1574⟩,⟨Z2560,Z6916,Z2560,Z2560⟩,⟨Z3651,(R Z7741 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5030 u14 14) u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1766,Z5784,Z1766,Z1766⟩,⟨Z2873,(R Z7136 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z332 71),Z4650,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,Z5346,Z1202,Z1202⟩,⟨(R u71 Z2022 71),Z6201,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3256,(R Z7310 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z518,(R Z4824 u76 76),Z518,Z518⟩,⟨Z1384,Z5484,Z1384,Z1384⟩,⟨Z2402,(R Z6796 u28 28),Z2402,Z2402⟩,⟨Z3505,Z7572,Z3505,Z3505⟩⟩,⟨⟨Z811,(R (R Z4939 u14 14) u78 78),Z811,Z811⟩,⟨Z1598,(R Z5660 u100 100),Z1598,Z1598⟩,⟨(R u116 Z2642 116),(R Z6982 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3712,Z7786,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4003 u76 76) u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1072,(R (R Z5049 u14 14) u78 78),Z1072,Z1072⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5810 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2939 57),(R Z7192 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4740 u14 14) u76 76) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,(R Z5383 u107 107),Z1228,Z1228⟩,⟨(R u57 Z2089 57),Z6617,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z7404,Z3326,Z3326⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4848 u76 76) u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1438 84),Z5515,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2441,(R Z6847 u28 28),Z2441,Z2441⟩,⟨Z3564,(R Z7633 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4964 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,(R Z5682 u100 100),Z1638,Z1638⟩,⟨(R u116 Z2703 116),Z7040,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R (R Z4971 u14 14) u78 78),Z882,Z882⟩,⟨(R Z1657 u128 128),(R Z5689 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2719,Z7046,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z5056 u14 14) u78 78),Z1077,Z1077⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z5816 u107 107),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2955 121),Z7199,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5397,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),Z6717,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,Z7417,Z3341,Z3341⟩⟩,⟨⟨Z644,(R Z4864 u76 76),Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5526 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2451,Z6863,Z2451,Z2451⟩,⟨Z3574,(R Z7646 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5707 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2827,Z7079,Z2827,Z2827⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4092 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,(R Z5252 u100 100),Z1129,Z1129⟩,⟨Z1920,Z5849,Z1920,Z1920⟩,⟨(R u57 Z3029 57),Z7232,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z450,(R Z4789 u76 76),Z450,Z450⟩,⟨(R u94 Z1315 94),Z5429,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2200,Z6745,Z2200,Z2200⟩,⟨Z3386,Z7461,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z4888 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5589 u100 100) u107 107),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u57 Z2518 57),Z6898,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7699,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R (R Z5018 u14 14) u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1744,Z5765,Z1744,Z1744⟩,⟨Z2855,Z7110,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z320 71),Z4288,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5301,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),Z5871,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7265,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4809 u76 76),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R Z1363 u28 28),Z5468,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z6773,Z2313,Z2313⟩,⟨Z3449,(R Z7523 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4925 u14 14) u78 78) u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1583,Z5639,Z1583,Z1583⟩,⟨(R u116 Z2589 116),(R Z6936 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3661,(R Z7751 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R (R Z5035 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1773,(R Z5791 u107 107),Z1773,Z1773⟩,⟨Z2878,Z7155,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),Z4692,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5353 u100 100),Z1210,Z1210⟩,⟨(R u104 Z2071 104),Z6377,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7347,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4832 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨Z2412,Z6818,Z2412,Z2412⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4946 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1604,(R Z5669 u100 100),Z1604,Z1604⟩,⟨(R u116 Z2647 116),(R Z6994 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R (R (R Z4979 u14 14) u78 78) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1668 1),(R Z5695 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7055,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4055 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5207,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1894,Z5823,Z1894,Z1894⟩,⟨(R u121 Z2962 121),Z7207,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4749 u14 14) u76 76) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5402,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z7434 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4869 u76 76) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u94 Z1475 94),Z5545,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6884,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3591,Z7654,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1713,Z5715,Z1713,Z1713⟩,⟨Z2833,Z7084,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4103 u14 14) u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5268 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7242,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4793 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u94 Z1326 94),Z5435,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2209,Z6750,Z2209,Z2209⟩,⟨Z3415,Z7471,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),(R Z4892 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1555,Z5611,Z1555,Z1555⟩,⟨(R u121 Z2541 121),Z6904,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7712,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5022 u14 14) u78 78) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1758,Z5776,Z1758,Z1758⟩,⟨Z2862,Z7122,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z325 71),Z4562,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5312,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6029,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3211,Z7275,Z3211,Z3211⟩⟩,⟨⟨Z499,(R Z4813 u76 76),Z499,Z499⟩,⟨Z1370,(R Z5474 u107 107),Z1370,Z1370⟩,⟨Z2334,(R Z6783 u28 28),Z2334,Z2334⟩,⟨Z3472,(R Z7530 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z804,(R (R Z4930 u14 14) u78 78),Z804,Z804⟩,⟨Z1588,Z5645,Z1588,Z1588⟩,⟨Z2629,(R Z6949 u28 28),Z2629,Z2629⟩,⟨Z3668,Z7770,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3895 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R (R Z5039 u14 14) u78 78),Z1047,Z1047⟩,⟨Z1782,(R Z5797 u107 107),Z1782,Z1782⟩,⟨(R u116 (R u104 Z2910 104) 116),Z7181,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4732,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),(R Z5357 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6469,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3319,(R Z7359 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z548,(R Z4837 u76 76),Z548,Z548⟩,⟨Z1393,Z5498,Z1393,Z1393⟩,⟨Z2425,(R Z6829 u28 28),Z2425,Z2425⟩,⟨Z3534,(R Z7594 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4950 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5673 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7001,Z2665,Z2665⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),(R (R Z4985 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1680,(R Z5699 u100 100),Z1680,Z1680⟩,⟨Z2764,Z7068,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4064 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u94 Z1104 94),(R Z5223 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1900,Z5836,Z1900,Z1900⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4774 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5417,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6733,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3373,Z7441,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4874 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,(R Z5558 u107 107),Z1485,Z1485⟩,⟨(R u108 Z2487 108),Z6888,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3608,Z7675,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1720,Z5742,Z1720,Z1720⟩,⟨Z2842,Z7095,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4114 u14 14) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z5275,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1954 104),Z5860,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3055 121),(R Z7250 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4798 u76 76),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨(R u108 Z2280 108),(R Z6754 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R Z4896 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1560,(R Z5617 u107 107),Z1560,Z1560⟩,⟨(R u121 Z2550 121),Z6909,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,(R Z7735 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5027 u14 14) u78 78) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1762 u100 100),Z5780,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2868,(R Z7130 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z329 71),(R Z4600 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1196,Z5325,Z1196,Z1196⟩,⟨(R u71 Z2018 71),Z6185,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7294,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4820 u76 76),Z514,Z514⟩,⟨Z1377,Z5481,Z1377,Z1377⟩,⟨(R (R Z2345 u110 110) u125 125),Z6790,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7546,Z3500,Z3500⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4936 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1592,(R Z5656 u100 100),Z1592,Z1592⟩,⟨(R Z2634 u52 52),Z6965,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3707,Z7779,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1058,(R (R Z5044 u14 14) u78 78),Z1058,Z1058⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5805 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2933 57),Z7189,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),Z5377,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z6565 u28 28),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3323,Z7385,Z3323,Z3323⟩⟩,⟨⟨Z611,(R (R Z4845 u76 76) u100 100),Z611,Z611⟩,⟨(R u84 Z1429 84),(R Z5509 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2430,(R Z6841 u28 28),Z2430,Z2430⟩,⟨Z3548,Z7612,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4956 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u94 Z1634 94),(R (R Z5678 u100 100) u107 107),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2697 116),Z7016,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R (R Z4989 u14 14) u78 78),Z915,Z915⟩,⟨(R u65 Z1695 65),(R Z5703 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7072 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z286,(R (R (R Z4074 u14 14) u78 78) u100 100),Z286,Z286⟩,⟨Z1114,(R Z5247 u100 100),Z1114,Z1114⟩,⟨Z1909,Z5842,Z1909,Z1909⟩,⟨(R u57 Z3019 57),Z7224,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4781 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5422 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2166 108),(R Z6738 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3380,(R Z7447 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z4878 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5576,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u57 Z2509 57),Z6892,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7690 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5013 u14 14) u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1729,(R Z5753 u107 107),Z1729,Z1729⟩,⟨Z2851,Z7101,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z316 7),(R Z4218 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5290,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨Z3071,Z7257,Z3071,Z3071⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4804 u76 76) u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1358,(R Z5452 u100 100),Z1358,Z1358⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z6761,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3443,(R Z7512 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z758,(R Z4902 u76 76),Z758,Z758⟩,⟨Z1577,Z5632,Z1577,Z1577⟩,⟨(R (R Z2581 u52 52) u54 54),Z6920,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3652,(R Z7742 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5031 u14 14) u78 78),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1767,Z5785,Z1767,Z1767⟩,⟨Z2874,Z7139,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z333 71),Z4653,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),Z5347,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z6269,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,Z7314,Z3257,Z3257⟩⟩,⟨⟨Z519,(R Z4825 u76 76),Z519,Z519⟩,⟨Z1385,Z5487,Z1385,Z1385⟩,⟨Z2403,Z6798,Z2403,Z2403⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4940 u14 14) u78 78) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1600,(R Z5661 u100 100),Z1600,Z1600⟩,⟨(R u116 Z2643 116),Z6985,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3713,Z7797,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4014 u76 76) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1073,(R (R Z5050 u14 14) u78 78),Z1073,Z1073⟩,⟨(R Z1817 u107 107),(R Z5812 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2945 57),Z7193,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1232,(R Z5387 u107 107),Z1232,Z1232⟩,⟨(R u57 Z2091 57),Z6713,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3331,Z7405,Z3331,Z3331⟩⟩,⟨⟨(R Z621 u14 14),(R Z4856 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1443 u76 76),Z5516,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2443,Z6850,Z2443,Z2443⟩,⟨Z3566,Z7637,Z3566,Z3566⟩⟩,⟨⟨Z859,(R (R Z4965 u14 14) u78 78),Z859,Z859⟩,⟨Z1640,(R Z5685 u100 100),Z1640,Z1640⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7041,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32379 ok32379)
