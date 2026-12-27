import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32199 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571944439832) (lf 127557308317776) (lf 90117)) (node (lf 2885984291) (lf 9150593950447406153752) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 9150593969139103825978) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523735143) (lf 138001863344196) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268778629) (lf 112162400985142) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 119855223881756) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 1117002667207360584) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 1044909887320686600) (lf 2056381) (lf 2056381))) (node (node (lf 14027202705) (lf 136353133158520) (lf 14027202705) (lf 14027202705)) (node (lf 103366241173668) (lf 837768495193604148) (lf 103366241173668) (lf 103366241173668)) (node (lf 66526963769431) (lf 16644030584) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195173) (lf 1071938082557329428) (lf 3195173) (lf 3195173))) (node (node (lf 88520954929301) (lf 810742501127651352) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 954875283403079734) (lf 175926223028272) (lf 175926223028272)) (node (lf 1004422578034032798) (lf 138001863934020) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490135) (lf 1071946878650204196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204359) (lf 229387) (lf 936856480538820676) (lf 1204359)) (node (lf 12148056197) (lf 981883680853491740) (lf 12148056197) (lf 12148056197)) (node (lf 127557309112456) (lf 954875284074168384) (lf 127557309112456) (lf 127557309112456)) (node (lf 663601) (lf 1130534362313244752) (lf 663601) (lf 663601))) (node (node (lf 9887580933094851559428) (lf 864793392365174842) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228259887) (lf 900822191598796858) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 15436709990) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 9395961868) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 1035945571099918422) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220161190) (lf 981896881033134132) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103972048106303450790821912) (lf 1130534357481406472) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3375413) (lf 936831191771381782) (lf 3375413) (lf 3375413))) (node (node (lf 85231410240267290920763402) (lf 810731504266543128) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 9150566945342316298294) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564843680) (lf 1130500274633703462) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440993) (lf 130853024677926) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 123156845821963) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 954865381221548060) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 119859653066816) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 693629115311538184) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 102263642112058) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 13691617406) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 9150593983432754987092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326217) (lf 747685509006147604) (lf 3326217) (lf 3326217))) (node (node (lf 954846693886673028) (lf 1035951068658057312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559227) (lf 119858847760436) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029609626) (lf 1130534358286712852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309887) (lf 7231979445490303877146) (lf 3309887) (lf 3309887))) (node (node (lf 1302559) (lf 8043645190834743672856) (lf 1302559) (lf 1302559)) (node (lf 1459212463588810756) (lf 8486367067296275890234) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15168209060) (lf 1130514568553513002) (lf 15168209060) (lf 15168209060)) (node (lf 3473785) (lf 909820589123387434) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 1008905281906409524) (lf 73735) (lf 73735)) (node (lf 127555161325704) (lf 13422362652) (lf 127555161325704) (lf 127555161325704)) (node (lf 6376005711) (lf 116561655005256) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 122054918258696) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 105562445430848) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 918834391621746740) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 14362329174) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 111060607123476) (lf 3277079) (lf 3277079))) (node (node (lf 118209782161559) (lf 1138814) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115691405495) (lf 8264979114614571089974) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451407) (lf 1130496975293464602) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293511) (lf 1310808) (lf 3293511) (lf 3293511))) (node (node (lf 14966841503) (lf 8265096191712208519192) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 112162669314106) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 2056262) (lf 1908841) (lf 1908841)) (node (lf 83571943637016) (lf 114361960628286) (lf 83571943637016) (lf 83571943637016))))) (node (node (node (node (lf 286727) (lf 98965375057948) (lf 15972810840) (lf 286727)) (node (lf 11476983971) (lf 10201579544) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 136351925076026) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040902830) (lf 138002668585030) (lf 16040902830) (lf 16040902830))) (node (node (lf 13490135177) (lf 981884783653765174) (lf 13490135177) (lf 13490135177)) (node (lf 103915728511141) (lf 126452293746716) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 14228750420) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754267373756) (lf 6272586616372495335436) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 1812111379) (lf 963886877550231636) (lf 1812111379) (lf 1812111379)) (node (lf 103366241058964) (lf 8043645206227906461748) (lf 103366241058964) (lf 103366241058964)) (node (lf 66526426882073) (lf 137999447818248) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211559) (lf 738672808166719510) (lf 3211559) (lf 3211559))) (node (node (lf 720660063086346376) (lf 11543969816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691323553) (lf 112162400878646) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818520) (lf 16845635672) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359067) (lf 1071946878650351652) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 8455946251) (lf 122052099637318) (lf 1335435)) (node (lf 12148121765) (lf 1116991671687872540) (lf 12148121765) (lf 12148121765)) (node (lf 12175256455500754599946) (lf 13691781184) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 1130534363252768862) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 963872583899070522) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 112163072344128) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 136353133084792) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 855760900920426508) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 1117010364392734806) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 112162266660916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1130494775330652172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 8560289131788860375062) (lf 3522869) (lf 3522869))) (node (node (lf 837756402512576650) (lf 819738703521300504) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6644392003) (lf 1008906380545622070) (lf 6644392003) (lf 6644392003)) (node (lf 1892579) (lf 137999849930790) (lf 1892579) (lf 1892579)) (node (lf 3424615) (lf 1071947978161831974) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9463472261) (lf 136350985674872) (lf 9463472261) (lf 9463472261)) (node (lf 15637733541) (lf 1116994970222805020) (lf 15637733541) (lf 15637733541)) (node (lf 121510062301381) (lf 1008911878103760960) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147495) (lf 91268592222216) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 112163072073792) (lf 1433745) (lf 1433745)) (node (lf 1369129474381430800) (lf 14362706006) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1531272257522401300) (lf 136353669906516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 936836693356052500) (lf 3326221) (lf 3326221))) (node (node (lf 954862087250813060) (lf 1117015861950873696) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953559213) (lf 9150593965840568942644) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 1130496975025029142) (lf 14832853205) (lf 14832853205)) (node (lf 3440961) (lf 8781505947684724785178) (lf 3440961) (lf 3440961))) (node (node (lf 4228112407) (lf 7896107267041817853976) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 7822320309438543102010) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616103) (lf 1130531061228175402) (lf 61029942616103) (lf 61029942616103)) (node (lf 3219847) (lf 1071950177185234986) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 12080021515) (lf 1122439) (lf 1122439)) (node (lf 1342104577880973322) (lf 136353133035548) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 7449731147) (lf 117661166649416) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 8781505937789120135176) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473609) (lf 981894678989979720) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 9150593986731289870426) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490073) (lf 130851816718356) (lf 3490073) (lf 3490073))) (node (node (lf 7895918115861830975622) (lf 810731499300290584) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911309487) (lf 837769594705231926) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658223678075989245982) (lf 1130511268944838682) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244363) (lf 104464342777918) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454623) (lf 954846692342661144) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768226848774) (lf 116560715481146) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121032777) (lf 16846225512) (lf 8121032777) (lf 8121032777)) (node (lf 810731504870522904) (lf 130854635290686) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 548899) (lf 105562444922908) (lf 104459510792254) (lf 548899)) (node (lf 1351717) (lf 119858310889500) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 909417) (lf 138004682096710) (lf 909417) (lf 909417))) (node (node (lf 221195) (lf 12214255627) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 900818893063913524) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085556881) (lf 14362968150) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563640382) (lf 855771899526365196) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 14227767307) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 9150449850652492824628) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 16845438984) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 104463671476246) (lf 3326247) (lf 3326247))) (node (node (lf 87971199107208) (lf 7379508360984463310872) (lf 87971199107208) (lf 87971199107208)) (node (lf 869299194305052832) (lf 8043744286519220420662) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 141302345490641) (lf 1130496975964553252) (lf 141302345490641) (lf 141302345490641)) (node (lf 3539291) (lf 104464745218086) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 100067101990966) (lf 999913472794493008) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 954863182198259740) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 8043735284817523802176) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 720657313366704136) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401546) (lf 1008908580441292858) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702699) (lf 954873083708735560) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 9150548947436481200212) (lf 14698602707) (lf 14698602707)) (node (lf 3514795) (lf 1071933684510818316) (lf 3514795) (lf 3514795))) (node (node (lf 99516071190675) (lf 1008926172627337306) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414164371814629402) (lf 8486457135990288580660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12765570287405265141786) (lf 1130507969470382092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522871) (lf 91269800181786) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539877081226) (lf 7822257240352062128152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 12214845494) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1130525563401519142) (lf 15504007331) (lf 15504007331)) (node (lf 3482023) (lf 792726997603581994) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 819754097556504628) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 954868679756480540) (lf 11879620745) (lf 11879620745)) (node (lf 990906280989769924) (lf 12885934144) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800663) (lf 7010555456314998652936) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 981890281211904064) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 1117012565899018330) (lf 11879686289) (lf 11879686289)) (node (lf 120960574963860) (lf 9150566962934502342742) (lf 120960574963860) (lf 120960574963860)) (node (lf 3260687) (lf 91269397528596) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 15436177510) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244511) (lf 12080627764) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 1071941381092212762) (lf 3178821) (lf 3178821))) (node (node (lf 10805829783) (lf 900803496814116888) (lf 10805829783) (lf 10805829783)) (node (lf 14295834821) (lf 109963645616186) (lf 14295834821) (lf 14295834821)) (node (lf 108203214782563847118798918) (lf 138000521019440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408255) (lf 130853695766576) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40133852209157) (lf 98965107228724) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431523) (lf 1035944469373550620) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 981894678385999944) (lf 14027448523) (lf 14027448523)) (node (lf 140754200477928) (lf 8781532959386884407304) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10805715085) (lf 109960223506504) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 7379535397975390371892) (lf 12550824099) (lf 12550824099)) (node (lf 135254360342678) (lf 14630764634) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277083) (lf 8781505944386189901844) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 954846689523630104) (lf 1253401) (lf 1253401)) (node (lf 864796144299327646) (lf 8043645207327418089526) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025162911) (lf 1130525562596212762) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244369) (lf 1044957170078908510) (lf 3244369) (lf 3244369))) (node (node (lf 864779649745617040) (lf 9150548914451132366872) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 48933166964805) (lf 9150548933142830039098) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 1130514569895690302) (lf 136904835915977) (lf 136904835915977)) (node (lf 112160387686424) (lf 130855037943876) (lf 112160387686424) (lf 112160387686424))))) (node (node (node (node (lf 1204357) (lf 117656804573212) (lf 1044939574134636606) (lf 1204357)) (node (lf 11611185315) (lf 864790088797028380) (lf 11611185315) (lf 11611185315)) (node (lf 127557309112516) (lf 8486403099391829803072) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449944113) (lf 1130534361910591562) (lf 7449944113) (lf 7449944113))) (node (node (lf 1269899) (lf 100064618856502) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 12081004596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 941365585509941392) (lf 119860458668122) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018049) (lf 765688908372852748) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161207443) (lf 116557561708628) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 8265042163909842763828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287234073) (lf 1130517864806744072) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309867) (lf 127553416003606) (lf 3309867) (lf 3309867))) (node (node (lf 50029859676187) (lf 8264952076524132401176) (lf 50029859676187) (lf 50029859676187)) (node (lf 1153027620231053472) (lf 963870384271835190) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564942032) (lf 1130514568150859812) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3318163) (lf 114360350015526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 13691617419) (lf 1071978764487606360) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1116992771199516700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 954868682575216704) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 666607517547266056) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 1116994970222804999) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 119860459044954) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 119860995244116) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 7010456383720266088468) (lf 3211529) (lf 3211529))) (node (node (lf 117108257235077) (lf 1117012563684425818) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150620029098) (lf 117659824472116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1130525561656688652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506491) (lf 10335338522) (lf 3506491) (lf 3506491))) (node (node (lf 156132597514260) (lf 9150422813661565763608) (lf 156132597514260) (lf 156132597514260)) (node (lf 46734143692867) (lf 7822284280641524072506) (lf 46734143692867) (lf 46734143692867)) (node (lf 15637979301) (lf 16845717546) (lf 15637979301) (lf 15637979301)) (node (lf 3375481) (lf 127554758180906) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 954862086109429812) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 1116998268757737500) (lf 96768164659336) (lf 96768164659336)) (node (lf 990906280989720716) (lf 1117004871196672072) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130775) (lf 107761266884616) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433759) (lf 12886040640) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 1409150) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 126458199326806) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 792714904183635988) (lf 3227925) (lf 3227925))) (node (node (lf 100615582834835) (lf 16643981319) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823350956063) (lf 918836590779252790) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701915) (lf 1130525562327777302) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162439) (lf 11812470832) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 13691453464) (lf 12819095707) (lf 12819095707)) (node (lf 13758931077) (lf 981896881435787322) (lf 13758931077) (lf 13758931077)) (node (lf 1071984270166999206) (lf 1130525564072607792) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539327) (lf 909823887658270768) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205138888510980100) (lf 864791193341919286) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 14362001436) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 126457259802696) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 1071931485487415304) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 123158993625184) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 8264979113515059462196) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106603593) (lf 1117015861346893920) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440925) (lf 936830092259754004) (lf 3440925) (lf 3440925))) (node (node (lf 48929945329673) (lf 1035911484024258584) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 138000119103530) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424597) (lf 11006574628) (lf 3424597) (lf 3424597))) (node (node (lf 8265006124671624741008) (lf 119856968712216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120453641) (lf 119859250413626) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040041) (lf 1130531062570352702) (lf 2040041) (lf 2040041)) (node (lf 1008889888475185176) (lf 15570108486) (lf 1008889888475185176) (lf 1008889888475185176)))))) (node (node (node (node (node (lf 155653) (lf 11542953995) (lf 130855843250256) (lf 155653)) (node (lf 2886000675) (lf 1008889887871205400) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1008908579568877626) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735087) (lf 1130525565414785092) (lf 8523735087) (lf 8523735087))) (node (node (lf 13490004101) (lf 954863185621057590) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059301) (lf 15033171996) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223433) (lf 981901280690258004) (lf 6510223433) (lf 6510223433)) (node (lf 2105565) (lf 1071931485487562760) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252833928) (lf 136353133191288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103366241173652) (lf 7379562419573154644020) (lf 103366241173652) (lf 103366241173652)) (node (lf 53332287348761) (lf 1130480481410842632) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227941) (lf 693636811892932630) (lf 3227941) (lf 3227941))) (node (node (lf 84122774184073) (lf 112161730002968) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 963882482657837110) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 16845635654) (lf 1843297) (lf 1843297)) (node (lf 3178841) (lf 909817290588504100) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 1138716) (lf 114355115524166) (lf 1335431)) (node (lf 1482917) (lf 1008905279020367900) (lf 1482917) (lf 1482917)) (node (lf 1044949476249731208) (lf 981896881838440512) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047094321) (lf 138003608223832) (lf 7047094321) (lf 7047094321))) (node (node (lf 9887580933094851559428) (lf 900822189115768890) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 981886984891613242) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 126457528434790) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 127552744914956) (lf 3195139) (lf 3195139))) (node (node (lf 46731190509587) (lf 1035945571368353878) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 1008918478797406260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103972048137830297584074776) (lf 1130485979237498892) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3391797) (lf 8191291199919214952470) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897410068490) (lf 6863008534118911098904) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644342851) (lf 981884782781349942) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214430625952) (lf 16845684774) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3490145) (lf 855775194571587622) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 123156846174304) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 981886979388424220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 9150566950839874437184) (lf 114912724082829) (lf 114912724082829)) (node (lf 1126035161941164210) (lf 10738532360) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187979) (lf 102263910547514) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 981901278542774356) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522515988) (lf 1008922873220038740) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178765) (lf 10738630676) (lf 3178765) (lf 3178765))) (node (node (lf 954862087250813074) (lf 15033491552) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685107381) (lf 9150566944242804670516) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 1130488178931875862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 105563317338136) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 105565599039546) (lf 117111478853827) (lf 117111478853827)) (node (lf 15570862244) (lf 1130517867088445482) (lf 15570862244) (lf 15570862244)) (node (lf 3506553) (lf 936842186887659562) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 1035926879402246196) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 109959619084316) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 9150539933640156676168) (lf 7449747535) (lf 7449747535)) (node (lf 1117028512710705334) (lf 127552476479496) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1140957193) (lf 112163608911944) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 7822239241346715402292) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1117010363788755030) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 114359142055956) (lf 3293463) (lf 3293463))) (node (node (lf 118209782145171) (lf 136348502573176) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405487) (lf 8486340043499488362550) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451359) (lf 1130500273828397082) (lf 69825364451359) (lf 69825364451359)) (node (lf 3342663) (lf 14899478622) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627843104918) (lf 8486457120597125791768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687883331) (lf 7896161328929044070458) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032807) (lf 16845979722) (lf 8121032807) (lf 8121032807)) (node (lf 83572212072472) (lf 12751405118) (lf 83572212072472) (lf 83572212072472))))) (node (node (node (node (lf 548875) (lf 100064618266652) (lf 127558247841886) (lf 548875)) (node (lf 12013887651) (lf 98967589650460) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 12483280954) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040706222) (lf 16845045830) (lf 16040706222) (lf 16040706222))) (node (node (lf 7379382255801213173892) (lf 1008906381149601846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 16643981340) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 1117009269511618644) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826975227999) (lf 7010456379322219577356) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1812127763) (lf 981901276328181844) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 8265006135112823734324) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1130493675550572552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 91269531746326) (lf 3227943) (lf 3227943))) (node (node (lf 720660063086346376) (lf 1116987275789402136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 141300197744817) (lf 8043735279319965663286) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556818512) (lf 138003608764510) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391835) (lf 93469628776486) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 9329164316) (lf 127550328864838) (lf 1335443)) (node (lf 11611185285) (lf 98964502642716) (lf 11611185285) (lf 11611185285)) (node (lf 1486230763019452426) (lf 1117004870659801152) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 679987) (lf 1130534363923857512) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 981886982408585274) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 12886310976) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 8043744303011894837332) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 8781505939988143390732) (lf 3293443) (lf 3293443))) (node (node (lf 46731190509573) (lf 117656804900950) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 7896161325630509187124) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 1130496974353940492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359031) (lf 10738679834) (lf 3359031) (lf 3359031))) (node (node (lf 981871590588432522) (lf 7084387477402337886232) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 126456051843126) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1130514568285077542) (lf 1859779) (lf 1859779)) (node (lf 3457383) (lf 936839987864404006) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 136350985707640) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 102263037575196) (lf 11879637129) (lf 11879637129)) (node (lf 114912724033677) (lf 126456722931776) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 747672310840082440) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 954868683179196480) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1117010366875762774) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 14228111444) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 87970863054868) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 123154363039840) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1008905281033994292) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 1130500273559961622) (lf 14832853197) (lf 14832853197)) (node (lf 3506497) (lf 84668301492250) (lf 3506497) (lf 3506497))) (node (node (lf 6375596055) (lf 8265042148516679974936) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 7896107285733515526202) (lf 14295802051) (lf 14295802051)) (node (lf 57731273252903) (lf 1130534359763107882) (lf 57731273252903) (lf 57731273252903)) (node (lf 3416479) (lf 11811733552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 12080734260) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 13691240476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 9150548940839411433544) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 882780298453483528) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 1035937874518523976) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 9150404814656219037748) (lf 12550856883) (lf 12550856883)) (node (lf 135254830145746) (lf 126458467762266) (lf 135254830145746) (lf 135254830145746)) (node (lf 3522841) (lf 7453340371076686266388) (lf 3522841) (lf 3522841))) (node (node (lf 7896026202252887867526) (lf 837753097467166744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911309471) (lf 918839889314185270) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195735) (lf 137999044624410) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293515) (lf 1044949473497514064) (lf 3293515) (lf 3293515))) (node (node (lf 123705863905425) (lf 8043744270026546003992) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821735768159698950) (lf 9150539925943575281722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 16846274670) (lf 16712016103) (lf 16712016103)) (node (lf 819738704125280280) (lf 13153910852) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960223064092) (lf 909831584239665214) (lf 77978150488493595035746308)) (node (lf 160531180961796) (lf 1409052) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912455598217) (lf 7896107289032050409536) (lf 114912455598217) (lf 114912455598217)) (node (lf 909393) (lf 1130517869235929162) (lf 909393) (lf 909393))) (node (node (lf 352267) (lf 12214951990) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 112162267037748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085524113) (lf 1035947774753685594) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563509310) (lf 87970326183948) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 1117009264881107028) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 864790092957876276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972287513) (lf 1130507969201946632) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162411) (lf 10066903062) (lf 3162411) (lf 3162411))) (node (node (lf 87971199090824) (lf 7822230218754297856024) (lf 87971199090824) (lf 87971199090824)) (node (lf 1153027620231151792) (lf 8265105215404137693238) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025113761) (lf 1130500274499485732) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162463) (lf 107763280150566) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1089541) (lf 102266124582923) (lf 1044949469739286608) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1008906378532012060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 8265096213702441074752) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 81372987424776) (lf 2023635) (lf 2023635))) (node (node (lf 918828891447050372) (lf 1035930177937129530) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702695) (lf 13423181896) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 963886876946251860) (lf 14430134467) (lf 14430134467)) (node (lf 3547567) (lf 82473304375316) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235091) (lf 14630469643) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414164371814563866) (lf 116560312827956) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610379350171) (lf 137998105100300) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359035) (lf 7010528444612839030810) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 7896044216647034552344) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1116992771602710582) (lf 15235375299) (lf 15235375299)) (node (lf 15638225093) (lf 1130531060959739942) (lf 15638225093) (lf 15638225093)) (node (lf 3359091) (lf 792726998811541546) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 864790088797028363) (lf 11074117765) (lf 11074117765)) (node (lf 15637815461) (lf 981890277923356700) (lf 15637815461) (lf 15637815461)) (node (lf 936861435992506508) (lf 1116998269160849472) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 792708307113869320) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 1008911876090232843) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 15033794656) (lf 12953460881) (lf 12953460881)) (node (lf 117112082825364) (lf 981902374967394390) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293455) (lf 93468420816916) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546404981246148614) (lf 1117019160485757030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823350956091) (lf 1116991672091082804) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 137998776188950) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 11141382182) (lf 3195205) (lf 3195205))) (node (node (lf 12819112095) (lf 954875281389813784) (lf 12819112095) (lf 12819112095)) (node (lf 13490495621) (lf 9150485882748046737466) (lf 13490495621) (lf 13490495621)) (node (lf 108203214782563847118798886) (lf 1130514568956166192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3441023) (lf 855780692129726512) (lf 3441023) (lf 3441023)))) (node (node (node (lf 40133852274697) (lf 98964502642699) (lf 40133852274697) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 14227767324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 123158724870216) (lf 14966989007) (lf 14966989007)) (node (lf 17181909238) (lf 936823494653034504) (lf 17181909238) (lf 17181909238))) (node (node (lf 11879456909) (lf 109960491941960) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 918836590645035060) (lf 12550824083) (lf 12550824083)) (node (lf 135254830145686) (lf 1117012562812010586) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293467) (lf 936830091722801172) (lf 3293467) (lf 3293467))) (node (node (lf 13745439023113) (lf 963853888912588824) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144299262110) (lf 8265006136212335362102) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245099727) (lf 1130534358689366042) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342673) (lf 91270471270436) (lf 3342673) (lf 3342673))) (node (node (lf 1008894837821472912) (lf 963853891597418520) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 40136939708425) (lf 963872583295090746) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016103) (lf 1130517868430622782) (lf 16712016103) (lf 16712016103)) (node (lf 954846692946640920) (lf 13959299142) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1335429) (lf 119856096296988) (lf 1071961172301512766) (lf 1335429)) (node (lf 12148056227) (lf 900818886352863260) (lf 12148056227) (lf 12148056227)) (node (lf 114362699776136) (lf 109964048269376) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449747505) (lf 138002668650576) (lf 7449747505) (lf 7449747505))) (node (node (lf 1400971) (lf 100064014286859) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 1116991675178090548) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 15034056800) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17248821441) (lf 792710506137124876) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 8486403092794760036404) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 137997836812296) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178801) (lf 855766397270605846) (lf 3178801) (lf 3178801))) (node (node (lf 50029725442067) (lf 8486313005409049673752) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620096835744) (lf 8265123229802647207990) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1013431976714698912) (lf 1130525563267301412) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342687) (lf 11140792358) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630585349) (lf 116559776374868) (lf 1071984262045827160) (lf 4630585349)) (node (lf 12282290339) (lf 100064014286876) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300426) (lf 117660629778496) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 82472499068936) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 1116994970222805003) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 123158993928288) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 9150566961834990714964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227913) (lf 693635712381304852) (lf 3227913) (lf 3227913))) (node (node (lf 117110136316053) (lf 119855828156506) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029082) (lf 9150548929844295155764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 1130534357749841932) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522875) (lf 114359544709146) (lf 3522875) (lf 3522875))) (node (node (lf 156132597514252) (lf 837753102030815256) (lf 156132597514252) (lf 156132597514252)) (node (lf 11953868501719538221060) (lf 7896071256936496496698) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15571108036) (lf 1130507971483648042) (lf 15571108036) (lf 15571108036)) (node (lf 3408249) (lf 130853293113386) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 963869285364187188) (lf 13221798021) (lf 13221798021)) (node (lf 127555161342116) (lf 105561572507676) (lf 127555161342116) (lf 127555161342116)) (node (lf 1695823) (lf 7896161336625625464904) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 9127378952) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 1116998269764829248) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 6863008549512073887796) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 9150621006130030886998) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 8560081965106489327636) (lf 3162391) (lf 3162391))) (node (node (lf 118207768879251) (lf 16643981323) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216705591) (lf 7822257256844736544822) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 1130534358420930582) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211591) (lf 12751994942) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 1117004867975446552) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1008918479200059450) (lf 14295801989) (lf 14295801989)) (node (lf 1108013067185963174) (lf 1130531061630828592) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 83571943604235) (lf 936845485422542896) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 9740205143286557491204) (lf 900819990092513334) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 1008926169741606940) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040845519) (lf 1035937873914544200) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 936823495189987336) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 123158993305611) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856916) (lf 8486340042399976734772) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882133) (lf 136354877866086) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490077) (lf 8560226080294565445652) (lf 3490077) (lf 3490077))) (node (node (lf 1261056275853262868) (lf 10200776728) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 864791192469504054) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708973726) (lf 138000521756720) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3490133) (lf 130852890460196) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453030032) (lf 9150566928849641881624) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57730333745223) (lf 9150566947541339553850) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908937) (lf 1130534361105285182) (lf 1908937) (lf 1908937)) (node (lf 1035911486239457304) (lf 15972810822) (lf 1035911486239457304) (lf 1035911486239457304)))))) (node (node (node (node (node (lf 286725) (lf 11543863324) (lf 14898937944) (lf 286725)) (node (lf 11208532131) (lf 126454038577176) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 126456320278586) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503584176538181550126) (lf 1130534361507938372) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268844169) (lf 954863185889493046) (lf 10268844169) (lf 10268844169)) (node (lf 95119232770189) (lf 123153758814236) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 1008922878454530132) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105533) (lf 81373255860236) (lf 2105533) (lf 2105533))) (node (node (lf 1204243) (lf 13691314302) (lf 1204243) (lf 1204243)) (node (lf 99517749035156) (lf 918839889179967540) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426882121) (lf 1130485978969063432) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326245) (lf 10738647062) (lf 3326245) (lf 3326245))) (node (node (lf 88520954929289) (lf 954857689203769368) (lf 88520954929289) (lf 88520954929289)) (node (lf 21475369008) (lf 981896881167351862) (lf 21475369008) (lf 21475369008)) (node (lf 53332690018385) (lf 138002266587210) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227993) (lf 936838888352776228) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597575) (lf 136348770959388) (lf 999913472794427462) (lf 1597575)) (node (lf 1351813) (lf 1035926877187244060) (lf 1351813) (lf 1351813)) (node (lf 1663051) (lf 1008918479602712640) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 138004682096728) (lf 974931) (lf 974931))) (node (node (lf 1206973497100812292) (lf 900822189384204346) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3154468903) (lf 12483657786) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 16644669560) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 130851279847436) (lf 3219847) (lf 3219847))) (node (node (lf 29139004497941) (lf 14362001419) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 13691682868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794139) (lf 137999447851020) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 999881586957287446) (lf 3424565) (lf 3424565))) (node (node (lf 120409073901723) (lf 7084369463003828371480) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 8486511180285328752694) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1130507971215212582) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 8781505954281794551846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 1409035) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 1008908577555300380) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849541) (lf 981890280339488832) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 87970057748488) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 900825487650652224) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 14228488276) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 126458065109076) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195149) (lf 855771900063236116) (lf 3195149) (lf 3195149))) (node (node (lf 7822230218758660702340) (lf 15033171979) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685107373) (lf 981883683269722164) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 137999447932950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375425) (lf 855768597501820954) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 864774699795087384) (lf 4228112411) (lf 4228112411)) (node (lf 13490495683) (lf 9150449853951027707962) (lf 13490495683) (lf 13490495683)) (node (lf 1892455) (lf 138000118513706) (lf 1892455) (lf 1892455)) (node (lf 3539321) (lf 999892582073565226) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 12080021511) (lf 319495) (lf 319495)) (node (lf 10994520702000933650442) (lf 126457528238108) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 954873080621727816) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 130851011411976) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 954873081225707592) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 8043600170231632674868) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 8486511200076538052698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326231) (lf 9932832788) (lf 3326231) (lf 3326231))) (node (node (lf 118209782210711) (lf 136348771008632) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372719) (lf 102266795671606) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364418639) (lf 16845586458) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162443) (lf 15570567272) (lf 3162443) (lf 3162443))) (node (node (lf 106113677910169) (lf 116558433779736) (lf 106113677910169) (lf 106113677910169)) (node (lf 98530627489893313900199942) (lf 8043735281518988918842) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 16846028880) (lf 7047274569) (lf 7047274569)) (node (lf 94568201642008) (lf 122058542137406) (lf 94568201642008) (lf 94568201642008))))) (node (node (node (node (lf 286739) (lf 100064886702108) (lf 130856782774366) (lf 286739)) (node (lf 15235113123) (lf 13691617308) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874249) (lf 1116994970625966138) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 138003608223814) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1138699) (lf 1008906378532012043) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 1032220) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 116561923784788) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438225983) (lf 693631314334793740) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 1008922873824018516) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 8486367063997741006900) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 1130494775062216712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 765694405930991638) (lf 3260711) (lf 3260711))) (node (node (lf 87971199107220) (lf 6862999526919656341528) (lf 87971199107220) (lf 87971199107220)) (node (lf 106115557105825) (lf 116560447045686) (lf 106115557105825) (lf 106115557105825)) (node (lf 193520556769360) (lf 138004682506350) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440987) (lf 96768163708966) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 98967589650443) (lf 936859779073704010) (lf 1597587)) (node (lf 12148056197) (lf 837769590141796380) (lf 12148056197) (lf 12148056197)) (node (lf 1486237360290619402) (lf 112163071967296) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1666396739890462770) (lf 76974940848136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 918813498284261508) (lf 981886982677020730) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468967) (lf 1116998272247857216) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 8265105231896812109908) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 936825694213242892) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 117656200593419) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 8043735278220454035508) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1130500272888872972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408183) (lf 855771900465889306) (lf 3408183) (lf 3408183))) (node (node (lf 981886983952621706) (lf 7379535382582227583000) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161584323) (lf 1035927978309894198) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1130517866820010022) (lf 1859747) (lf 1859747)) (node (lf 3285391) (lf 999890383050309670) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 11543756811) (lf 11074084997) (lf 11074084997)) (node (lf 15637815463) (lf 900825483422728220) (lf 15637815463) (lf 15637815463)) (node (lf 121510062301325) (lf 1035933475868033088) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 8781397851398063046664) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 954868683447631936) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 1035947772606201946) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 1117009264277127252) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 1044923084413141012) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 123153758814219) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 126455917625396) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 16845553686) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 936833390794637338) (lf 3522881) (lf 3522881))) (node (node (lf 6375858207) (lf 109961363914776) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 8043681238323460374586) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 16845766704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359103) (lf 11811881008) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1368199) (lf 1116991671687872519) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 981901273039798300) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 963880279876485192) (lf 7449731143) (lf 7449731143)) (node (lf 206716307046488) (lf 7674728314962298044424) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5436219409) (lf 13422911560) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 819754096684089396) (lf 12282388643) (lf 12282388643)) (node (lf 122060220809366) (lf 1035947769519194202) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195163) (lf 855765298966937620) (lf 3195163) (lf 3195163))) (node (node (lf 7896026205551489900678) (lf 864774695634042904) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084410014100092207262) (lf 7822284278442500816950) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195727) (lf 1130514567479771162) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178833) (lf 127554087092312) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454617) (lf 8265105198911463276568) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 954865384040333370) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1130511271360757822) (lf 15638257865) (lf 15638257865)) (node (lf 837753102903230488) (lf 13154058308) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1106053) (lf 116557292929052) (lf 936853182003937342) (lf 1106053)) (node (lf 11611185315) (lf 819754091852234780) (lf 11611185315) (lf 11611185315)) (node (lf 128106595131529) (lf 8043681241621995257920) (lf 128106595131529) (lf 128106595131529)) (node (lf 909361) (lf 138002265997386) (lf 909361) (lf 909361))) (node (node (lf 614411) (lf 1116992772206690358) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 954862088592457780) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1008921229322191048) (lf 14631403610) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884026638398) (lf 738667310608580620) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403111059) (lf 116557293273172) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 7822320306140008218676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865689) (lf 137997836664840) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195179) (lf 10067050518) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 7896017195049270280216) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151776) (lf 8486466144289054965814) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890896033) (lf 16845668388) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244383) (lf 11140644902) (lf 3244383) (lf 3244383)))) (node (node (node (lf 872488965) (lf 105564659515403) (lf 1071971067906162768) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1035927976698888220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 116561118134336) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 666607516339306504) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 12482723851) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1117002670294368328) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 8265123246295321624660) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 675621313871790100) (lf 3383707) (lf 3383707))) (node (node (lf 117110136283283) (lf 14630871130) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414162721943142426) (lf 9150539922645040398388) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 1130514566540247052) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391803) (lf 792718202718519322) (lf 3391803) (lf 3391803))) (node (node (lf 1279038238836817932) (lf 8043618169236979400728) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1017928978064244931) (lf 7379562422871689527354) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15638225061) (lf 1130534359494672422) (lf 15638225061) (lf 15638225061)) (node (lf 3391859) (lf 11409080362) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 900818890580885556) (lf 13221601413) (lf 13221601413)) (node (lf 15637717129) (lf 1008911876090232860) (lf 15637717129) (lf 15637717129)) (node (lf 990906280989769868) (lf 1035940077903855688) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798679) (lf 8781442887394336833544) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 1035933476740448320) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 15436447846) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990909030104334484) (lf 123159664394326) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326223) (lf 8560054943508725055508) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279848181766) (lf 1117019160754192486) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956087) (lf 7084387493895012302902) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034775) (lf 1130514567211335702) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227973) (lf 11409817642) (lf 3227973) (lf 3227973))) (node (node (lf 14966595743) (lf 981896879154085912) (lf 14966595743) (lf 14966595743)) (node (lf 14295867589) (lf 900822188511789114) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365787996386) (lf 1130517867491098672) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3473791) (lf 8781505959779352690736) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9739988966106397196292) (lf 98965375664180) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 1117009263874179100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 9150593976835685220424) (lf 16040730831) (lf 16040730831)) (node (lf 16712122600) (lf 74772696842248) (lf 16712122600) (lf 16712122600))) (node (node (lf 14026940557) (lf 117661435486294) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 7822257255745224917044) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 136354475212896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3375389) (lf 81369766608916) (lf 3375389) (lf 3375389))) (node (node (lf 48929945346069) (lf 981868287690506264) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144030826654) (lf 8486367065097252634678) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099679) (lf 137999716450340) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375445) (lf 8781397866791225835556) (lf 3375445) (lf 3375445))) (node (node (lf 1008911880453079192) (lf 8265123213309972791320) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 48933703852103) (lf 8265123232001670463546) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 138001460691006) (lf 15638257865) (lf 15638257865)) (node (lf 963853892201398296) (lf 720966) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 1597573) (lf 123154631229468) (lf 107758045675588) (lf 1597573)) (node (lf 12148121765) (lf 112162266054684) (lf 12148121765) (lf 12148121765)) (node (lf 1044949476249731208) (lf 9150485886046581620800) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 860241) (lf 1130525566220091472) (lf 860241) (lf 860241))) (node (node (lf 1663115) (lf 100064887291958) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 981884785868357686) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 1117015866581385312) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303889002688) (lf 104463000387596) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 109963242962996) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 1130525561388253192) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211569) (lf 855766398478565398) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 98966247473176) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8486484158687564480566) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 1130534359360454692) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375457) (lf 122056931524646) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 117659288002646) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 864793387331960860) (lf 12282355879) (lf 12282355879)) (node (lf 981896882577490058) (lf 963875881829974080) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 84671522357256) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 1116994971498381370) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1671340) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 981901275455766612) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 8559982885914686996500) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283269) (lf 119855223881739) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150619963546) (lf 8265123228703135580212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 137999447916564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244351) (lf 10335485978) (lf 3244351) (lf 3244351))) (node (node (lf 1279038238836817932) (lf 918839887300919320) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1459205866317692932) (lf 8043645209526441345082) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15571108004) (lf 1130511270018580522) (lf 15571108004) (lf 15571108004)) (node (lf 3424633) (lf 855777393594843178) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7231862348606289805445) (lf 981883684142137396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127554490237064) (lf 954873077803057180) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436465227) (lf 8043735289215570313288) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 114358336749576) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695919) (lf 1116998270033264704) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 7084369478396991160372) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 1035945570495938646) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 104463537258516) (lf 3211543) (lf 3211543))) (node (node (lf 100615985504407) (lf 16644137080) (lf 100615985504407) (lf 100615985504407)) (node (lf 96114251527134608588390430) (lf 7896044233139708969014) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909938767) (lf 137999447965722) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227975) (lf 1310790) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 7896161310237346398232) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 13691732026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365787996326) (lf 1130534360165761072) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 105562444922887) (lf 1071953475720118320) (lf 105562444922887) (lf 105562444922887)))) (node (node (node (lf 9740205143287027277830) (lf 900819990360948790) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292645) (lf 14630469660) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065200842) (lf 136352864600136) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2105595) (lf 8560226073697495678984) (lf 2105595) (lf 2105595))) (node (node (lf 11879587985) (lf 1671179) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 102266661453876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603545) (lf 15436071014) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522845) (lf 999880487445659668) (lf 3522845) (lf 3522845))) (node (node (lf 1261056275853262856) (lf 1116976278524887064) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028272) (lf 8265042165009354391606) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 2056352) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539285) (lf 8781505953182282924068) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 981868290106933272) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 981886981804605498) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016073) (lf 138001863196740) (lf 16712016073) (lf 16712016073)) (node (lf 10201686040) (lf 13556711498) (lf 10201686040) (lf 10201686040)))))) (node (node (node (node (node (lf 548869) (lf 98965106622492) (lf 15570108504) (lf 548869)) (node (lf 11476967587) (lf 136349643374616) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1035930177333149754) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040902862) (lf 138002265882694) (lf 16040902862) (lf 16040902862))) (node (node (lf 13490069641) (lf 963870384875814966) (lf 13490069641) (lf 13490069641)) (node (lf 103915460059277) (lf 15435874332) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436416017) (lf 1035944476218802260) (lf 5436416017) (lf 5436416017)) (node (lf 1810621) (lf 675616915825278988) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 13691347070) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 7822284277342989189172) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106505241) (lf 1130488177992351752) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162407) (lf 87970997272598) (lf 3162407) (lf 3162407))) (node (node (lf 88520954912905) (lf 981879286968041496) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691421873) (lf 13691699254) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315920) (lf 138002669240400) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277145) (lf 999889283538681892) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 9060728860) (lf 1044949469739221062) (lf 1204363)) (node (lf 99517413499013) (lf 12080021532) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081278531) (lf 1035940077366984768) (lf 50033081278531) (lf 50033081278531)) (node (lf 974899) (lf 1130531064717836382) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 112162669420602) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 1116994973712973882) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1671294) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 7453340366678639755276) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 14362435670) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 1117004869854494772) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 1071939182068957206) (lf 3506485) (lf 3506485))) (node (node (lf 120409073868947) (lf 100065759117336) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570650179) (lf 123157516910646) (lf 5570650179) (lf 5570650179)) (node (lf 6913024035) (lf 1130511269750145062) (lf 6913024035) (lf 6913024035)) (node (lf 3539297) (lf 8781532975879558823974) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630814725) (lf 1409163) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 12482723868) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 9150593972437638709312) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 8781388844198808289288) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 112163072041024) (lf 1302673) (lf 1302673)) (node (lf 4362477585) (lf 1117009267364134996) (lf 4362477585) (lf 4362477585)) (node (lf 1531270608053633044) (lf 1035944470984310868) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 87970862907412) (lf 3244301) (lf 3244301))) (node (node (lf 954862087049461892) (lf 15033524320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 123157382692916) (lf 12953559221) (lf 12953559221)) (node (lf 15101305051) (lf 1130494776001740822) (lf 15101305051) (lf 15101305051)) (node (lf 3408193) (lf 8191210137324945391642) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 7822320290746845429784) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 864793391492759610) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 1130525563669954602) (lf 61029942616135) (lf 61029942616135)) (node (lf 3187075) (lf 1044928579018358826) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (node (lf 1342097980609806346) (lf 1671196) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6375989323) (lf 8265105225299742343240) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264484952) (lf 855758701897170952) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957261) (lf 963880280480464968) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 8264961099116549947444) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424537) (lf 127553281785876) (lf 3424537) (lf 3424537))) (node (node (lf 6715326495144419672198) (lf 94568200765464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691372703) (lf 9150422830154240180278) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 1130507970409906202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195211) (lf 15973220462) (lf 3195211) (lf 3195211))) (node (node (lf 123705863954585) (lf 9150539907251877609496) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217785703672605851654) (lf 8265096210403906191418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 16846143582) (lf 66527500755017) (lf 66527500755017)) (node (lf 94568200732683) (lf 127556100358206) (lf 94568200732683) (lf 94568200732683))))) (node (node (node (node (lf 548883) (lf 102258473926663) (lf 130857453863016) (lf 548883)) (node (lf 8338730055520019054755) (lf 116559775957020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 918844288031850560) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407076245678) (lf 138004279394374) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 106507) (lf 1008906381418037302) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 136347898544156) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 981902380201885782) (lf 123709085556937) (lf 123709085556937)) (node (lf 1720444884563640414) (lf 10738565132) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 1008922874092453972) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 105565196386356) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 1130500272620437512) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309863) (lf 792716003695263766) (lf 3309863) (lf 3309863))) (node (node (lf 84122707067016) (lf 7084360455804573614104) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197630113) (lf 954863185017077814) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212113) (lf 1130494776941264932) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490139) (lf 792724799788285990) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 100067101294603) (lf 1071967769371279434) (lf 1597603)) (node (lf 1368103) (lf 864791188308672540) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 7896161332227578953792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056439) (lf 5682263782215928414216) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 1008908580172857402) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 112163609215048) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 1044912086343942156) (lf 3449251) (lf 3449251))) (node (node (lf 83418980732527781374738436) (lf 1008926169741606923) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414164371814629418) (lf 8265096207105371308084) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 16845471756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424567) (lf 87971265708058) (lf 3424567) (lf 3424567))) (node (node (lf 981886983751221386) (lf 918836588765986840) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235326147) (lf 136351656640566) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 137999850078246) (lf 15504007363) (lf 15504007363)) (node (lf 3309935) (lf 1071947978161979430) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221568645) (lf 819754097288069172) (lf 13221568645) (lf 13221568645)) (node (lf 15637733513) (lf 112163071459356) (lf 15637733513) (lf 15637733513)) (node (lf 121509793800333) (lf 136352327729216) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 96766150443016) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 963875882433953856) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 14631141466) (lf 12953460909) (lf 12953460909)) (node (lf 120960574963908) (lf 119861129461846) (lf 120960574963908) (lf 120960574963908)) (node (lf 3244303) (lf 8560027921910960783380) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 15435874315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 136351522422836) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 1130507970141470742) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1044919782925336602) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 9150485864056349065240) (lf 10805829787) (lf 10805829787)) (node (lf 13758963909) (lf 8265042167208377647162) (lf 13758963909) (lf 13758963909)) (node (lf 65427854647335) (lf 1130507971886301232) (lf 65427854647335) (lf 65427854647335)) (node (lf 3383707) (lf 127555160834096) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 1116991672695062580) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1008922871206674460) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 8265123239698251857992) (lf 7449862223) (lf 7449862223)) (node (lf 140754200477928) (lf 882780299661443080) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 9731940489) (lf 1117002667811340360) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 7084387492795500675124) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 136354072559706) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 8560145015501272629268) (lf 3244315) (lf 3244315))) (node (node (lf 7896026205551422750854) (lf 900803493189877784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144299327662) (lf 7896071254737473241142) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025162959) (lf 1130517866014703642) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211601) (lf 130852622024792) (lf 3211601) (lf 3211601))) (node (node (lf 123708011454609) (lf 117657945423896) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 8043744288718243676218) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908967) (lf 138001460543550) (lf 1908967) (lf 1908967)) (node (lf 900803497418096664) (lf 127556503011396) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1138821) (lf 116557561364508) (lf 999903577189843006) (lf 1138821)) (node (lf 1351843) (lf 837768490630152220) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 8265042170506912530496) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944145) (lf 1130525565817438282) (lf 7449944145) (lf 7449944145))) (node (node (lf 1155211) (lf 1116992772475125814) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 981883686356729908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8265082710607389065360) (lf 1117012568046501978) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018081) (lf 91268860657676) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013723795) (lf 116556688949259) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 8043681235024925491252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 1130514566271811592) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244331) (lf 122055857782806) (lf 3244331) (lf 3244331))) (node (node (lf 32437673631771) (lf 8043591147639215128600) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445602264933595480224) (lf 117659958689846) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345375905) (lf 1130507971080994852) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277151) (lf 111061815083046) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 109962706092043) (lf 8781695128555888640080) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 12214255644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 9150539929242110165056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 7674512142180183867400) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 12483387450) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 117661435789398) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 8486484175180238897236) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 84672327663636) (lf 3178761) (lf 3178761))) (node (node (lf 99516071190661) (lf 1117012563415990362) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 954862085505450036) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1130517865075179532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440955) (lf 104463939911706) (lf 3440955) (lf 3440955))) (node (node (lf 1279038238836817932) (lf 102264782405656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 918839889582620730) (lf 1613893) (lf 1613893)) (node (lf 15235326117) (lf 1130500274902138922) (lf 15235326117) (lf 15235326117)) (node (lf 3252619) (lf 11409227818) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 112162266734644) (lf 11074183301) (lf 11074183301)) (node (lf 15637815433) (lf 12885426204) (lf 15637815433) (lf 15637815433)) (node (lf 990904631520952460) (lf 13691846728) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 104462731952136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 12885426187) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 16644407416) (lf 1466419) (lf 1466419)) (node (lf 120960574849172) (lf 9150593984532266614870) (lf 120960574849172) (lf 120960574849172)) (node (lf 3195157) (lf 96766955749396) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 126452897923174) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956079) (lf 7379535399074901999670) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034767) (lf 1130517865746268182) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342661) (lf 93469226500138) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 1008918476918358040) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 954875283671515194) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 138000521166896) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506559) (lf 1071953475719970864) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760533807327459983364) (lf 837769595309211702) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654346) (lf 116556688949276) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 1008916276150272072) (lf 14966972619) (lf 14966972619)) (node (lf 17181909224) (lf 1044909887320539144) (lf 17181909224) (lf 17181909224))) (node (node (lf 10805715081) (lf 119860458774618) (lf 10805715081) (lf 10805715081)) (node (lf 29140480991253) (lf 8043618184630142189620) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 15033417824) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391773) (lf 999880487445512212) (lf 3391773) (lf 3391773))) (node (node (lf 48929945346057) (lf 1008889885857382424) (lf 48929945346057) (lf 48929945346057)) (node (lf 860289795624386718) (lf 105565330604086) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973774) (lf 137999850668070) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391829) (lf 11006427172) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453079184) (lf 8486484142194890063896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874311) (lf 8486484160886587736122) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 1130525565012131902) (lf 16712016073) (lf 16712016073)) (node (lf 981868290979348504) (lf 14898937926) (lf 981868290979348504) (lf 981868290979348504))))) (node (node (node (node (lf 1138823) (lf 229383) (lf 1071964470836248644) (lf 1138823)) (node (lf 1417381) (lf 954862082686615580) (lf 1417381) (lf 1417381)) (node (lf 127556839309448) (lf 900825487046672448) (lf 127556839309448) (lf 127556839309448)) (node (lf 860209) (lf 1130531063778312272) (lf 860209) (lf 860209))) (node (node (lf 1155085) (lf 864793392096739386) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 12215222326) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229187940496) (lf 123158993551456) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162371) (lf 9395814412) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1008923970718318603) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 9150485879449511854132) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103971162662587912732344344) (lf 1130531058946473992) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244337) (lf 909809594007109654) (lf 3244337) (lf 3244337))) (node (node (lf 50031738740763) (lf 9150395792063801491480) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 119858981978166) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 1130496976098770982) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408225) (lf 127554489745446) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 117659287601163) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 112162668757020) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 7010456377123196321800) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 102263037575175) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 136353133461624) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 123159530176596) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 738678309751390228) (lf 3293449) (lf 3293449))) (node (node (lf 810731505810817156) (lf 119856096591962) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 8486484157588052852788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 1130494775867523092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277119) (lf 127553684439066) (lf 3277119) (lf 3277119))) (node (node (lf 156132597465100) (lf 7822284261949826400280) (lf 156132597465100) (lf 156132597465100)) (node (lf 11953868501719538221060) (lf 8265006138411358617658) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 127558517031076) (lf 138000118366250) (lf 127558517031076) (lf 127558517031076)) (node (lf 3449251) (lf 1071950177185087530) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 1008905281637974068) (lf 1105927) (lf 1105927)) (node (lf 127555161342088) (lf 1008916274136809500) (lf 127555161342088) (lf 127555161342088)) (node (lf 5436465223) (lf 8265096218100487585864) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 9127526408) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 105562176995392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 7379517383576880857140) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 136353804124246) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 9932685332) (lf 3227927) (lf 3227927))) (node (node (lf 118208171548823) (lf 1032203) (lf 118208171548823) (lf 118208171548823)) (node (lf 96114251522628260181950494) (lf 8043618185729653817398) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 1130494776270176282) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260743) (lf 13959954512) (lf 3260743) (lf 3260743))) (node (node (lf 14966579351) (lf 8043735262827291246616) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 1117004870257147962) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365720846502) (lf 16845881406) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 117656804573195) (lf 12751257662) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 9731907717) (lf 112162400952374) (lf 9731907717) (lf 9731907717)) (node (lf 103915728511147) (lf 1117012562409111580) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 13422805064) (lf 1712209) (lf 1712209)) (node (lf 2056413) (lf 999873890375893000) (lf 2056413) (lf 2056413))) (node (node (lf 14027071633) (lf 1671307) (lf 14027071633) (lf 14027071633)) (node (lf 169328347742228) (lf 9150422829054728552500) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348809) (lf 1117019159881777254) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178789) (lf 1044916484390453268) (lf 3178789) (lf 3178789))) (node (node (lf 1261056275853246472) (lf 83571339657240) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475369022) (lf 109963377180726) (lf 21475369022) (lf 21475369022)) (node (lf 1008928926440472734) (lf 138001461280830) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359063) (lf 8781532974780047196196) (lf 3359063) (lf 3359063))) (node (node (lf 2617548835) (lf 123155503644696) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 123157785346106) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1130517868833275972) (lf 1957999) (lf 1957999)) (node (lf 1116976279532273688) (lf 13959364688) (lf 1116976279532273688) (lf 1116976279532273688)))))))
set_option maxRecDepth 524288 in
private def p32199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c060516981821b2c36786a10d521adc3ae8d1f9a3e01e28b3c7b70eb90a161428276a2cb1c3c3cc8760a2c701940338da8a2c308d48afc1fd04f545761018234a2b7136c6eb51598b9a0e941f55117812e19e488b5157874a138c1f551538c0233c28a5c0650cf608cc88581fd1b6e0aec13d510f8e121a9438a82669a5f11b46e84619874a149c21741b1813206c2004cdeb0cf60afc00481c106e60ddc18d8dcd0cfa1a041cd81c10cf2186482b910f229518660e0861b1aae070c8878d6e801337ac8a986192266444c15f806d0cf635f40e9837306ee0c6c6e68d2f06f219e4004845b08c611bc42380df01fe07bc2be8e1c8013024c0728008a2ab11b470651538c3244cc8898db8a2a319e4231846f1b86415c6e35123820a042c8918d60a29f01d4001814e8e3b1f2438e46198c32074c6be514d8f6e1b7a8a4c4e31a9944f636f90fd8f6e1b3a30cc2bf21f643f404b913d00da37ac340867d0cf60dcc1bb80df06f20e6c18d910f0cf218648a4914b20ae45340e1861b1aad453630d8d6ea29745146b881cb1a8545160e181c71ab1186630c8dcc9a3f001c1f34619a282116c00480e9048e092430c8d1e80130a8c16491090e36002403186a1228a35228a0c0910126358287ec2bf012e44f40368deb0d0219ec31d8639052243f48a0837306ee0de418d90fb01be443c881811d1b7235346e68d650552070c048845b012e18e431b8063221203b40748de51a22012423880af2106112c1da51499ac6070c6a55103812e440a36dc7c70db545068a08dcca28f01d4883c0c1220e1ada8a0cdeb057e025c89e81d303b2078406d8681052245028a2c71304cd450e2718156a283025c33c861b1bca450488b8de28de31eb437851418cf22b3c6ae913f8a4e362a87ec01b0d020afc04b913d052208ec87e80aaa1f71a0433e867b018e03c487d513d8cf6082413d513b8b8a0faa888d10b06f20c2c1b751058cf244148848e212202444289cc1c3029d44de15f8324a12b0b2484a8232a26b1f1c38351338d0219ec14a829901360aec898c20704f544be33c8447088638447028e2100ce117c1cf83ef225638a423b857d0b02160c26c905ea25b1f1c3ac512b88be019c0e380c10d961b3c35086a90eda1d74244855507c944a637687c90d99449e0e9867b056a44961c48372a1ff18ec317806b00da0c9487f512383b243da890c0530155447e0868166a23b1b843d6870ca237053c03a91198db61f1c35b46d78f921b5a889c67b0136444a88bc4430875420604e9080a22b1c3c06086ad0da506c633d86790361444e15d8276a223415c714510f8cf619e4886c0990359442e1018232836304540d851098592030438d91078f8e1b2a882c0ed05921c6c35086cb0182117c708510380a202aa880c46b1c2143fe33d80d301aa0dda87ec67b018e03241bb50fb87360dca87cc6470d2241268248666a1ef19ec33c904b813206c21b8c64720950dbe1b880d906dd43d633d82c30c1e036c1b950a98a2e120c2f490a8a1e70f34398c551099d1ace3598730a187430c39950f18be219ba877c4c30ef619ac358c6b10f85437e86f87cca1db0cc4315852aa1d7058419250e9833a06e2873c77b05b61ac439382faa1cb191c34950e385f643863dd87238f961c8a86fc6b50f7219aa86ec2c506f9436e25184c2a1b319541f084e4a1af0b8c18150d58cb642ea869c62b05f54346323866aa19f1de426150cd894a14aa865c6530d2543261bf83150e8a1cae3e7872aa18f0b941814725894e14aa357c72506fe1abc3a450c58f9a430e3e78720a1830b6417d50bf8112108285ec13b060542ee34c8672a1731be43bcc7bf0ef11e263c487cf0de942de07f839a8dd31ac437450b58f1e1e9439c50b38f9e1e22858c6af0e5e0c523bfc7cf0efd42be37c90ad8f7e1c92139c2bb04e542ae15c8274a153199c853c587093f1ef43df87a0892b1254065849ea14b128c26050a3803200b41ee509f8d061a1c2a6909ea1431a0c343854f213f07d40f981d3072542761a38300a137060484cc10d027d39ce7398e7b07ee39d284bc6970ced39ce2048e7d07f639ca84ac70721271f1c38d433f8cf60d1419f50918cf60cfa847c3490d1139de06580db03e5102620483f51ced423603480f7030e022a845c75f21131eb4370508786860b94180508583aa15f2841c0d101ae00c2840c477087d41fe07b81d1030a07c283ec47b01bd12ee08984baa0f7153c22a50798c6218f4277507788e607542bc50758d3219da839c6570ce941c607b81d1030a07ca3c9c7c70f2541be0c0906d821a0502835c54f08b107ee06280d303ed07d60fd80c703e92ab65568345178941a62c9906788e61272832c0d903ed418e33d8c0aa0c30e3407e82d4a0bf0f9482ec4890eb21f1c3b6505b856e1832279c4f30c6613b22c8c5970b2a1a222c7c5910b1e1a2282cc473093a031c2be457b9a2e149c68e422d813a0eac11645778af6036c2bb505783aa164c239857ca0ab01a407d8413011508b62208471086d086e180822d043600c2829c20904e5414631c904f8a9e1a22249c48d0926037a826c6470bb6177c2f085ff209719a434890498f72411e3e787cca08b192c284866aa087046c0d550418c9a19aa81fc4ad095e00c2197c2e1069e0cba81ec2090572090a64ec4831939) (ReplayFast.packedGroup 6 0xce90b8311061a35bc0858061074e08d438787990ec20ea46f8846700650ea606d80cd0cf210fc6f7839d09c611ac1f543a781b603641bdc5c50c1e37ec2e68dee806702440e080610da61aac06080e900660dec0098747074e0ea43dac7cb0f6a18b290bcd6f0382018490b82330e1e1e64371814f02ee37d290bc0db01b2450e15691428dc3368c0a580db01b219ec8c0836f061601bc15691fc80df01840a581c100de1b8290acdf72302362a6c4c14b0c7618bc1a6832921f51c3618782ab02960704030806f03aa1b866c4814f0dc21eb4386914ea42735c40ea8d5ca3f7154c0a5862f0cf618e45b4855f09de2d725dec6790cf647ec1a7835517f92dc633c867b16e231141ad8bbca41b01849064033818e03340198035007634c49098dec9adf0364066867b03fa080c6b75213889602b2908c06100f9483e26c85830aed483601c8074a417171430752099b9647046ce5207854e0a746e75205855e372a89dc0db01b2034c06686791be210fc6f7802f073a138c89d8242a407138c5f9520187e60f9a8a7c0d9019a19ec88582332237457c6bc46bf80c21afc3cc870f04660034002911a8d7f018435f86e3229d47fe2379100a1fb43f411b51fd8c1636328fdc6790cf62e8c1a98b5ea3f303041ae873f8da21eb439f51f79af247046ba51f5832a06b28f9d14d0ddd44c60ee83209b2719ec6c98db7013644c28f7d1ef1ae5470610391c0a3e31d741f251ef865a372a3aac7b70ea947b61588d9ea3d71d0c3b14281812e19ec1408276a3d30adc3055171a2e203028f3c6cd018144a619680c1225206828f2cdb7065a373a8f1c09b239547868e68384a38319ec04d827d04f136268e08d88a3bf018407180a100ee47768c986c6829f042c0a751db865a09928ecc4a70aaa14aa8ebc2b506e547560498264a3a70d4c1be51cb8cf6472a39ac7cb0e6947463a186c8a243025c079828b2241473e0f685a2a39b1ef43a451cb84120ae413d51c9a38e26745998127144d471e8e38125025229ca8e3c9e5025a25ea8e2c71900261e6435551c39ab21a346ad51c19a8a05dc68451bf894a145487746b18d621dea8dec49f0b1146b63238668a34b1f443c5c7cb0f151ef63df87bc8f031e043d287d68eef1f2c3bb46a185b60bea0d6d1a50d4235940d68ddea287182c6fd4d6f84f636ea0d6c1b11ade1a0433c867d0cf6450c8d681ad21e946b631d862f0645450e31d862f22670c8c87dc3790cf6470c8df9062a127424c16450f58cf6470c5e14d6f8d02026c04b8295108d1dae032867b221608cc8af8d608d43469433d91a922f61a848ca83728d4346948a18d6321ea357c14f80650ed644cc04b917b23521a0433e867b06f243fc87d839b03a60ddc06f830b08f211d46b68d6f012a03b435082c91ac21c7c13d87b703fa1c2c11951a58c7618bc33d91bd235247046b281b1235a07641b98325059e08fc30491a515a947068de91a90c7618dc317867b15b20b3c1b7837303ba471419251bda37a18ec31b862f2382359c8e482cf238e470a8e4d1c11ace46f431d86370c5e2b641ad8a9f238f0c848e2c245049a16f28e1d1c3069e0d6c62851c397620d4c5bb51c1836246f431d862f064647041678ad923862a7a8e0c63b0c5e0c8c8de91c116ee31448e1c35b1bbd470631d862f064646f46ef8353069e2ec28dec63b0c5e19ec8318aa5059e0b2c5e191c11aca06c419191bca38319ec1b981d91ac946fe1aa8b64a37b2d941aa8ddea37709ac38b87b70e1646e68ae91b78b8a181a8dac1dd0649450e8a18dcca36719442ad8692a3630b6c17c51af9be211a46fd51ad8cf646a48d5c1d906ed06b61cb81cf035906c60eb81b0a3530b0c8d3c2b522f546963008deaa28707640d8863b0c5e19ec162917b05860ddc8a18324a3470b841ad8330a34303c4881519f8586465e23a860a8f9b1f3c3e690e48af715ec683476b858a1a0433e867b22f60b0c3b5836f06ee074c1cd476ba22643d4162917b058643fc31d862f0cf60c2c19281dd06e60de40d891412336458c8cb80e101720394076919f0c1611e423a847b1b5a35bc70e8e131c12442c1d285270e1e1e643b58428a33f34ac6e18097233b11d406f519b853a0a7c6cf519783620b2438f87b70e16458c8a09197046e46662e28608a32f458c6af860b08b611ec88481c71b6143d6162917b05861a0433e867b21ea0e6c0e98377228708fc304512380c6371c6df91230396450a87ac67b06de08fc87a516d81de45b269ecd3d1aba06cc692519581b6182a8c6c2db2319461e8c38d44a3271edc35d519180c6030489e8156a31f03b4060518d85f2430c19847338f9e1cca707c5c90b9a383a8c5c3fd1c29444633c809d087634cc2218e088e2703a468446a58c023142350c20300ca19ec13387130e2a1a84352871b0e1244441645189a1c219a28c3c1c31ab9461626e8ccea307186c6f2508d80964232871d0e30cd1460633d863b0c5e074c1928376a2ff36ac2e68e06a2fb1f24362517b9bd645e630a8dcc8d6b1ad43e68692a21f024c032910ea2ef1f2438a50fda1fa1c2a8bac09701ea02aa887c203221e45728b9c0c1014645c636587c70d8545be1fe8dc4a2db025c02480aaa22f19ec6024d1f88e2445a383c46908da381a356c7070e1e1a8435686b70ec2347a354c6a922d7)) (q (ReplayFast.packedGroup 6 0x360406086cd0f921c54376832d1bd20682237c46f23ea00cc8f19141222a0704030837b1b02030436687c90e2a1bb46ba9169865a068c6f4c00d04c935d601991e31af111be01991e323ea45041bd8d81222a070403080c10d9a1f2438a819d08de37a48fa803323c645046bc8d75040209926f4c245006535468fa803323c6450488a81c100c20dec6c080c10da21eb43cb8d51035a37a46e58dc1223635e26f4c37b035a47d401991e3228244540e080611b02030436687c90e2a0cb4132837b23ea00cc8f19141222a07040308d8101821b2c3e386b708de00146f483ff00f145561ff8de9849a37a26b4c0611ad1454631c85530c5e13d433c867b17fa2fcc293914f89c6355288dc1c103a207546a48dc709c61a3429385689b030a9c9024d51a22a0dec8fa803323c645040e080db019a018433c843b087e110468f8d511b9636f41578d69a28603026a8c39d003a00b488a837b23ea00cc8f191410382018415380c12236450c7028d690d1a0cb46a881d11b0135462a9862f0cf618e427a92031aa1450e36587c70d6e018489d511ba3ea00cc8f19141222a070403082a701821b2c3e386b722360754701913b80760fcc03c511ba3ea00cc8f19141222a070403082a701821b2c3e387510d6e1b0c6c08d2500760fcc1dd80a300ee12f469e8171028144561bd846d1bd5358e21f8dc0861b0c346fb81d31b1534be8c9877088df11bc6978dcf03a635ea697c46f01b603646b18d2f0c1637726b1c03323c611bc6db82a723ea358c19691410382018488a5105854e0cb4880c01104d5424e271868d17e511be06d80d90c1611ba831c06122d111be831803323c600241d4910108de47d401991e3228200241d481c100c203048319092a20347d401991e3228207040308d8d03aa38a48809108a127424c36550638066478c00483a923ea45040e080db019a018433c910520c635cc6c691ef03a207546ad8e290216440406086cd0d9e1f243db86ed0eba068c2938e19087e38441ce83ab09c60f941f98e04a0c701848fa80330012478c1d49063220911be39f846f2235418e8a081c1035a43ec18590631af245440e881d51a92371c08591912243138c6df506383820cb4831868d04d21c543e486cd01821cfc88dc46d03aa383288ac0c10d9a1f2438a8268a20b478c8a081c1061a35fc6b38dbb1bee07440378d4f0182042c36687c90e2a1d9c8828527085e00441335105838201bc06086cf0f6e1d7489d830b1bde365627191908e0f1c1c70884651c3136466fb81df1a9d362636580c09adf347c6f843a9a40e0a846dd403381b603643058032874f080c0f1406f88d637ba019c03303ba01bc188c311055a0abc6d243119b6a0aac6fd406f806607446c683110066077403791f5074e36c46fb8d710752371c19691550752371c10191f51ae202440e0876b80c21c3606086cd0f921c5413543a9a3ea35c404881c101b6036406680610cf219ec13d802f03fa10fc70b846903c6173470643a7862200cc0e881c100c211bc3b583a91ade024406086cf0f6e1d743868d77074e074406c80cd0cf6446a1d3c46f0382018404880c10d9e1edc385867d0d0207740e8839703c608cc2e6830b1bde1a341d38d850a4e2ef21d3c09108de19e462283a70a4e374a6b7c03303a247d46ae43a9806607448fa83a91ab91dae0d6846f062200cc0e881dd0382036406980cd00c219ec04880c10d961b3c36887c70f6e1eb435b875d0e161e5c1d4870d1aee35fc6c28d7923ee1a34293827b241a15a4015914f02e21364185816a8e7b19e46dd8dc10d1a149c676470d81b6036406680610cf219ec21f802f073a0eac13d8dbd1b3e1a946df43a988de0c440e080610122030436687c90e2a00cc0ee83a88d5717348ae46a58b9a48021d4c09106ba36946b7826686bb19ec346832d18150c4601981d103ba01bc8fa80d90cf219ec07480e301d635746bf8d8b1af634946c382811a3e35e46c2832d0a4e2fe20f1d115046900ce0198d4c80df00cc0ef81d51a8900ce31d862f0296368c0198311069a0c3c19486ab00de1a94071870d069a052c8fa81e31bce042c18782ab01b20334030867b07520cb41ae823303fa07fc13d8d931b224484695435d838219e4387870b0f321edc371873d02ae0d742ad855f16e207a45cd46a5861e1aac085809105560704030876b1bce1a940ff82330e1e1c2c3cc87b70da61b8c39e80c102ae15941ae476b83820c3c15586ab0122036c06c806103aa453c38787990da603048fe873f88da360a037cda300660c44187814b0c7618bc1a683290d560184074837b00de1c3439f8e288e1b0c3c38686aa8e7f0244155867b0e7e371c1968b648e7f070406d80d9019a19e433d827b005e10fc88484691c2d01be03082ab061e03a41bd86ab0122070403791050d1a11bc8fc46e18e7e0302355c2ab23ea070406d80d9019a484c3b5870b0f6e1cf41ae868d0c1635ca352c0d907520cb46c98db9238236521d4c6790cf647ec5af43118622377a1d3c2ad00c203a406086cf0f6e1c2c352823486f7036c06c860a862303640a591811af900ce0a591f501b2362418680331ace46046ae430d83aa07846bf403381b2052c6c4921506f2368c06d86e1228635bc04881c101b6036403080331be603ac23080c10d9e1edc385837b0469) (ReplayFast.packedGroup 6 0x1a348edca8d033a302a8aec0350149418e2e69062a25f1a3400f862f0c6e177c6df8d9f0b9a33f270ac09d012200cc33c867b1b9609ec0178207087a36748978039014a34ea1aec52706ba476c293915d1b82007c70a515d803e0d7429382b11ba6185470c435d803e149c70c915d1b820aa48ff81c70122018490a80c101d236146e9912706ba37c290ac01f0a4e38648ae8dc1055200cc33d86cf0f6e1c2c70a8df106ee0c2c8958dab237600228e2ce190c6e18bc33d91c4a2bb007c2938e1923fe071c048915d01d2038c6e982811a69476e8d48df0a38b177c8bf8c06a377449c6c251738122476a8aec0610cf6026c8e5827b1b5607f4156917f03c544ae030910a9c2b0d7470c4dff84ca01e48c987168d53117403083a50d5137d603086a987f20f9a00fc01f1bcd0e9e88591990d5901be030867b239609ec6d88207055602dc6cd401f80de11fc90a82bd05820adc14d80dd019e149c0e3801f012219e46fa843b1a3e110421f839d1bfe34b403086070b8a1aa41d38da88d53018423586a91c2934b607480e31a593856030875d0e160f9c1f9915d1b4d37fe0e3809100c234ac6df8dbd01c600d42358dfe9beb0af4160829b01ba01846e08dab074f080c8dd406fa42a0b0c14d80dd019e149c33c806f1bde37c46f9843f073a37d2037d21505820adc14d80dd019e149c0e380910cf201bc70a843f073a0eac8db83a69bff0fcc8fc43a7838e02441d38dd51c1237fc074846b07e6418a1d3c1c70122018407584611bea0e9c6d44e1580c2384c6d580eb08c2080c8db81e2861b19ec04d827b00463852037c527038e024433c806f061a027423c8025087d3856340867b013609dc13d80df040e4712669c4d902e205a2186c527038e024403791851b7e0c3470a406f9c2611841358e06803f379c0ce819f0122018400f8cd308fe485414d82c31ade01bc071803522e5358e01280de99a7007c048867f0cf2358c04e8479087610fc1ce83ab08b2027c90a829b058635bc6698dee9ac7149c6f1401f8a4e19e433d832d2256008c00f802501aa035c13d8d62a42b149c6f1921388f2182a8fbc2c30c1544ae293832d225636fc8c28e06a38b03d414c51858cf6026c15e827b005e19e423c843ea26717140f1512b865a149c0ce819f012200cc030846b1c2a0c3423f80ff08ea44446e08d2b013a038c01a80df01460a6c8b8430d88d6149c04880330cfe19e4135809d08f210ec21f802f073a0eac22c830d01e237d406f82bd1b8509ae030867b1b82384c04d91cb057a03ac1354e159c2a44446bc51218536182a888c47521270af43054e158a4e00cc33f86790cf6361404e8479087610fc017839d0756116404f830d1bea34ac15e827a9beb0244669c0eb07f244aa186c67b05360a8406f827b01e636da135c27b07f236ac10382ab1b3202de060803923ed00ce0d686790cf635f40e981d5016e00cc1358dfb1bed09ae05b86790cf62fe401980b71afa07540e981d10cf218bc31c832d1a9e13bc8c28df48067036406d80330c1602dc6be81d503a607448f186791b7635246e38dcb0d1a09ac8908cd284d735f40ea81d10c5e18e427740b7861a038c07580db016e44446be81d503a6074401991e301b218bc33d86391bde36fc8e2832d0c1638441358e170d1a13bc70a84dd17e509ae05b8d7d03aa00cc18680e301d6478c6df81d31bde0cb40e891c50c7618bc33d85271c4605dc4db81e522662f0a05bcd7d03aa074c0e8803323c619e433d837b016e09ac6fd9092a40b38a42718d5aa12718e431784f50cf237dc6a88d4e84d718e431784f50cf236ec6a48dc71b96138c3468cd2816f0dec31c8d7d03aa18bc0e884f503a60c3407580e301d200cc8f18d2b238a35bc196909304d6149c05b8dd8a127454484992039a72347c70e50938cf6424a8a8cd3b1a3e3882135ce191c2e1a348a840b78066478c18680e301d635f40ea8d2b03a635bc19681d1238a042c05b91f522820e94293826b048a366a6b7cdf71be634c42938d6ea38b36446918d1f1aad34ae6e38d2b1b86149c68f8dc084d7018401c8201238a09aa900c68d19e147f619681a2a3f7478c6dc511b9bde445633c867b1bf70cb45fc46d58daa03026f4c0c10d9a1f2438a832d04d136466ac85271aa918663db86a688df36046c8430d9bc206b46be861908de19e4317863903a607541868de91a9e13d42718df10a4e333a6c8cdbb055237ea30cc46f222a0dec8fa803323c645040e08061029607746c88dbb1bf60aa406086cd0f921d9c6f486191be137a68fa803323c6450488a81c100c211bc1bd8dfb1b760aa406080db019a19e46bac43f22860eac6f64d5189c6333a237d11506f647d401991e3228207040308d8101821b3436786d10f921edc3d686ed0e2a1d743cb8d51035a11bc0e881d5238647ec88d81a11bd235d288dc1d503a200cc8f191f501b60334030867923de0cb488d8dc31a92371c6e083f909c610fc1ce83e4a387450433c867b23fa2ff40d1810b238547f68f7832d1a92371c34684e30ad147ee8fa803323c6450488a81c100c20dec6c080c1035a11bc0ea81d10d9a1f2438a819d1aea47d401991e3228209a28fcc0c123ef1b2c3e386b700f135d631c862f09ea19ec6e58d492126371a237cd7508de47d401991e3228244540e0806106f6))) (q (q (ReplayFast.packedGroup 6 0x363290ac4030911484e04e8679087e0eac012843b0566358c06f80f320d5382e705840b091138061fe83f31c01483e00f8de922de381c00f8de922de1174901c679046d45be33c846508be384c82b8d84a2a30acc30551338c0e01848994e1f80c2001c03c4de981420a9c04881c500c237a26d3c715065a0a9c04882689b0311ec8d34d2788e611ec710428580c219e41fc83e5241e1222050c1c5003e024433c867b0142027423b843f005e0eac1428d6f230a09ec1588d811a4e38426c0c46d08be38148a8912f007647740524d6f8cf236fc22f8dc320ae35e2142c679006611dc2c084d9013a10fc1d5839d005e0d34030867b050a472c8c2827b06220ac406086cb0d9e1f1c3db86b70eba44bc693806107ca0fac1f985cd1b4d0a1633c8477013a10fc1ce80611b7e35bc3ae87b70d9e030414d92131b01028600f8e1f0e0e0a1415781c5003e024403080c10d9e1edc3ae80a123c637046df819ba3c60e946b78473033648546e14d6f8066018433c858109b245bc1f2419ba3c611cc6e186a90b8e09346e440a1850a0abc0e2801f240602840cd801f1a4f374433c861b046f360c82b8e088337026c1578091038a018406086cf0f6e1c2c3ae86cb0f8e1adc019867b033636ac8bf8235046e07f4008800506160c3c13d83eb00ea355406a84d91add066e048806101821b3c3db875d006619e41d2819b1b3203742c084d91a4e0f926ccc09b0d961f1c35b80610cf609ec1038d8f007201e4693c3fd1b5d066e1d2809b00c2030436787b70eba00cc33c867b0b9a0fac26c858101ba09ec0fe81e28143026c0488061018219ec15891c1050209ec0fe80a10d961f1c361809122ba34ca050c09100c2030436687c90d461b2c3e386c3033600e44598dab1a520e9405048b380c222ca0cdc6cd0f921a8c36587c70d8602440308d991a4e0e9401a80a183360282901c2af0122071403080c10d9e1edc3ae8dc11b3e36fc01980610cf20e942e683eb0d5213646e191f988e61602142c01f1c3e38643838dcb0136472c1a68311038a024403080c10d961b3c3e387b70d6e1d7470883a5050a36761fe8e24850b026c01980610cf219ec1f2807909b200d401c85811a76367406e8284a3b71b3c3db870b0d961f1c35b8dcb0136472c6da834d062200cc030867b24120ac40ff920d04f608cc0b8802300560c2c18781671ab5387e23d8e1f234f0b043054e1f9a5644048a18e1ea2c30c3c35f5143a286381c6df845d222238228a1c46508be37048888e12a2030a841558da09c3f11ec0e2809100c2030436787b70eba1c2c70f8dbf22020af4905510180c219ec6d48dbf01360af48b04e1f8cf200cc23d858109b2018470183a507d60f942e283fd0c1e0af46e24e039b8244441354d2b88f647a2459c5cd03c50d764598091038a0cb41ae48b381c603ac901435d9c520aa4706846d00c2030436587c70d8622cc6ec861b1c3a347c1ae48b39a5638a4706846d0552018406086cb0f8e1adc36787b70eba1c2c45986cd0f921c5401982b31ac638747018df50b8e09347134e0385524402459ce2905523834236803300c218dc317867b1b62177c10185cd047222cc1f383e906160c3c00384d91ab201dc6b7c17102d934ae33c8e0d07e60fe4701822d1c391ebe6d88e290c6e18bc33d8e0d0ed7177c302c5cd18090a061588280803f007c6f3435da2ba34e20cdc19b0025007e00f803306ba34ac302876b1c3e038c0758d6f057e1ebc0044e1f9a56007c302876b1bd60aa48ff81c70122018406086cb0f8e1b0c70f80091b9e186c8ae8d6e9c3f007c1ae86051bd600cc1598d630c2637926f6c5c70d4b093470f46059a560d7400f86050ed61a9407480e301d635bc15a91da8d4b007c1ae8d2b0c0a1dac04e867901ba10fc1d5839d053647fc0e3809100c2030436787b70eba469c00f8deb00c237bc6d286a51bd91dae196867b23f237aa302c35d00661dac30280e901c603ac6b791db0f5f358c8938d868c0b007c8bd801f23fe02440e38d2b0ed637ac154806101821b3c3db870b0d961f1c3b6835d0066358c3d791430122071c1548061018218146d15143a28637823d7d21d1c11181690d86d30f321ebc15485cd0c09358e04e86791ac54876154803300c219ec6d68df3040617341bb830b0471486e6f79219a24e360a3b5c01f06ba34ac0e380910cf60cb43b591f98d1a302a3b5c76b01c603ac8a8476b9b6a080c15391ff0ed5358e23881011ac610fa8a1c3f90ab21222695c01f1a56450c8f18dbb0012449c6bc5143803e37ac31786370bbe44ee89d8601222e38560ce8a869a570d7404e801f23fe071c04880610cf234ac06e829b087e0eac70a91e3056636fc6de8db700760fcc07491f89c2b0d7469580dd05363854158914301d203ac8edcd2d1a3e37528a1c01f0cf20d7404e843f075647fc0e3809100c2030436587c70d6e44bc346913b8cf6476a897c0611c2244ec7024e15803e44bc6e54d2b86ba007c8ff81c70122018433c8d2b1c2a478c6df8d810182485c11691431b79485e8f18dc323fe02440e380611b02030436987990f5e372c34686050b8e372412692158c3636da695c09d006619ec07080e901c603ac695827b0046037c2388dd5050234da70ac01f069a0c441ae91ff038e0244030867b01821b2c3e386c31c2a) (ReplayFast.packedGroup 6 0x30436687c90ece1b2c3e386b70c5e11ec31b85df08ee035c00f839d1c0e387c214439d8122071403080c10d9e1edc3ae86cd0f921bb436587c70d6e007c01986790cf60e7419681a317ee04140078003021617341f2807719a6356a1cec091038a0184060906323b501be037839d1bdd38962308e0c873b0e74037801f23d210fa0f1c06101821b2c3e386b700f200140f14d3381fa07ca1cec06f1bde01bc00f8061073a22ca2b4c68d0ad122ce00f843f8cf238349008e10873b071422d809108f2381c6d482ab01821b2c36687c70f921b0c38a87670852001c8828dbf05020294699406f803e19e431b862f00de47a42ef839d07c736948aa8dea873b01bc8f4831107f2117c00f8091032a00cc03086790c7618bc0e280c10d9a1b3c36887c90f6e1eb4376875d0f2e35e426c839d01fa0f8c04e843f004a00b406f82b11166470a1f1c6cf0f6e1d7436687c90ece18bc31b85df08be007c04883e31bea483c7124d299b3e0a046944e259c52136c71243e38cf20e941f18e171c321a34676439d88be47a436787b70eba1b343e48767003e19e46c691d1013a10fc1ce91531be9474622f801f012247446fa920f885e45fa8e8c3a51b0935e61f283e9073a0e94914917f1c3101be00f86790c6e18bc0378da51af246ee6f591798bbe45562e68cea9af3037422f801f012211e46f883a51a4a34fe8cc86a89a4b1d6c3e4876708511d8e69882811b7501be1fc845f012200cc03081c50ec60c4406086cb0d9a1b3c3e387c90f6e1adc376875d1af213640378d2522aa05c40c08077000e00dc6fa8d410b9a34fa6a3c5830911349606b801f006618ec3178d2511670c840b7406f8122071403080c10da21eb43cb86cd0f921bb406e80d1003e065433d91c3240a01bc13d84e303fa22cc6a34d798d9e1edc3ae86cd0f921bb436587c70eda1adc0e280cb07f2117c00f8091006601841f283e9000e003c03b81a302e20cb424491db0b0617340f98d768ec7071422f809100c21d8c6bc80c1055636c46d7c4db1b5d455606b905f8c7618bc190816c8ec711e40e283f908be0244030905f01820a9c1558e031b3e0e9414083e51a521d8c8e8915ca0bf018436686cf0f921edc376875d01420f926bcc47901ba117c36686cf0f921edc376875d014246646fa4d25838a037406880910cf600ac082827b03461b161968d788143071400f8091001e0e940d1832d1c05007e019801f01421b1407080e901c603ac6fe8ded1a4a0ad489380971b0e11cc87f46c5a2aa45e482f86c5003e028488b8d82a2ab483c6f591f722a9417e23f801f0066483c82f915522f619e42be867f0cfa449c2d151558d8a02846f7513d818244f40a8505f8142483c36291f71bdd1dae06086cb0d9e1f1c3db86b70eba01dc00383e48d8b1dac362917a9bfb19e46fe46c58d8a483c050801f0cf2182c1618dfd9be6415c6bf46c58ed6483c05086c5234e48746f546c587f2117c3b58679003e00cc907857d0b06160426c80a1012201843b08deb0d8a37f40cf9223018137f631786370bbe37f23b0c3f908be0184305829b05860af46dd8da504061d841f2839d074a48a46f847618ec21e6438791b704691dae33c801f0066483c2be858101420244030862f0cf618e43b592130566417c88b91511bd61c1c91282a9230e03048aa91bb1be1461e0ca867b230e35fc915c31b06ed45561d284d900c21b3c3db875d22aa0f92912d1e30cf21604317867b0c7236ec8ddc377063613c282fc76b006619e400f920f0afa484c050905f237637c282fc061241e007c33c80330b0213642be858307f2117c82f51178cf2415c8938df28ed7483c8f48deb08da02440199117244a018400f921f0eba1edc36780c1033e1daa90fc46d0cf200cc2c084d900c2487c1ce83a5245245fc8c583e8a45319e4913c09d087d489614d82a9055a0c446cf8dad0136040487fd0ff01bd487e23686790066160426c806107ca0fac1fe85cd1b5d445e050920f23d237ac88b85cd1b4a449c6bb511780c2483c00f8679006615f42c191e91bd60fe4911846d0c5e18dc2ef8091243e445a911c46d24461b2a82fc3a520bd488e3e392218eda122290fc19f01820ab46d1520f803e11cc9078de4a43b002490dc61b1b9d483e00f847b0c2637aa6fed1170b9a186c6d046c585460ab46d046a58cfe027c22a867b17b908de01a83a501461b1c36287b70f921d743b782848143007c33c80a101d61a9411b4d3788e63822352c01f0142038c0758d25012e03a46f68de9065a038401986a50ed601b415980de8d4b007c23b86a49a4b19e469b90571a491dae33c86370c5e19ec8f485df0ed6415c6c686051aed1dae3b58e209bdb19e46bd90571ba937a633c8da720ae35e41408d249b4f34dc1408dc29a77372c1408d3a8d4b028407580e301d202e400f806108e611ec6938e131baa34dc1d282811b860cb43b58da70f921d6c3528ded07cd1a9607480eb1baa0ffc352476b8c6e18bc33d876b1b59028600f80a1054e0cb490784771bd2486c6fe92031bff118c8d38e109bfb027433c801f08ee10fc1d58dfd012236a411b8203007601842018dfea43737a400f920f014211b422f921b1543027433c8477087e0eac019857d08760cb413186810cf647a46f28d1f091e0a547008aa0a43719e400f8e2120ae)) (q (ReplayFast.packedGroup 6 0x1be00f80330cf201bc03682b3032e116c0cd860b23fe37ac2348d270cf2387470992130af9066e22d867908be1174712857d2426381a0cbc06f056600cc0cb819b038a461c89391171c01066e0cd92190336065c03782b323c601b400f803306ba35a46f981010876037a69bc6791b9636ec6e1868d020224fc06f435d9a6e36fc1ae8def1aea354633c867b065a1a345fe435d9c2208de23a8e08833701bc159801f012200cc33c867b03360d341bb830b063608dc8f48deb1aa2042c1ae8de70b02489426c82a9232108de0cd806f00660acc33d83770636065c8f1801f0122018411b8deb1aa20d746f3847308ee370c70982a90d8911be23780c086bb18bc31c855309ea0d726a8c19b00de00cc159867b06ee0c6c0cb91e3003e02440308d571a92358c1548d550d8b030487e846f9c3e1b321aec6791aa108de33c862f0c7211ec23a8d4109ea35446ab419b832e01bc15991e3003e024401980610cf208dc305846f01821b343e487671b5e1b140cd835d0afa484c87e918a8d8b0244030806f23c60acc0cb82370c1611bc060806d003e00cc33c867b0d8a0cb45fe88ad0d1a037c0808e20846f065c03791e30122018411b8d4108de030470d8df308e637da70dc6cd0f921d9c0cb8d4100de478c00f809106ba11cc23b90fd1c25350623d84751c3908de0cb806f0566478c00f80910066018411b846f01821b343e487671a8236be6f98d632209350604880610182007c33c867b1bf61b1600f86792402476a11bc6790cf611d46f98dfb1b85065e03782b300da007c04880330cf219ec6a086c5038a461c89380fd1c02037c04b809d115a37bc6988df1032e08da362cd2500de1b146f78d69a3c635a26bac6790cf637ec6e346c59a8201bc8f1801f012200cc030867907f21b146d7846f01821b343e48767033637dc87e857d242637c20cdc6cf0f6e1d7436687c90ece1bb403791e3003e024401980610cf20d742c0857d09b2484c1f2819b001e47f21aec01f0122371c1ae90fd1c2d1b166a0806f23c6007c04880610cf2386c23780c10d9a1f243b386c521fa37c404e8d748d8b350403782b323c601b400f8195006619e433d86c501fa037c456893f0d1a47ba362c06f23c6007c33c867b1b1a1a343628bfc9c3735046d7d15100dd35066f08d4100de00cc159867b06ee0c6c1a69127230e007c04880611c3637ac8a48de708ee36bc15480c10d9a1f243b390fd1b09457e1f2800f074a055c6aa5149803e18bc31c855309ea452433c8cce9c3711ec6f386391a8201bc01982b30cf60ddc18d862f08f613d423f91270cfa19fc2cf801f0cf233c4673855b199d367633c867b17fa2fd42ad8bee9a8335046f7806f23c635046b4c01f0cf219ec70d4d419a8207146ef4d4180de478c6ce846f003e024403080c11a821b343e487671ad237dc23b91059be243f61d284289ad301bc8f18d9d08de024403080c10d9a1f2437686cb0f8e1adc6a083f9003e35a41968e058346000c03c4d69a3c6371c23b819b8d9e1edc3ae91e323b6066c6e04d419b3a377c048806101821b343e486ed0d961f1c35b847f0aa611f41fc80d1003e19e433d90fd065a2ff46b48bcd03461a347028105000604241d580771a8210f40b88059079a050287ec47f242e01ba6cec06f23c6007c33c867b08f638046ce8def1c3737ec6df4e01838a071c6fb4d9d812201846ce80c11b5e0a9c6ef4dafa3f601ba6cec47900de0acc6bcd1990d531b3c3db875d0d9a1f2437686a91bea02846f84d27820224d406f406f80de34968938d7c887f43f40604239854a442a037c239003e01bc8f48285850a37ba21dc67912690a166f591051b4901be03782391be6369400f86790c6e18bc23a91bb1bdd08e6037801f0472116c14291e9240619e422d80330afa007c0ca867b08da1c1c710809d0876358c116848f056238048f78bcc850b0a148ff8e2908da10fa142c45b23d108e611c806f050a0714048806123d20c4406086cf0f6e1d74692921f2405349633c80330b0213640308e111b3a35e2142c01f0cf218dc317847308f6349c69b91791b5908e6037801f006619e433d823923d20a146d88dad1b6a1a340808bfd127624fc06f832d23d90a160e2809100c208e48f48311050a03023b6c1011c150a1600f86790c6e18bc2ef843f22aa1db211cc285062222cc0e2809100c2030436887ad0f2e007c31b862f0bbe08e46d88db50ad336bc2b44239838a024403080c10d9e1edc38580dd01a2007c33c867b1a4a17345fb8ced065a0d6c3468dc722be08e2692c1c501220184060876d803e19e433d8dfb23b50a1606e81c500de0244030847908ea384c6d68e09074a0aac06086cf0f6e1d748cc83e707fa386a037c76d050a3694037801f1a4a47a46f58def220b19e431b862f22f1349600f809108f611dc6f78deb1be217341d28d250d51418e3ad8e1f8f921d9a142c2850edb116c22f846323d23842142c06f050a47a4188876c9c17026c15880de8edb19e4019858109b247a404881c500c2030436787b70eba0e7436587c70eda15f42c18e0a885b027421d439d80c20fe46bc4285838a01bc048806108f611dc18880c10d961b3c3e387b70eda1d741ce8da91b560e94142439d8122071403080c10d9a1f243b38477003e0e741fc842d1c0d0e7604881c500c2) (q (ReplayFast.packedGroup 6 0x1f4050845b23ed01f600f86790cf608dc6fd80a1073a47fc03e8deb04d637da1cec0a1073a0b0422d860a873b0e746f7801f00de10ee340867d07c610a61c9830c87c718ec3178320874f07c42ce439d873a08dc050807d08d60e9c1d4cdfd1bed0e9e050846b08ca01f4037801f065a0e9c550916e874f098c34086790cf6385c68f829515450e7611b807d1be63824050807d08ca11ac7098aa11c390c365de8b70846f028403e823723fe37ac23692031c1909ae2369202846f028411b8dbf08d635bc6e3423788b6424a0cdcdd51b6e0af418640a180de45ec05082c300fa00cc33d8377033609ac14e839d232e0c2c0488dad0636469c6ab82371a82042c0e18d94873b066c135829d0066028433d82c306ee0c2c03e809100c2442c38787990da603040e38d410c1509ae0cd807d01420b0c8cf80330cf60ddc185837306f201846e1809b239609ec6d681fd053e4252050c01f073a446c03e826b012201840cd806f0142478c1d480c10d9a1f243b386cb0f8e1b0c00f83a71be643f46f88d1f22ba34c21d3c0b7073b47ec05040b7803e4452050c0b71bde02dc6d480b700fa09ac048806101420c440cd801f0cf20e748a98e10873b030436587c70e3610fc1858bbd059102de03e826b01220184050831101821b3c3db870b016e0e741968da50d5637aa1cec01f0cf219ec5fc40b78c5e028431b85df003e19e41f1801f00fa0284135809100c20c4406086d10f5a1e5c36787b70eba02dc6da8d9f073a487c2b48db0873b03746cc40b780fa028413583110c5e18dc2ef801f0cf2455400f807d016e024403080c10d9a1f243b386cb0f8e1adc33c912f045a43f470c40b78c5e18dc2ef86791b5a455471040a180fa09ac0378091014208dc1ce9207074e02dc6d243a78122018406086cd0f921c54376801f22d10e7603e826b014208dc8498dbe84d707146fe8e0081430284135806f240e007c048806101821b343e486ed0e2a0e748b48da4873b1b3c3db870b08ea01848dc426b80de481c0cd807d1b5a37cc10181c50739028600f809100c219e41d38475222244846dd81c5018209ac36683f30f9236f43768767045a02842148e02874f066c03e867b1b5a370c6f982ab01360af413d81c503fa0e720cdc06f22f6066c03e806f233e37520cdc06f1ba201bc6e781c5012201840cd8ddd055e030436787b70eba01f400f843b23c60e9a21dcddd1baa10ec239921e833701f40378dd508ea007c33c867b2126066a1d3cdb70d520ff46eb407d80fa116c22f84631c2237fc8fb83a68b8b0cb41878b5e874f117c2318e1108b6182c15e8dbf0c0e007c33c86370c5e19ec6f785db065a12042fa8bcc873b024403080c10d9e1edc385801f221208cc1858bbc832f48046ec407d80fa378205bc203226501f6037801f0cf218dc317819700fa00246f585df0c3645546d0407d832e01f48f1801f00de0e9a03ec06f032e02dc00f809100c20c4403e80c1038a486c6f5407d86220fe401986790d961b3c3e387b70d6e1d74385839d09b2160421d861b240a01ac26c803300c236d4902807900fa00140b88233061605b221dc62f0c6e177c33c8dcf1b4237746ec81e38d1a17346764197816e47dc05b91a7006619e40cb81c51c02160426c8760832f02dc1fc806f012200cc0308197240e030436586cd0d9e1f1c3e487b70d6e1bb43ae870b08760cb46d281e3221601e403e85c50616001c0b8860f07ca035426c814d02da353a354c09100c201bc90380c10d9e1edc3ae86cd0f921bb436587c70d6e098c00f80330cf219ec8f288ab03460414007800302160f9403b8cd31a95065e03781970d52440414f8da48d5302dc1fc809100c203041359185057a482c354426b8122367c8db81e2832f01bc6e78db7230a09aa05bc01f00de02dc8f1819700120e9e1d3861b1bd510ee00f809100c238121d3c6790cf6066e8f28bf8832f02dc06e80330cf611ec0cb8e01245645120cbc47908f602dc8f180dd07f201bc00f803300c219e4317867b0c72065c1bb830b063613d40cd843b053a0e9c667443b87f2024403080c10d9e1edc3ae86df22be379c362914e874f37642718d4a8337371c6e08d49074a448c27186e523d60f920cbc47901ba01bc04880611a4e11e405b91e301ba01bc04880611b7636dc150843a816f01bc05b917a8177373c6a88ddc816f03741fc806f0066018433d847b016e02ec0e38e011b6237641b9837706f20c2c0cb83a71b8d065e06e80d10cf609ec0fe9094816f11ec0378091016e065c6d88dd9053e066a0cbc06f032e098c3ac919b054a36823acc1970066037433d80b706ee0c2c23c809100c2030436787b70e161b148958daa8d8b024403080c10d9e1edc3ae8d3e832f19ec06e80b708f203441fc806f012201840cb827b040e066c362829f1b56363c01c80790d6e1f1c3ac8d3e8d8b037403780611ba6364c1d2803900f21adc3e3875922b60f920cdc0dd0cf600cc1b9837900c2030436787b70e16442401980dd0cf60ddc18580d1229636820cbcdb71b3e0a7c0cb40b788f2037406883f900de0244030867b1ad2066c13d820704d636946e78d97053e02da135c47f00de007c048806122021b141354d6988f20374037809100c2349e903843b9af203020cdc0dd00de02446db8dbb1b3e0a840cbd19903c5) (ReplayFast.packedGroup 6 0x2820d8c01f1a1102ee31786370bbe007c33c867b1a4236d46ad8e1104ae0c3c71585cb01432d8c5ce819d146901be31d862f033e0ca401980db23d20364066867b046e01bc0508257017609da0cfc62f00661a0431d867d03a2077c190839503360c3205bc329073a3552050c1b11b8d00ce6b280a104c602dc3b191c11b2e00fc6d28065006646bc6f58df101220c4433d809b056209ec0fe8def074a17340cf8d4f0216070c00986a30f921b343ad80c122ae039c1d4419f9b4a00cc6f58def0b9a18bc31b85df003e344c050867b01360ac413d802b00460a0433f863b04d60c841f1816708aa060c0c28d3d14c902de0e28091006619ec050809b056209ec011863b0c6e18bc2ef81e3065202dc1f1819f1b56355470c917f073b0c3c5d5419f8cfe0a0422a809b056219ec13d862f0c6e177c8b181fd04c6067c5c38da30cfe11541878d231aa61a942e6835b1945067e0488d5b1c4234ec9048e1102160e7205bc63b0c5e02440e281e3065200cc31b85df033e36ac6aa8e1922fe02dc70b419f8cf6028404d82b104f6008c8e0828104ee00cc04881c5033e18bc12b81e30c760ca405dc43f017610a221fc62f0c6e177c33c843f1b6a36a46d88db30a4e171c5ce443f8c7218bc27a8679087e2e745c88e0f240a384221fc5271c52383c5d5419f8e0e458c0cf83e300dd078e31780330e0e458c33d80a101360ac413d802b00460a048e0863b03c60f8c0cf832102ce06146be43e382020a1623980de83c719ec050809b056209ac13d406f8c5e18dc2ef801f0cf234346908d150af6078c68e40338cf6028404d82b104f60a0433f863b0c5e18e40378455050a11ec0198d711ad6359c6af826b0652350c27a830f09c62e0a019c0a1050a11ec33f828100de115433d809b056209ec33c862f0c7200cc6f88df71bde09ac2938d4f09ea138c64742858562182a019c091006601bc050809b056219ec13d828104c634ac8a1826b050a36ac6aa8e071c2634d470b82ab061e042c27180e723210a16695862f0c760ca48b18091050201bc33d809b056209ec0fe827723820a1408583e30a4e10a6167830c87c738747068d9b1a720e761d2803f01ce029400986190d8d0a1633f84550cf219ec6c88bd919320d6c5c2426b8056008c31d862f0c720c84275816e833f007c6868d191a16340c155803f01ce065e8b880a4814318dc317867b014200cc0d681c51b4a37ac2ef8def050a17340cf8c048067065c6b38d2b0065065e6958e008177149c6c8830f1b6102866ef80bb032e06b431d862f01420ca413542c1945a0d5451e426b865a09ac31786370bbe368c33d830f1aa618146ad426b8cf62d9211bc23704d502ee0cb863b0c5e02841948dbb1b3e352418786370c5e36fc2ef80bb1755065e0d680a1032e18ec31783291bbe18e43178d2b09ea01bc33d832d073a0b046c883e31b56381c70b830f09c62d72160c6790cf60c345af8bef058207b44da814d1a990f8e31c862f09ea19ec6c885271b6238341878b5d09be388a1cec6390c5e13d433f867d0b3e0b0489f8d84858319e433d8b5f1b3a36c41878d5884d718ec3178329003e19e433d8d0d1a0a344c2bd85c4832f18ec31783291b7637046cf8d49061e352433c862f0c7234ac6df84f51b8e138c2938b90814336e405081ad0c5e18dc2ef81970cf609ac196862f0c6e177c33d8257058230147078da90b8e36ca160c62f0c6e177c33d8db51c2238ac2e58c04846f0cb433d823718161a343d742378c5e18dc2ef8e111c52149c12b823684d736946f78deb0b9a0a1470a8c04846f19e433d832d1aa22fdc6da85cb1c55065e00f86370c5e19ec6868d131a420cb42ef86051a2902868f482b7003e18dc31780a11a0e095c1ae40a188f609ac00f862f0c72065c05082c11a39065e00f862f0c720b0468b40a1a2c611ec22d826b1b7202848a0862f0c72065c3e486cd0eb6030411b82c189d60b021aec5db0c110b060c2806b20bd08de293916308f6116c037801f0cfe19e433e867b1a26346468a832d074a2ff411b859917e908de2ad8236832f149c22d8767032e43f46f7419788f61c54376832d032d09ae6ae91e900de36e423d8d7f1b0a362c196867d0cfe167c31786390a4e13ac6ce4237890a0f920d8cdcb0c6e18bc6df85df01761cf2050c0a1054e0a946d240a1814236ea0cdc5271bcd065e132800d0406068c6d585271b61007e00f81ac8177372c2e68d9e816f1a341878bac81430aac6cf407da25a1ada037c47523d100ce0e481cd1ab206c46b8401f806601bc07080e901d6007c03e8d2d1baa025c8bd82c308ea43fa03ecd25003f01bc07580e9003e01f405080b71bda02ec6ec40b7803e01f433c86370c5e065c05b8deb1bde09346fc85d50b8e33aa0cbc01f00fa0a1405bc0b70143007c03780e901d601f433c80a11bda373c0cb8ddc814300cc00f806f01d2038c075807d014218dc3178d3b1bd21d8c0cd806d23c60acc6e38d631a6e0d741268dc90baa171c39e419b80de038c69480eb1bd201f469d801f00fa18dc31785df1166173433c8cea814319e433d8dd51be637ec6d3407d80de03a400f86810cfa01f423a91e91b9e10a4019807d08ea47a403780eb01d2066c6e7832d0cf6007c33c80e11a5a025c45580df05820f8a03ec06f01d63792037c06f22f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c0a7911d04650e3e1c7838d0d111ec625484ce8f5f1ae435382128f5b0b8c18047ab83be059a3d4c2b705a91e960c081f086f7011c1bd472981c600d439447a381c600d403a479b8aa21a223c2c1e10f091e660a0814902220c023cbc4a921e51e3e1cf83e48f0f04340b743a983ba01ac1d44785858641f23bdcd2f09111ca639480748ee7028c050c0a10d8d1d9e2a884d08ecb0be4391874706f91d8e06480c706e5113607a844d01591d8625f812e8ebb0c2c8c84759858618323abc59103ed1d4e2c981f68e9f04340b3474d80a603c414780aa8d4b08e488e86a48e87464c908437b84020dec13347418df60dfa39fc07522321a9239ec72b0e411cee36f85868e5f0c9c0b447298d7245f405143278cc20c8218fc31f0c6a0c9a38fd16507cd0c360e6830c832f023c0cb46ad80ce1ab238ec0eb24291c6e04a90fc8e33023c8ef47158bc239ca387c45f1be91c36047915c8af7007c2bd44098816102203cc06100f101d6030807480f7018403d407780c201da0d0c091034108ce0328232814b023c05242678126099a0d1c09103450f9e03383e68857025421543e580ce0f921f5c06707d50fa603383e882af018c0ab415180c605420a9c06302a5055603181548147023c051442f812a10ba385c7bf0f511c1e3df872e8dcf1efc37346f78f961bda009c7b700251c0e3db87848db31edc36c47018f8e362234fc7c70d3d1bf63e387648df71d3c3a646ed8e9e1cea375c74f0e511b8e3a786fc8dc31d3c37546df8f4a1e8a369c7a50f1d1b463d2877a8d9f1e9437d46cd8f621eaa316c7cf0c591b2e3a1879a8d8b1d0c3b946bf8e861d5a35dc7ad0f2d1aae3d687868d471f2435146a98f921d4a353c7c90e0118b63d9862c80271a9c00946a38d46004a34fc69f002508e603282388d4b042c03191388cff1964339466f8686431a30cc09b215509ce04d82728c1f03fc8344437813a10da059c097016502be04b80ae8873027421c443d813a10f2121c06d048509ee04d827a84eb026c13a4277813609da302c09b20a509e604d8278867719ec19d453f8cf214fa2a0c6790a81150e33c85428a7b19e429e416780d6059a0b6c06b02d905be035816e811701a404540ad812e02b2055c097015502c604b80b082d701ac0b5416980d605a219ec67b06790ce633d83388b8b026482141ab813206aa0d4c099035106be04c81ae8a8b19e42a240bb884a02ea2cfc06d207915a600f8d1c8abb007c68d4485803e345a23ac01f1a2910fe00f8d0e8877007c6864429803e34121f1c01f1a0d0ea6161919c873b07440358181223d0e6635d87b70e3e0b221cbc34b05210e4632c866e86f7028438b435d8e3a1c520a7c1c500ca0c3c0a743118b2641da134c09304d10c36186919102ae1584371826b06bd0c362af855d0dc20d7a140c57d0afe12c42a1426b8f321d02132c6830d0e0e4a11bc3990d0a0e420cdc1c90d7d02ee01982b50cf602ec1bb80db0cf218dc317819b19e2030412b860b0bae078c6f5419b835a00cc15a867b01760ddc0f0819a817700cc15a863b0c5e19ec19281dd06e602ec167911281770304019862f0c6e06b405d8d2b0bbe37ac33c913b04c902ee0d682b50cf218dc3178257046e175c6f580bb0a4e099667881e38c0233aa05dcdb11b8e389c15285c9221d02863db8703042500ce8fa8d651bbe02ec01991e30d02078c13280c1049e091c1488de301423604135867920ae460c6f5426b9bb6377430b8dec81430cb433c867b0142379a132d1fb0065078e01981b18496030600f8d10817700cc0d88247049e18dc2de4033806606b2037c04f20a900ce6ef806f006619e405d80c120ae37ac8c18dcc8183378c0f180bb00de09940608de684cb007c31d862f1a4238a4293830d20fe0ca20f1c03303c508d60729108818319e4293920081773614060867d0d0200cc1cb863b0c5e02ec0ef832921f643d2060cd850cfa1a04019839700de440433c8d7b017635dc6c6823504ca160426c82c701810996239861b1b0d08d66c68d770c6e18bc2ef82351b050306032873f038a024406086cf0f6e1d748ac8d82846b173462540b780ca08d2037c0b700de378a05bc0b7057a4652037c681006602dc04d82bd0cf609dc13d8207053201bc078802301be11ec0cd843a846f18dc317835c80df361401980b7057a4654340809b057a19ec13b827b040e0a640fe8023036203bc06f847522c635dc04881c5220201bc36787b70e16466411a40b786f6378c01980b71afa10ec33c90570335078e340867d0725067e36880c0817700cc89f843a816f368c0199101038a024403280b701760cb41018dcd04ca1c643cc86d31bca11748c740bb88f619e42c084d9220207140488db71b863714076845d01821b3c6df87b7074a0fd48f840b780ca44040e280b7065a080c0cf8e1d08ba02ea0cfc67f0c5e19f431c852709d616646ce40bb81223764076870c816f371c293843a8143149c551406f9b0e117406080ed1af500ce0d68ddf0c5e00cc06d91e90c6e177c31d806f1b5638648bf80b701b647a470c917f0c5e18dc2ef867903be385c34691c519da0674544406f8066036c8f4862f0c6e177c31d819f065201bc0ea80bb014235dc1878d448143007c05081e31b5234342e382571b65078e05081b104ae383a050c6790cf6) (ReplayFast.packedGroup 6 0xa5440246b3819a033c1b688b7004e05bc061809d0e7a1acc45581f71eb51f763ee8f2c8e7b1934170814b10110c6604c880d033a3cb2140c0cd004e05bc6f388b7019e0a0418c881b0d660ddc066802702de379c4448d3b02ce24fc04b873d0fba07b448588179dda06cc75447dd9d8a06cc748473d81323d1448581ed1e591ace45b8889029637644684319819a009c0b782811a7622dc06780990e7a0db418c880d10f2067444e83531e6d0c6601380cd02ce05c435983190e6f0d3c5ce43198296208c0ce864d05c2027404b808d0136026453283311d723ccc74587370e7200f438386d31bb23cb418c88cd0fba41fc15284a50a2238fc29588e101c601dc2338563220d1ace32682e102963754408834f0d651cf6066802702de0a0469d88b702ce052c067873d0d3607b42d1859d0aa60ddc40b885d033a2074487485d8c9a0b84415835b21ca210e85887d2903b02640ce881d12320d6c796481d833a1294288852b0f221bb48d188f3091e241a40bc80d110a067448785111bba21f239ec0cd004e05bc1408d3b116e052c04b8099102e1cf44478dca8e7b009c0a580cd02de34ec40b873d10ba0d1c184821d10851cf632682e1033a052c39e8027019a05bc69d835b1baa143448c4817901a207440b850d128e0d346ed49478c9a0b84359490f81323cba42ec099103a243c430819d025a3ada359c3150cd61acc3e24809833a1cf619890b10e6d0a0606680cf06ee009c066811f02de379c45b814b050220244448947068e217449f873c901322dc40489611019202614088b7029620244b0c19d12c12e761ad88e092c30e746f04809823e2584408834710121cf41ad882a92c30d3c39e880906962012140c281013a00cc3444947873a258444442818502251a4b0cdcd11a1251e1ce88931b9a236434d89468503009c0668167073a047c0b78de7116e0a0409d8b9d101a2214444819d094a14342618775216625846f4c5590a552e762c18de7173a242c49f8f689bcf027404c8de58962150a5cecb9d1bc70d6c4b04b9d9102067440b850d1bb5220604c8f2c8503160c04e8033004e033445b816f01a2005c04c81470952150c440885110ba20240ce887505020d6c2ac8b9c91030334013816f002e051c25484cf073a047c45b814b1bb6145c440493f86b624fa440c09b11021cf46f0832d1ea9378604c8f2a9bbf00d403b91dd0e19220643e83cd11011cf632682e105f61cf418a490b92161434498488f910a14344474ddd891e22026edc09b01323cf47db832d1fc5376632682e1069e43226c3c3491b0d375e343839a9bab025c04c8dca9ba7196485d4dd183663a4a456c5591159373e79b8e9d03663b726e6cf5b069e0d544614dcb9dca3cf40d98ea09b9305846e3c4a909e1082e105820d0c8537163c5879f0b11370e080849a9b83042c6d34dbf8c9e1a426dec0fd03a6037a6ddc0fd1b73075406f4db79eba3f2c7ef81d3056a0e241b6404d809a022a3e6c7cd0f7136d603584f29b6734348204aa195420f926d8d1a50a5536be293842e9b5b1a5c34441a18386042c0d04761808a1d826d5c09b0576037a6d4c4bf0a3d369e031913c9b4b041c0d98da1838606848f981509b3f080c8ea4d9d84024752305c65f0c850d7606580c90c150b2614e82c906ba47526cdc1d7022a05ba139c33704e5366632d86729b2f03cc0574d95a15a1d226c9c36105d60ce26c8d0470d1d363e25184f7098536368d98d8b8b12362636f87d69b0f0b3c1cd4d85843a0c026c1c6990d1135fe2a684ce9afb12c429f4149821e06a20a1c1490032050a6bdc3cf0b7535e6267863d0b7535de25590f29aeb0aec1ba4d718956133a6b7c5f90b7535a602a844707560f726b3c6710c6216f26b2c63f0b81358e34b86729abb15642c44d5b8a9212ac2684d5985ca4242298c55f0a61355e25187770981355625584d486670d4c1994d5384520c1a6a8c2290611353e33084f49a9b19841914d4b87a2352625484d29a8b0f4426b4d43868e350611183089a7f1a6c2cc4d3d86aa0c5269dc4a909a134e61a386889a6f0b8c1824d35868e0c0a698c3d50b8134be39b90ad0d4134b63308161064534ae27d90ee9a5319840b084ee9a4f0f442dd4d258b5a00c2691c5590a59348604484229a3f433c3c64d1d879e116268dc2bb06e51dbe354876e9a331e7c3d087770f7a130c312866a9a2b345417d4d178b5a16ac0184d158c4e19aa689c61d0b1934461a286889a1f192c3358d0da39a0dfa685c12d0379342611183009a0f1ccc37a433585b60cd2682c20704e9340e1678392991f323c37c4cd38122023c0dd4c8f8f7a19aa5fbc4a50a5d2fd615d833723552f6604b80f101bd2f362a58542977b0154056442d885a489c1d5906a8ea703fc3a94b9d8f963d1a5c8d17d0eb50f9e1f3807d00f12dc65b88e51055e3952142c1d501fe0a125c1c6db0d852dc615182a11cd12a8603e807694cb3d0c77581b31d4d28d602480ac936b15cc258853c8b8b075c08a81a88b4314dc2e2459b8b421a0c2cd48b3a0ea425c0fb48ab8962151c2b5853c8f9f043c0e781a88f9706a4886811b0a790e361c691a1051a16440fa438d871a03f48d08051051602b43cc8551071d1f261c481f081b303640f847c7851a1a223dfc2b505a91ede04982a722511ece2a78450829f)) (q (ReplayFast.packedGroup 6 0x222a47cc7cd2359222e0348e5b1cbe0fd472e44cd880a133403485931c8510fe03480bb087d217e1a482988ff319348c490c08b9f0a946e04579804200540a344cd80d23982207c025002a112426683dc8177035c0368069004a48a405d8484880b101471b83ed01ae034c20785cf07f20ffc1fe857912823a9c2bf8e208af30fb403685791bde3eaa2e7c40f1c6e38644a480690b9e217c4a085e70ff23a0242fce1912920fb406b80c500d23a9c48e85051d02127438a45cf881e101471b80d701a601b403485e10ff239fc725857912823a9c2bf45799c3225242e785cd0cce1ee46c8894a881f101471b8e1912920fb406b80c500d224342888579081e39bc1f78f32881f38dc70c8949121a1444034857907da0edc6f78715081d15e671b8e1912922434288840507e60ffc486840f9e8e19b2202ce371c3225241f680d7018a01a442f8405121a144473a901d08063a4a202c85f00d2103c73a8e6b080a1fe2207c85f07da035c06980c5081e40a480e84032046125c2a884cf095215e2207c40f0ff1217e71b88f907aa38644a4890d0a223fd23fcce371c32252471a851d0a0a1fe448e813b1c4a217c4a58661235a222c77ec7bb1de71c8c8604ec79d8e102c206902a9d8f408c20790269c6b3bf40348e351d8e3bcc2058ef49e8f1eec77bc77709913b1e77e8ef71cd2164c7634efd9e5a0fb477e8def07fa0fe477c4efd9e5a0ff41fc8efc9e87035c06284989dfb3bf477c85931d953cb60348e329ce71ac43334e3787da035c06280690b06120c7398f2d093a38da796c5830906386479684831ce60fb406b80c500d23cce24e8e7a9e5b145c285851909fe1ffc4898929027638944378661112a162c40390c09e4716a42de4eeb8c7a18c42784eb985564582754c6010d1d3a9e32e8e249d27127481145dd8e460bfa2ecc5dd0c621762739c48307da035c0628e7309060fb406b80c507fa12747f94e919d22103c1fe8ff89d233fd41ff90069ce712747ff4e6987da37ba272c62b0c4e13923e3c44f0f8d1d9e25487669cab191c3474579895615e2728c35321c938fe0e18dc09c2f034c062817103f2385a714ce291cb538ae35786a087cf004400283e69c530fe42018fea97232e440514e278cb623323b2c2d90ec9388e06b80c51c4538960358dc69c4717dc24e4e1d8d520eea70cc0691c32398470c8e1c9c4301ac27980d7018a12748188f23204a0ff426f88e69c3b01ac279806d200a3fdc78b8f9d07fa137c4738e1b0cae24842e585fd2015386e2fe86749c33035c069806b0afe15f432c84b109e1385e0358e1300d2390a70ac021002a0502709cec302e63c12708c0d3018a07ca707cd910f39383639d87d69c130354069806d00d60c7c32d8325119a0bac1b94e0786aa432c702c37d1c071bec3ec4e018e460bea403d0ad0f411f8640387e09bff1fec3f783e10fe937f601d83f30e3137ee1148df99aca0c026fbc3471a7242841cd4df580da01ac17183249be701b46f8c5a90bb537be06b80c509391ab635e875f07f20f940038076816f1ab405b4ded8c7a19041074deb85d6379e1a2833a9bc70e7c1f883e49bc307fc6eec2ad016d376e02480ef01151d563aa87689bab111c6e7c3ab086d14de29b904a9b9b070c08581569b2712cc1d98642973b06040b449b58a9610cc4da4a659a1a19b24b0c0ff0b3920564b087388fd30d046c947e18fc21fcc09687e8900f2994403812910292996093812510b125960358169004e037a4b0c6d30a551e2629581bb8f1206ea4a3c67b06821a2249fc6490ccd24e625489358cc2190a48cc69b211d1cde31286270e6d243e25585930a7e1f3c6ad490b8c8e199a444c5a91111241e33084ea92070ba409a830691e700c481f84d1026607c21e9c5590a510f161e283d3006102ce1aa837e80ab015405948e19fe239941f98ffa91a3195c466c6990ce1227644e88468e7b025c04d873c913b025c04d82cf11270874149488f87a2107a273c77f09cd22262f685ba910b07b41cd4881891e168a43ec089032121e617d86eb0f8a19aa42ecd190b11214610f829290970b6409282fa906312a4412c65d09e1208e2a68d3a903b0d6c1b8481b8f761c8c8d848118a1e203625284c2852b027404c85490529202625184fd09851cde261854585f60c66375877c852b12ac2a14281812e026c14b416f8632033c0668281052a0ddc01380cd02de374c2a288248d67154c29545458d660e747ad4319852a0a0445b8027019a05bc067836d06321cdc41282e1013a02642a286ed0662067449c84b1179a240a2a2c0990fb2151449c8805833a3cda2a2c09d013212c42a289650aa6432a39bc0cd018619fc34186971bce07dc4408823033a24d218cc027019a05bc06188970cfe1a0c34b8de703ee0c644444295916e0c5414088b7052a1a6439b4295819a009c0b782810cfe212c1a4809701360a5239bc89706b6259218ac737113a0d4c43c4281916e0a046f1889285030a0418a88090d0e025c04d82951009202618a8281019a033c1bb8808852b0b3c14a48098d661a1c341839d07291ace04b80991b9d0c5614088b7062a1acc43c473d843a0a5a359c687012e026c4188295052e0b14108837d0e8e1c8c8d8821d10a10c561408687116e052c04b809b05c219343598811062a1c1c3a4837d058a) (ReplayFast.packedGroup 6 0x143c6b650498a02145c62d45dd8bba1eea1e9c4a507a5411601882f30e2b12d432144098e2a1022821c6fb06f940ce8198cf4a07b43046ca8384a06715646775031870a4734334502ba1661e72813c127237d34ae2518d2aa04b0d4c34843e787ce064219ac335218646c2811c7c30f8a1b7c37d858d0c420e1280ec7cd0cd536362ad84f706a63632805c2cf05313fae24785989f970f3c2e04fb58bde16f2695c64b1a553dde28584f718d13bf677e90409eab1df437590c09e8f0f647a1c22b0b813ce63de91ac9b7f18046df4977825204b44bb4f338b9638d2796c21f0b81215600f88549d8f087c2e14eb98a16143463e4ea7843e16f2749c21f0531204e00f88129cfb007c4724dc189fe32ba6dec5fb0b85082610482b904f5368608781469ae7142c28684f718d535b628584f7139135ae28089dc9ac3073c0fb4d5f85a20a625ced0d30985222e285850d163d1ede286850f133d1d760e287b6881f193c20746ad81d61ab23a9c4b11a511c0608487008e3700fc052471381ce028a386c2b51b7915ee0858da08a63129c29842a7854e45ca2b4c4650e3510be22e842e890b076c6e044759046222a21fc1d1173910ee1a390bc88530d5486543e383aa1d4a1bbc0e30e19009604880951ada35ac0498d6123c6357c8c28d730c6e18bc73e40238cf6008c06a827b0042034c87b914100d601a421483e3021611d4012867901ae489c2428465087e01b421d829f0af615a42c084d9038600cc8c087130eba0dda005c2e5001514de0ed85368e7b0d2c39e4e918d2e19fa2d0c1db0b411136028844c8c0b0ae430240b78b9a02da73fc09101260cd273ec5cd0bbe253a73ac6b1208939ae0488095094212ac297892e9cd317ac3384e6185d60c82404c12910112a862fe90748ed7241c1ce400b86860ce2000c76b0002002c5504e598c820c923c3c2e506860cea1f3c16d0f0e064a058c0f5016102de1f380b69c9f015c0a34817902e3d126e8cdd11e5d33fe2a684d08cab1954325865119fd252663f860118f11c564a487148813252473e84091d0125264a48ec68a6f046c29b4a3581de28d2725c04b021a060c0a04e3d895614fa71bc1db029138d632390490d1d10be1d0842e8c33082430c47a583a203c43d24dfb869637ea6c9c01d1b260b8c09f4609840a090a303c60701ba18223b7c4010082039c22f839f0ede378c3ad91670d521dc41dd850f09111dbe200804101ce13f428183bb0ede1222716c4fd0a0614246604df7809e1054045491d83e624640f8490d923a24342808908923b143427d891c9bbb17346ee44c1894a13026f7d0df0d1d372638482329b8314e40d5488b80d613cc06b80d31ab615f23e7c0d3018a07c200fc01f00d2222c3e7817302ea397a3e7c7cf00d601a471d83fd1e29222e44583ed01ae031424e80691b82390c6e087cf003e047c03580690b26397c0c78db51cc2136c3fa4dc1911637043e783fd00d63c543e783fd00d21f3c00f811f07da01ac0c78def0b2636d480284e30fe937066e487ce8fbf072c27181508f9f1f3c00f806b1e2605cc7ae8069023e0fb46e08ff5031e37bc2c98db50fbe3fda6dbc441045a356c1ee490f83923ae23efc4dd0fe91f3e0348e5a8e9b1984194473f9b6a24a2380c03d036604ba372c63d09a918e6036865d0bb515ee2a980d701a601ac0348025004218e43178679085248a487b84f509c615ec48d46c38b5216ea2e7c5670d961b9224bc1ff0465103e30085d0858f18041aa8dbe803f0fb406b80c5004a005400f888b058e103c22483dd0a9a125a207c069080b101472d84071fd510161fe83f11cb10b1e445801f07da01a47728e5f1fea103c1f98fec8177192c335401f803e222a02fc46b00be072c27187df000703a414f87011b4e1adc0018074803f0fb406b80c5093a0b1c00f80bb080a154c6da806d00d601a402f85cf1fea3c547cd8fcd08d638d40e584e3053e03a434287df0b3a1c0412c86c30e9a1c3475045cf9d2201b4034840707fa3fac2dc8258858f02ec20285531b6a0fb406b80c500da01ac0348f2d0182393c72d8e491c76397c23584db07e20a7c0e58e591cd212642258e2d1c86034c0628021002a165c16381f11bee04fa163c7df00be05c40f688cf058e065c0018da6829f18f42e040bb80d202ec71980bb1dbe0ff477240bb880a38dc445868501760b142a983ed01ae035406980c500da01ac487849d0b3a0e3c83081f104fe0d14144828d02e21f3c2e78f131f2a3ddc7da8e9f1e7200e40ff82a501c61cfc0a7830b1b6d173e036806b08d60ff478a8f9b1d423edc79e81cb09c6023c07185ce921f1a142a98db507da035c06a80c500d601a401080151cb638ec271849d0b3a418440c834b068a051c48787cf1152246c0ce8e3c9c6f02ec20283ed01ae0314034888b1c6e12742c88e429c6f222c05d85531b6a0fb406b80c500d601a424e8e351fea3c4c26e81770fea16440c84e3591160ff42c88f609117222c6e0cdc107fa38861fc8ffe9c2b4774052494987fa0fe41ff9032899b008400a834b027d1016266894907fa0fe47ff8405099a25241fe8e150b26401270ac4cd129237261fe8f60929313344a48dc19fea36462058ff292933fd42028e35099a3fdc2c983ed00d601a42038feb032238541ea8f42928319846e444cd899a))) (q (q (ReplayFast.packedGroup 6 0x3f1c4e3851b18bd3f1e28a850d13953d3e7e39019065a3d3a6f7c6471bdd000e0328002978b2f141ad8b7899a3156c6685049a3c241249098cc09297252c49d85551255494648a84f71255493e1e2924b8cc212d41778642a493129c2af90d89987492c9248cc2a49b058418f4c479cbe1ca47504907920e1984320832096bb0d4c1aa8b5c96332c6460e8c370a16311a58ccb190a22143460b524b990233342858cf8a49314442868c76a48744049218690979714445e55217869e26ea900d21713ea157c4f64d6d9ada4802923c9fd0aaa27ca000c06700012db65dc835b16d949161aa924386a62d9a920c1651a9d044608881130c8548fe0ea857e915f074c1b948a9915e156c454523d903646b291dc3531b7d48de03580d3246b0dcc18f4cdd8c92337279cc21f052d27ae79c8e5489fb13f427d851513d521f60b0887c995748ec27d851513dd13f64ef8509195510c691b92350a2613f4635442d88aa10b4218908093bb144428e89dca47732bc28489e4a47348e428884fb18d148e66308505195d30be6088505185d0bde17b84c6a46f32c44f3850718c548d64e784f913e11eae27887ab09d548ce34b8d9899b7193c66d52318192031c1ba522f8d3634e20a6c14d1e2948b61aa837ca457380c348522986aa1d0488050f18cae1a5c8784db18ca2157c2538db10d1d489606585808917124424580de8d6b154c35a52238f2e2ae28cec34d2339487e582879716054076323901c89cf139c3dc45af8cbe08fc2d785daa1d71984875521d8a2a13ec4f643198632131a902d2050e41486e0cf86bb0acd0e462f88390a433362c3494e0f9c1e162290bc5590ab627aa90ac37f1b2b365417d52038aaa16222a2c1290a8948069008c5b0a06271a633d20318ce13f44e552138a32318a907cdc30202037416a520b8bee0e42259c5fb24110ed625983b4a413088c2df52078966190a902d0b30a55480e27c851313d9480627f851913b947fe2ad8ea8a3fb0f142dd4d75a12235d419d51fb85620ce28fbc477087109d61038274a127145484951f18d3e1d441de50a78cbe176a3a6d0a70cd50f760b0874c805f006c01783dc89d313a4321460b8b52182a6f4c4a51bd147be11285c2a3db0f242e051e1a3c241228f4c50d0a2214544e551e58ca61a428f0c50f0a2631d2661ccc30a2e31928efc2d90c9a0c4a8e8c39d09d92c668e88c329117222c58f8b490a162cd2445cb191116145c58a4b199632144459751d18a2e3042824ca01139e142c4f34d73803e1fba155c2ab1ae641248e851db80d206428eac2f106710aae8ed82ab23a9476e6568cc10a0a317a155c4fb0a22319a0cdcf151f36397c7e68ee51fc60aac187817301d2066a8eacc7509f2335a8e8ccb109fe318a8e5c6470c9a19245d651c58b5a085c2e051c38bd22c728e0c5e9163146fe19d833d01360bc28ddc51b0a02145c4e442f385e6142428e8c6685e7272c28289ec85e30bc41798030a37316b41075127a24e115a13ac2b104e946de11285bea35f0eac21c51ab8c8e21e28d3c67b05e216b432151a58c4a14ba39dc4ff0e75434e869852aa33f156c2808e0d1ca9175e32f823f0b5217bc2eb519d8a56065419d4e059c0a1a42730c3611cc1466e88083551c0946662ad85011c6923461e888888be717cc46851978be641ca20ed16d083945863f4836122c135c62a48d70a32b156c2c4443d875610f28c7c4a920bd462e87082fea30f2a7c4258988a30b140428b8c68a307049483451818abe156466b517f811609828bcd09106760aec13a5173a37a19aa8b7c5ad042e16f2651c6470c92328a8b4d0a712151d961aa8764a2ab08fc8aa50938252424a8b2c1271341458e2ad868e9a4b170c2de83d91a4943761a690dc9eab3d546c751458cbe45124b7c12912dd458630c8e60a2bf027c0df46e18efa1b840bd515d83da16728adc2d905f145660ca853ea2af0d0417583610675455632f8e60a2a714348a8c12d2125453e02980aca2970b1414851498a1a424a8a2c23f0bb5424e39b9092a0d30d5483451438972069c29f5141825a44fe86984c6a14342845a847418e821f6289ec21f052144ee27d8cd4a2730ec408d9083244d344633d8d108ed71dac279513388e21272897c0cb244d177e32e85dea0170d2480545dd8bba19aa895c6f7037d4386870866ca2531a3c3098586a24f489c2388458a247036c1ba51218c4a1a4a24fc589093e199a6c1c3491b05447e087813ea23b120c2c6511b8a2e141466a48ef803e23ba88cc01f1189445e1aa8db2a22b135408f81b8a22707641b95111869a0c4a887c2d905f944163239104a21712cc0185107a3c219aa882c129237d440632983550d2143fe1d99226a1fb04b487d50b5a16a2fda87dc6a121c246b287cc479057a43e2106c20d040e16f287cc27b005e489a87bc5e31d523ce679c87d2a1eb178c49f50ef879e3b1a86fc63d0c6213aa867c5e90ccd43261e78888a18f0edc2dd50bd8c02178c87c50b183ae42ae08a81aaa1430d545745095a1522c72849c66b173b1eec39187771739423e1db85c0a0fb03fc24e4c8f991e06e283bc61f06f941a635790c0a0ab17ac2d49054a0c317e476346c38bd61b0a749c2cf1d253aa63278ea8a0bf196427550558cae1752625c6011895414e3008cc4a09704b4094897e9adb) (ReplayFast.packedGroup 6 0x1f4239fc06d00d63fdc7ce831f256a0d3447c904d0b9624822ecc3291236035c069857f09cf01ac960432981ae034c2bf85d90e7e12ac0c589430652386447784e1a1e62402194c6510956152429f8195023e01b4035850120523eb479284e109ce323c03684ab0a9214fc069806b004206a440582eb23b20ca239fc4ab11e917664a1855b0956007c43192c6831722a406a80d30bb2196c1ba86591c32246c39f894300d601a40fd88c50316356c96592510fc2140c8b98ec4918b17640fd806b00d2008400a8191027d22a639f85d912864b14280850d0a2e22a446788cb118a1e5c46348a992861cfc9628501115217640fd89430e7e4b1428d85170a1a008400a8661120a04fc23a87f2920b36d42a9806b00d2008400a818b028e2414214887b0f2e21fa482c8f10f2e2412214c3550e8210a2471d0c50d41237e21488db9c06496a39fc8db11c61cfc06b84d901a615fc70c8963128601b403590291f5a3c946c5894a91b7176447188db0e7e386406b80d501a601b449486610cba22544a9896306ea0d548088fa30b9a183480d473f8bb2238c46d894301aa034c2a988df0e7e196c32c83751c8a24ac95ec3551fc5237e471894309b2237c95e495780d63fd42718f1491bf250c2ad84d900da195c4ab801f258e17f48038ff50b963e6a46dc94311b6386432c88de91c7176496a88e30aa6250c6da88df919e156c46f52d58c8a250c811866aa5a71f0c36f92d18c42163243bc35310ed4b260fc8f60a2e7233c1aa88869e531984495471f88da07fc38f48e3928619148b945d99e52035c47180d30afe176480252b3803e239a794c8e31e524b228ecc34d2039456639a88189e6706748ec4f2992861404454490d825a430247ac01f10c6239a454c01f11ce18cc4868863a1e623d240cc2db066117662a985d92592238c48d8f2912563ccc45482db0c8a18cc8ac887910c620628acc0d3004224342a481a90a7d3cce4a188e31e52246c2a985d92592191431988191e66391416c8863218221e4393890d0d9e15248ac81b89e6701b403592b29e534b244a1850101761eec3bb88e3003e4b1c2ad891b0bb218cc4138f291b1e245487989049e53047c0968d5b1229218e096811f1ab624222ecc94311c6216c06b80d30afe21c42ad8ff71286238c42d88710ab6035c069857f259214040368fad0c8a01b479988630cbe213c27384e11e5217842ec85ff1bdd3ca60358f290bea2152799c5cd1e65139e80e830f09ce02ea967c06b061e3c5a966c47f0835252e32286930d1e0c3c2e688950cbe254a48dc9431296156c2ac891aa59720042ad87f4a593238c4a1801f258a386455092c791ce156c47852c591c624a44a180d701a601ac2bf92bd25833fdc78b84df20094af64b1855b12513916443855b1131238e3198e4525821cc4722801f257a238a960c01f257a0f5447152bd81ae034c6da92a90af9215e3cb88569c8b250c72292bd1b6a154c322806b00d2008400a92c12587051c0c752c18fe64afe2869172a57b250c7228db50aa6191428d91729c8b034c32c8943018a01ac03489130af24aec3ff850f03e6391295dc06b00d2063a95cc6611be94ade2a987cca56b01b4035863f0c620c92959c361063d4ac672485cd1cb54abe05682989aaf355c3dd52ad8cbe37d2955c6e50b814aa61e88d709d270d247494feb8a9e3faa356c45f0d591c6e072871aa4e7151c939443f821a10fa3abc0f50ead0c36031830c9cd3195c734471f8b9a1c7c6ee4403880600ec03b4e3f812238fa404c54d0b45151640482db0a894a9e09286a0a54b012c0454d8586963612951c3e11fe94a862dd916f07894a7e09686a0a53b43a4857d0af0d414a6e6868668a5330b6c94bc12510f142e62528127098642e48745295856e36ea6cacd9524b54a4e04491b782c2063a2d7c2ef05da197c6f985a90b5e0f148db9018a5233b9472f81731e291f363e6890a859b0a6414b82cd04f54a3e2ac90caa51b025c04e8456a517026404e8542a513058c278528782c60c92942d00509c63fd238ad0190e294a0e0ac8324a503058469486411a9949fe377914d1b9945162d49144815f03bc057527d8c7e18c4191527b8b5a085c11d820ea4f30c94191823d06e5336e3238cda93470d4c4d1527783c20dca93ac0fb04bd46062d682190b790836106827a99a346046688ce8a4bf15dc23e5207a4be314a66ec2eb21d5321633092068cab195466e442d885a1662617c51b1909304e61784fb0a22304a939c56b1af9384e7098e42a4e30f2c25684d4a4df189c349526d8132026c848526b83c20cea49ac679126949a61a98330926b406449a526788e615fa932c34f15d90ac631985da84ef0ac413b4935896224d20ebc1d702d11c4e02d85ba84f301043894207840e09e2929c1d7022a059a5e7d253179e14445f352538a1a494a722ce451d95498e08381509c8b3c1c0b98e44a4c30aec13d46af864a0c840ee816885f31abc17c5225818e489266dc65519b5497e606834f1765497627982aaa4b70d4c1bf525985c624d292bc43508a11cbe397831ea4ab3f8c802868d201149168fb8542978b49145e251bb86a62d5a179d1bb05e5494e28b8bc882330c9408c86428e2b198438a523785ce0ba4018501985da4062909c06d01aa48da8f0c1df0321406617780309f8f)) (q (ReplayFast.packedGroup 6 0x288a716ce2d14da04945964e2d824e04a4510450f9c5a143c28a851b195936e604e84771b71143e716850f19ad35ae247906a8a1f38b42878cb08357073c0d549d793ae28044f384f713e1276e94889db1d6605e471d49db82ee05d471949d793ae48744f049d78a1a35aa4e9c9d313ae14344ed53238c66190419153218bc62d32988c10120cd4c0e16c9296a5c312a494a52db825a439c26451a98cf646a41b95217879a4bb2903c6311a4d47ce86290caa3d318fc3188320a24b087c18b443d888e10f24d4c10f0355268e4d189a906aa0d6c4d550d7868e435a824cbad1dc91ebe1729124882311c420844998932246424e441188224b6a1d8c1ff00721ebc1d840f988f20adc07c44998932153c24e471d8d821b1438e502188c60abc8b54fc787de1e3a105c20b04f50ffe2e383ff26220fa207cc06901f2037a737c1df02d10ec60758078855b11dc1d840b781da0ab41fc80b69a5f34bc40c41a19b9a47cc0d04c07980e39bc1fc9020980f0fbc1f98e7a975b41247e391e90a3a145c4f04b7596ea301c1a78bac96c72dd41aa835316c526a64d192171389182630482609347268c4d44bbf9ec2390c0bb8f0496e72f149034a9596e60d6c5df4a0f8a1a2c2c286812d14a9282e61b8a59025a2c424c2d04b13d1260680c8d4c92cf259c4c08a0f0252282a4c0c125024e2a524b3c98512ce04b44c052a58dba45dc1534ddf81c6377a8ddc051028d459670f842a94e301640a34a25801e0f924d2c1e70b3925e64bc8a7102522892299c1db0a6644324d1c9a31349412e82591651455347e2528d1f0a512d861a9835516c103ee07d92a4987b12fc1f889c697e70d548dd4b99971e2fb41a78c3892a32fcc5cc834f187900a6423821f062e00a42f189509e73088c18b4dd1894613ec2614d959ba23b2a6a2c55107aa4a32626c3d10f6125562a68d4491bb0a540138017028122f604b809b0d0a0a5a44bc2db1b29214632d86748053214401485e1112e389c4ae4897805217844ae80cf0186025c04d93030d0a3ce416a433f81360264175833e8053178401485a91d4e211a014c097013602642f088471d263a9c10f863f0c620a5c19f86850ce2033c066836d0052090c44b88dd117a25541a78c4c90a3211c04b809b10a147562a385429a070d24681433d813602641a2833c9ab3026c04c83431ab11b962a883d50dca34c25e6c02d096e2f34970853c834f0d140d3827123a9069e01881a7237d3d0e1ed8f4281e70a5c07980aca63f16b410c8d30a4570d4c915925a82430b7c09082faa63b0d4c465925aa3bb47741bb531b81ee013298cc1d31a99054e0838152a62f19348c4915aa62b44b43c1407d80fa246a989cc5f025a297a988c07d00f54c3e8968750a61b117c82ed05d123503be20f842101de4a6e2258bbc9723039c5c8891aa48f0724931440381d6100a8a5c1e70ae21672855d0ab1ae94376326929a9fcf29d40948a2881df03d4077842091eb011447a4a03a402491c50145359f3e3c641878fe680170a4486e800a84c70d3c197837d04c6452a1d8c3b10a6a489a985cbcd261338dc29e530781ee07ca982c11f1a754a562a883d5099d1c5638a803088f711ec94a53038cb619c2935c1db24d54c0616e82faa41b0184074829d033d0e661cc920ca5ff058427852fd8ab2395297dc54703551d561d0842b0eaa0ef2057c049015d4be62548d28a5ef208c2a692f580b2133a979c10f022614fa626cfdf0b963e425bacc4d17820d6c5ba40b788da02da978c0e300f10af615e827aa5df08fc12d52ed8aa2135a4b0c9610b31028601f80a10e3505460858150a35f11048d752eb9a7204fa974c03501454b9e26f851ea5cb00d403b51af88e246ba971c2e106614b860ed81a8a5bf016c96ec3cb00613a2604980911d110b2610082c8a5b7110424c52d9874a119421552d79f2a0c3c7ef52d58d7e1b2270dc65b1c354b3e2d485eb0b79075e08a81d6a133012c84c52cb8766150c29f85bf1f6b0eac8fb43178b523ed2032c06300ca0c5a962cddb04b14b06086816a8d63429435880ba941b049450652518cb219d2703c61f1c0d476611191d906021a146b351d98c7e16f28acd237006204c4181512586860c1a1d9c63d0a7e150c1d991f6a17711dc21b50298c8218d4277481d8c02178c40e5011858a097a0f2c1e51f5b0d9c11b47d58d9a1f527d1c2230f593c961a483929de717cc2fc8e270b3e096a762d08109d538f634b86709aaf13ec6ab90d09087194c42190ca850b0a142754e1783e607c42a7838e9c07074c8924c8f83961374931495788d6378a4a9c45f09be378a4a5c09b0572037a48dc465074a0f92482c115090923d61cf83f1097e0eea467c0f508e2110c056801d086d232e8ac8746918b152471e48a99f360c3c7f1473f81d201e22ecc3cd0fe1139e10885e104b90ca606b80d30afe062c4a1806b00d20ca40c784e70bb21cfc3ff880ba596386239fc503252117660358069031e24a43fa86730d32385a273c06b00d2063c27387f50a364a42273c06b00d2063c280929125964012194c3291256062c4a1806b00d2139c280850312c6200485d81fb0321139e194892b01ae034c2bf895709cd0ca60108015028e035c069857f031601b4194891b1c32176442d89290e7e221c40592cf1f39202e08f90e51de6) (q (ReplayFast.packedGroup 6 0x1bdc3e186df144e12045a381b7169e14042c4858d2406154c2418b41118a2c9458e84ab0a9206541e69114836f2a640db9125169a181c2f28b510c0212842fc903a894312841208b3889432c942408b4709ee2ccc27f8b1d079a43cc31e8d6e835b12045a381ad1672128428085a7169d12862408b47035a2ce45a8855b0b4e12822eac61322d1169e0d68b3916a212045a3855b0e762a8458e453d8b4e47c20d6c1ad219e2c7429e8b330f2e2c9229ec1ad09022d1c28690a0836f425458e41ad944e2d440db8601169a19745928767168212c42a585d50be21d4c6be853d169e1a2c3468195086a387c33387bb15321cd40d6886710d616a43218f4705ae0bc41988afc8bab06dc3008b4d0aa617523b3c481168e15643a945d5a06e17545a78653195a2ba23a9c481168e17c4250cb4f094216222f8d347036f06dc6e98b4f164a191c81b8481168e219c43585f10f72411c97e869115322d041a684b10a9626d46be853d086a1d9c57e835b0ea62ba23b3c76d034d06de4ce81b70f3e1e7482384a1169e2c943b3864f1ce91d9e37b8481168e383c3478b410aa6152c6be81950372047c0938767166512863d087bd228e242a0dbc481168e26742c4858d0aa6156423f848316822c74592854b0f2e2ccc0a1812709422d3c32385f10f761bdc3bb81b689431a641c884a0893f154c24f50efa37a02ea867c481168e145c850cdd3169d42562fd8a9921de2c9281bc55316a2191c2ea4f678c363d9a763c61b0709387e86491c28be3433c87a8b1d21922d322eac4810baa13642bb8e1f163a17c45a78481168e2c946bb92bf166517c670f8b1d0902175426c85770be21f443eb87770dbe3b1c23f90368be32d442408b4723fe17c45a6503789022d1c9548b3309ee42941db85f908313b1e24084d90aee2d1c9548b3309ee161a70fc4810baa2d1c5a884ff21522d3c39d8d8b161e13645a88481168e47fc8d99333169a0d348aa90a08e7712045a384830e761f5c8ff8e748e77120439d8b469b0317fc4f545d596722d442408b4704822d3c2ea85e11b022d342f690949b0312045a386011c6a14345998d4ba5c22c922eac241169e2d442408b4710ce21ac2ea8b4d2642180471a85170a1a146c58e8b33133a352c1e881330272345c2dd45d58cba16a46f88d810ba909062fc9250841f090410748698bfa425a432c5fb22b51b5630083708903120459246cb879e165e2fd8ec6890339a454c8597043e1204243c5fb244d120654c9125169a18743098b510d2e2d3c323869b161e160c4328869163a4d3424084871666144486790bd1c6a1eec3e0834d06b242841a983570eee1e2c3668afd23ce1b541758e1f0d96379c0ca90370ace13045fb83b9085540de8928b4d214a0f841db93488b2f39a45a88697169e165c864848f169a181c99086010bf640da2cbd34d0b2e2cca9a6ca992697087c7b7cd310c7a4a522cbce690d2e2d3c58e8a9916a214448928b4d0c0e180481a85971edd4d26892821f169a17042d2840ea68f180473ac5f3169939a67348b0f035a2a6473a8918a4530edc4444e6996a239a42f09147169e19c432d865715d22d343009228a28f451c9904e6996a239a45a786470cd21f1437d925b268d39a67348b51169a1804327922b268f2bf454c8b250a9e34429a2c54d0b3112865a88b4d0c0e180478041b7824e130c40684c909422d041db853f08b2065404f81b6a68318841c0515d969a451e8928a98829b14240a64e758a9e2c926e8c1271cea374289ec54d22b906b6513867b0cf206b457e819d168141ce8e6925a8be317c48394d6d86920b3c89e4cad8bd6389a633d3410b3e0ce262fc12d0371316e679819d151d08c63008cfa82ab038c01a80750d6e1b6c896808f00c2072c23587df09c6451c007815504620faa61cc70922fa1c6a397c72f02cd27ce61c812d14b52776659851513e527264e4850513b927264e485090a2a316a4e4c9c709f627224f0cd6d18ce317c4f0850719591dae3b5859aa3a347442ce47d589e204343d545d38c0236fc3ea85d285fb0b6c17e534384b24d0615f8242a67b0d1c99e533f833a0d3c8748d0725c54cf618086350ce54cee1b0933985d634b23dac2e10f690bde3bb82f70f694b5602083bb25aa028a0bec06300c205f299bc51b21a1206e40d90d0a66b140405d533396722c3c57e933186a646ca169c2d30735385e092812914a1251e07e8e168edb0f6411580a9128e0d140d282970eda0a62913c3cf0b8543b68728b318fa2278e39a878b21d9266e0d481af03b614f206cc0c901b125e64bc89e3024e04b44cd49e393c60494598494788b2152c913845287cb1a6c4a340b98eb61ae41f280b900ed0b2619682c8886f11c421b4daf88ce36ba997c23b21d5442e089910aa61316ec2d591269bcb4c246f2532d9a2e08a42e041ab821e06aa995c0f125430144056502b8c8213c25b7cb5d16dd383e2ac8e0e8a53162481585289b8b15646e2852a99f3334467c45bf9a2e16fa8f7c36122ae0454191515ba54245bc68b83c523dd43168ad90c522014ca61a59237060d4c9e1a38308a64b1a0c22c430585c604dc182529185c634b28a5c6850d0e452a90ec2e321d533b6323864919da19345d1823f0c8a17bc6f84d538696354a3d6c34b043a1eb2759c02d003a04fa71dc1270252) (ReplayFast.packedGroup 6 0x21c485c819d166e3cbc3a9882301b2164c48e813f023e426c6dd83731e9a0384082933f21d23c0c79a8f450dea0a841a890b32322117429645b7834213ac1a5834506921a1c340868513ce16741d381d103a640a483c8b13168a268458090b9033a2cdc7a2893914d506861a58345069206845158685142e28645de867f14510e9e4b083a6834313ac1a583450d0a29fc612855303420d342db901d0cfe29222dbc685184a0d141a584eb14fe154c2618b250b6e208c33f8a748b6f1a1c3428c250ae20d241a28681069606843b181f10b460dcc15a80d5019e0dbc3308d1b02863acc2548d7f0ea6406407a86430b6e0a4a261c34914ad06861a284eb184a15c4886868506920d2c53f897d0dc2130c3a98823023e04fc08681a10d421bac39187c50e8e434492d867f14b1068626c8a3d1ed23cbc0d08f06898715c488684d902863da476584c306a6385a370c34509d630942b8910d0aa61a14340868706920d2c53f897d09b2164c48e80fd145a050c2618a5324b60d4c3a290151fa6411c30d86948987290c520884317b61294261814b0dc128b634287531046047c84d867f1b8e19846288a2d257a28f2628c2db112e46ac52c4c258d0a1a0434389610b3a24745a3c1d109e5294e5298a511c2e2d1a5edca3d10863ad47768ebb03430d540d04a7f9502292c16d8a7f14ee1d4c411811f027e0bec08686eb0f8a371c32286590cd62a3a5e1c4a909d929fe8258b4692fb25ac4bf867f12da2ef44be4a7594fe267c53a8b4714912e0e1bf87470e921c8c3de8d14969b2d1485c89a0968f439c4064b2994a6294452c8a19220a25b24f3c6870d021a144b0859d039e24724cfc99f1fce049c0928b34933f279c4be812d133d29ae9328b0094d3047c9494a3f824a261250ed26f24d1274e50586a1162126f668d8292814b2e0c05247cd869e4b8a305c353069e28ea275c4eb147e386c5e1856b0aa60d142758b4709620d2c1a48a690c161f346468b4d13a605844128ca3143a26f4610850d184926f62f086690f72411c4de8e51185528765eb850d17b526f65798e5116511f3664685e10f9a28744de8c2118a22f5a50ecc2514d62f6a4dec5e10f9a454c50e460b94d228fc5e1856b0aa60d142758661168e12c4343928b06960d248c0860b25fe26f2617c63f05de47f24dec9bd13a632345a6c515185d26f650e8b4d194619ac3dd87c30e461b7c64f8bb7137a4a9c582460b8d0222243058df305de0f1264fca6b0b122f6a535cc9f164a30aa534c6cb147d293e5468cf722a6332a51fc4eb0cc212c497f8d6e943b28fc5278a1d14d629a416d8ca89adf2f0c2b58349168e1a140fa867f1a972eb47b04ca98c8e2c9443c8bd7025a28fa64fcaf3164a2ca2647c12d199132365348b4d99162c9c0968b4c98a32ef4615cc9f14d6454c64647cd960a2bcc5948b2706a61f32603c687076617025e1c4eb09620d143438d7d0b8a353a5ded07321a12e3e8578c5e96a304b44df4b398bf23a9a58cca4b17da454c606484390862904094896a908704b409289b089d72d1c1a5834506922e3c2758bc31086291e52381ac90872d4483481ac89d72e3c1a283490d0e2d1c1a58c2b18a213ac1ad8c21160a293c59c812d0aa647cc35044eb971e0d246158c5106b60b842588b190c623bac42184ea96331b2c5a3834506921a1c6158b8f069631441ad8bbd05c212c46478b19043e3a9c2e085e1076e301c86587cd0fa2282c77b8c36991f196427584f11087154c0a5884298570d141a58b470d0e2e3c59c855311be2d42603c55316712f369a0858a971f0d2c0d68345168e2f343428b8f16b628b48a9867f16cd2e3e1a28b47179a1a146038b8f1476454c33f8bb2980f0d245bb8b47112e28dc0968b8c979b1a1c5d38bbd8ad62ce2523ca47025a2fa25a8c1ad151a302c5d88ccb05b204b41a79214969f02a409f4b4d964e2f7c615889719512d1e2588687068a35c41e583d51a7637948fb8b389683062c7124b39896235f42e284ec91c7238c7284b33a2a228f2592c35320392c760dc8d07161f0d4c40c4afd8c6a18ec320820a9337266c2a14ae999a233ca178c0db01ba0344178901906d92a6609981390061289e17791ee939319448b14435886a2f324dac093241926760f68192856318f415849578d3644f24a5c45f1f8d03e604e80f8927f060c84c48b381c64b92440c03525e121ae15a8e0290cf05d4647479d89b6255a3b6c06d1295195633286548ecf023c744475389524bda39dc5f923b1176e31786370bb6181a07ac0f525351c7e2a684d68e2319846c9411985de0462166c34905991c3e2a592568cab191c32a4431939210c2353c54f110114ee29d91388d1b0d048df46098c12097a345c0f117790ace1598dba871704fc0a180591ae105460e18150800f07fc6ee87090d4e1a2c1c5800704251a2e30d8fcc871717346f0871123d61c7c38783f71cbe095c8034387870e0e2c344465d8a7242022f8c6331cb1169e2d38c0707fa0fd41f88e6c8b4f38a47f944a18a9e123c1e7845089031a6499e43e791660f9a0dbd25b239a4cda0d6d15d09022d1c0d68b0f036e2d3c2508b330a1a169c49f87c30dbe16343248621220d169e0db9147169d12860db8b4f09424c8446891c2894312846a58b38894306dc5a7864b09022d1c28086670f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e05b914b0d0a1a1c06c85990b4615bc0f582c106920d14275910d1282005c0b08661031e0684144c4f126460afc2f841a183d60dcc06f924d013600a41278f4e81db02dc16086850d0e03642d181eb0b3215bc8a580ed1282005a084c0cf2032068200bc349068a484c1a5801710d60dcc68d82bf21d60bbc8dd8e4f0525005e0b0834b0d0249f4926924b0eda051c8dd8e4f002e0acc14940ed816e0b040b086850cfe0c2c27583450d0e03642d185990aa6452c886817109b20d2c1a488231dca0d4407682890bfe04247908f4d202a05446d283570dba3ab48bb8287051e3f0c6ce8f8485130d441448def15fe0b0e0968bea851337bc5244109868a0b0c13f828d05121d9c1bb846306b204242668f1d1e1a3a1c07381b3101e1d72266c1510af6369436e88171d323a548bb83571b390d667a28f031d1a0d641ab810701ce369a1bbcf271d6236947a842c38c42184c7ee40ed90d60dcc68d829b057e0b0c0768f4d1e6a186c7a840ed821203b47908fc30d4a3eaa076c0ed1e1e186c79340ed8122070c0a886dd22ee0ddc2318da701da3e3c6cf8fb286ef3f246cf8fae858302dc06c834509d60d2c1a48e9105810d465808a4b025a2fb2160c68522960dbc34385990aa644341608377147a2d545778aad178e0b64326835120390dde1bb8b6916ce191c6f78615220d0dde2148b01181a292c16c8db30c9a21e408f84cc85830b041bb834f1b663d1446f8c5a86ef0b041bb8ba31476067479e44cd825a208c5cc4377964a0d4c51c8ba1033a3d12160c2c116f62de45178add0c8e407416d835190f2047c096882316d90b0679e8fe3017e0d6c0ce8c44854f02fc16040d9868a13ac05b914b221a3cf41538fcd0d0a02dc34380d90b3a0d440c28161073a06540b8828d1b96311a153c0b701b20d141a482a709e60d760b0836e854f02dc343868501b216740b8858309d613641a4835d119e0a1c1478377038a1334301860b054e3f142e78f0c8c173e1c78485cf8a4e119c2e78150854f05c426c8201054e1c5c8a681511e29180e7e08f831e3e08049528150899b13640c28ffd0542071472f806101d24014234c0910a4e119c90d4377a02e404c7de81c70a4e119c2b387950d7645344da81511cce41fc78e435d9fc602dc342868701b216740ca817109d613641a283491d420394940835d06ee3c541ce90051b96149c05f8a4286ef0a8471f846720090d7634280b70d0e03642ce819502e213ac1a8839d030a3ff41168e5f1fda372c6fe8ff486a3036427940bf8c1602fc52d4243a14629c20d0c661226e260206cc5931ec102fe1ad8a2e816f13ac1a5834506921a1c34281a10ea6208c09f84cd1d6600ac013810d021e02dc78180bf12fa3cba05fc0630ea616642d18f4d0ae215bc06c88f317b20dcc6dd80e101ee3a347a28f351c820a840e48035032e117c7a540b78342208c1a58753027e0434013802b1d6613341a884eb068a0d2434386851ec203644be85990aa615c42b78dbb11e60dcc07b80bf0bc220c405b867f1b8e17fc3308e35178a3f8a05bc8230ea604fc086802b1b8e19841218fff1cbe3fd48048f9b016e3f3205fc349069613ac0d08823099a3d8406c86850d0e0d443a9813f021a25f42cc856f0ae22f641a2837300563acc01388f301ee36ec2db84a90b0602fc1ae89bb25c2373a1aec8250c1902fe07084d906ba02fc7568eaf0c463a6a05fc469017e2dc44e283770d921b14244840d0c0640ea4e2d01505423f6a4ddcfd9205e186c81644699376271422e8468937707140e18f1c88d33c8473d9035038611a44dd49c5937639ec72986231d0126ee0488061006a45ac4b0914d1e4240547ed8dcd06aa44224bed057178506861a881a109d60d2c0a18c250ae215bc4be806b13763bd47658067068a443475d806b06921a1c34080d90b26247483f8bd906e63be407080fd1c72205c742845f1db200d40e282a1032d26ee1a2910d0696050c1a489c501b22f644dd8373102d27161a2834b117e26dc0ce910d1e5d26de71689df025a265a4bec34509d630942b8910d0696050c0d0834912fa1d8c0f88ecb117e3cbc0ce8e2d13f125f61a284eb184a15c4886834b02860d440d083490d0e1a04342897d0b46247407080f701e203f440b89b7137722fc1a989bb024a2d424ddcb09131e42e458349b79d763ad476c8ef91c723a140e28063054200d40cb845f1de925f61a284eb221a0d2c0a190571b2a0a1c7658f2f1ed23d5c19688bf936e04940938af486a30d24343868506a21674370cb47074d16de2548d7e86a33d8427583450ae244342a9835103420d2c1a486870d021a1406c8593123a0dcc07080f701e203f437088bf13762ff40928875033216dc4118ef91c72205c7428ed917da00d41508d1f12c311740cb45b7834213ac1a286850d021a1c1a4834b06a215c448e80f10dc226ec09281430ea6426c4b086eb0f8a16dc820867f181925861a290c10b6f16dc5b4487583721be437a90ad2166434a370c57101b20dcc2c9910d0dc231144e28843833a049485781b88dc31b8451f929d197a4b6c1db906b19311b863a98823023e426c3708f45033a2e0c33f8cf28dc3208c08f834f253a2e8c2dbc6611b8d0d460d084eb09b20d2c1a283490d0e1a042db85530ae215bc8868b13168a21d44d08b0110e6) (ReplayFast.packedGroup 6 0x173e1a782e124290b0e1ae83450d0a1a1c06c8e91016e0d2c161862d0c9a173c3018b0105b2438c62685e917a9180e41184a923a2154c1aa90e511f21f4439185e9189a430457845cf816e0d743428687068a0d2c748834901b20b0c31684eb0c26186c2e785530b3a0e7427945cf868a0d2c27580b706ba3a44161862d0b9e19345fe8b010c062fb22e7c34b068a02dc748834901b20d74161862d09d6184c47c86110b9d18b6606906915fd186e1a480d9068a0dbc1618edc8c2719341aa8a6b17322ff4301c2d9094a430487187210e4e178431686d10b4a431c26345cf9c0e27aa161c345016e3a441ae834b023e208c1a883550ca60b0c2e7869106e21f6437d861f2459173e1aa856e85872bfc1618a488adf184486e435d816e0d2c06c84eb002e3a441ae834516c90d765d883530b9e154c301835d11c628e45d0819d0ade2c3a1aec3530c06047c411835c8c072b9450a828f15d50d76305835d1471173e1a986850b9e047c41186030c1628e41ac86470c2248aa305c12d1716067498e4603823e208c3428aeb15c6144456f8feb15c1173e44b8e688af70b84391873505f64b8c08f819d104603b22b7c7390dda1b4c3ec91210a55144e4608899122a209c49d834f017d133600f887b085223c21d3c09705250e460ce8cbb025a2d0a1acc37f239a46b2076ccbd025a2d1206cc349068a03b48a580d901da0584330902a84d30d141a491d7137906861a9889706fe1d1c3a286f7208e439407ecb4321d228a2076c0fd002e13ac1a583490d0e1a1416083dd06b20e44134855301da25fc53b8515151d03b607689fd13d206844d040ed81da145467982b316a503b659b80ed19790e461a58377a096261453b8125166d0d661a580b701fa0b041ee8359133e0ddc2a9835d86a60d721bbc3490d0e1a14134435981fa02dc1a5834909d6005c16083dd0d0e1a141ac855304d316741d3816504d10d661a984cd06b20e4428a8377143d0d665a18359145113361a986a10e421c8c82387470d2a18548e943dd8cc21d4c411813f021a371a1c8c969051e265a1bbc35306b22d0c1aec8db21c90d661a9819d21d21bd4823873314390b06342867e81fb1a1433f80fc857f050c3a9813e81fb0d1445b80fc8507345c1ab416382c6047207ec6870d0a03f42b881650b3a09a6814931881fb0afc330834b068a0d2490980fd0ea6208c759813f2032043493c40fd8d0a1a1c1a482bf002e0e9c1a284eb221a0d2c340814306b222fc75b8091058238cc030835d0b463b8c48e80eb0ec603c407e8edd1d0a3b5c0e282a1006a2584770837705063b4c134917723ce117c76f43779dae0a4c87c861b1dd10d761a2834b06b222fc0a185931d850b061a58143068a22fc1608ec286b325ac520851514910b06343868101ee247215fc661068a0d248a5816120560362144c015004201a496140d99a5a43ac15f8372816f1a041a48345016e036414482d70d0a0d2c275867f1046047c3a982c105f61c8437587330f8a0d741bb835914b10dde17d86eb0f8a1c9c36791ad14b643a4622435d978e46b455642d785ae0b6416d893916a90d666218c53033a20645e28357a496250409f42c18bc20a2475342a799da438a144c0b70692208c3a988d90c62389468b810d1dd503661a58349016e4b8458240b79d220d141a480d9177213ac6188a51033a0d2c5838017016e1a1c342859d0b3230dc1448c110a3a26fc8a5910d09e605841ce835d1e6e3adc5b689f28513123c61040d9816e1a1c342859d06921b847488349068a0d2c2758017016e036414482a705822ab45888a0b21d21be4856929e858314445da8b03056706740968b8e851302dc279816102b60d14279816f1b6a219206cc6851d22310c2888c151fd6308a05bc01709d60d2c1a283490d0a154c05b80d9138230c428a85131886482c60a40d981b22ee45838a51137e0674092887481b31a1406c896d14b6144c594920b1499036634280d9051226ac28a8513155a482c5da4289894a0674295878d0da642b43eb828913a6145494f898e85134a7c4c7851316060e447548b0c81b312948258bc71626067406c40b7869230d4342867f051202da153ca590a222932144c01706920a241538511189d0a9e1a48c1a85130d242478c288343067425280d9a40a1a8205fc19d094a0a2205bc55309d60d2c1a2834903421a141a48345016e0dbc00b86870b4613ac1a580bf1d220362144c81525c503665568a591622310c61b8b79033a317c68391a2817f154c1a58345069202fc8d688f90f760a9c5b6872301b20d6c87e8adc81b32d544868aee817f0d241a2834b09d6154c06c8187017e28f45778bb9025a187477140d986920d141a586470aa613ac15980bf817e036414440bf817e18747f040d996da0d6c06c8adc85670d2c1a28349147a2d545778bb905b2144409690e3176a1784210428985122c24147c19d21d90a2687287d10e6a206406c819d1861068652d8bc7162631144f980ed833a21d206cc12d0d4243ec39090470c22395205bc68506920d142b880ed0d0e168c0f5856f016e2f6406f8db908aa232205bc1610cc20a2200bc34b068a0d2434280b722960b0433f80ed01b2005c5568aef12822ccc5dc401786920d1405b914b0582005c076c1610cc201b406a84f106e619041ee40d981da)) (q (ReplayFast.packedGroup 6 0x3b61a288a50f2e229a06cc345128202fc5f98bd4817f1a1c62640b780ca005c275834b068a0d2408d80b715f22bbc57b80bf15ea036428b8af10f2e2bca06cc0ed06fe36cc3a58adb0dbe036497c40ed92822b6c1aa8b0081b3154c2c440bf8a1a346409140b7802e13ac1a5866500ca02dc59e80d9165e02fc3ba880d11161b2c59140bf8d0e0d141a584eb002e01941a480bf023602dc58580d901da2cf459784a5033a42cc3998bf70a561f34212855315ce04ac3dd86f7037a027c22b8b22825704ac69484b5034104ae332888b02550686430894310c903b659e8b2f094a06740b88665076e131c3ba877d21661b8c5fb852b037a10942a9809f1646115407681a1035e3aec44585111bbe104c71741a1896a056c276412ba38219b2076ca71096a043427640d9817e005c275834b016e2cf40ce83491616046c3438681095234ec099813901da04ac3a387bb06fa06841ab8ae70c9a03620d0c8611286345a095c7350f164b8c1988ae70c561acc69440ed869e250457340b7823613ac1a583490cca019405b8b0901da04ac2a981a1168904ae25492f915ca0d3c6ec90dd1b66052c2f0851709de481c58b40ed89d60d2c1a480b71612005c1338bbd168902de08d80bf002e13ac1a5834900ca43a437c86e30d9e1de43d3874b01da02dc583812b0ab22c4a095c5890a2e487a05bd25b06fe0e141a780b70aa604aa05bc0b725f22bb2095c6210b15046e05f84eb06960d240328345023626344cb898f033a06e4367874b24b6268208dc34b002e13ac1a2811b15f22bdc28d812b0f42048a095c345002e0d2c08d8af90a3613ac57b80650f7a1b9c3bc866b02f62044324814b15ea20c457d411b817e005c275834b0692019408d8b0b167a43a4367874b24b62d2a08dc0bf09d60d2c1a4806502362c240db8b448237146c87486f90dc61ef43d38d130cd903b6286880c817f005c1a58687144602fc28b850d1436313450f40bf86960d1450b834914322ef45154065851e01941a284eb0236005c332834b01da04ac4458349017e047c1528f3d1b9606741438b0905c23edc1968a64823706bc08d81da85c32c5c2f39125167d0a96095834b002e1994076888b09d602fc1a48a1914460c4c510428f81da04ac275834b051e0b8415289b714410b861a58017025603b414782e1017e0d245838993036e2cda152c34b002e04ac076828f05c213ac05f866506921edc197898f12d20a945a6432f82560d2c332801701da0a3c17087b7017e0d240938a1906270a9451542e1965e38ec4cc428f94d20192133cb3d0a1a2cb205bcb3706a602dc1474065825601941a58a1501da2b8c2758ae5002e2b9c05f819d0a1a12946e28aec83b744340ed92408257047c3438d3b069204ac61a8349025604b452b412b8256099c343811f1a760c4a095c2e1025a13ac343811f1a7602fc032834506922e2c0ce812b0c162e62189c11f2526471a17bc5ed05ed0b86170811f0d0e34ec13380650626143428d8a31252625c2189c017023e1a1c69d826700ca28cc537929312ed0b8605f801705c22ef454242e189d602fc170826700ca0a94413882b1476408c336866b0bc2192454482f78d02460444485a9249d0b865de8a8084cf02fc08f80170d0e34ec1338bbd149d0b0e2d485c0854b156459242678d0e047c69d80bf002e13ac13393130a2232d4537819d02561a1c08f8d3b002e02fc33283531985099e33280170d0e047c69d84eb017e143428b8a5d18ba067498e8cc28257232c1bf40bf823e1a1c69d80be8247357458040bf86960d145234065802e0d2c1a28065025602fc2868a45025a2be205fc12b097a1a1c1a483450696019409180be840716942e0412b8d0e0d14032864d023e005c2758d3b17ce2f94095866900ca0d2c1a282030ab20d42101c68706920d141a58065017e18742c587a70df6187c1c2412b80ca0d141a4834b0d0e02fc3e286fb01660d42091d11706a102fe08f8a3d15de04b469d8bb880cb193400b84eb06960d2417080bf0406283c13383ed0cd61eec3dc87770e56130c0328123025a04ac5848853160a129426090c90f6a0e8c29e8b0c84cf0d241a58017017e080c507864d0cd61f0c36f84c3025a2c2c88e8b02840702fc08f8687069234ec61a40ed8d0e4c1205fc34f1b660d3c170864d09b203b439a832f017e4b8a076c34f0c9a1d1c3dd837d01b3187c33440bf86fe37643a4817502a21c1c36e831322ee0a941018266816f2cbc2ac8b2c802f13ac1a583450692005c05b80d91d220d741618603017e03b4326834f0ade48aa076c11f104602fc0d6864d069e0b840768a8114ee129425f90dd06fe0be42f0874704220bdc2d285bc81db047c41181ad0c9a0d3c2bd80ed0e5a1d1c3dd819d23be0df4334918d045e0b142f0821104b502fe08f8823069e1a14343836f133e452c886839116a62d0c514886d166a194c095819d017e12fc8d185530ac615847a086ed0e6a166407a87d90e8e3a2c921838101ca0a8c0cb4391872233340968a8e87234c741c88a8a8c070d7405b82c3069e0b8474884eb0696180c30982fb0e421ccc971889718b5184e5a98b43145206748d187390d9e03f2301c35d016e0b0c2758e910696173c3018613034237642a9814b09e5184e1a78a2b168a067497187350e8e41da301c34f21b9) (ReplayFast.packedGroup 6 0x109c18f85f1069a12e425b894111ce192c26089431a1a4cd2260c06d00d233fc08f813b10aa12ee1bf87470e921c8c3de82ff09ce19a225bc4b906fa109c03584b711dd12e63e7843a896f39f425b8288887701ac034843a896f4ad4035806d0be2007c011925911ce355c478442780d601a4213843b83222efc6b9442781a603140f8841f803e21ec0358069031e0efc1be88ef0c9a0d5c0108015028e107c88383811b6a154c266441f80da01a416283e7844609621dfc11f06fa23bc326835700da01a409d885505b2438c81e85e120210e8e03580690312384c6b9439189be3e6a1b9c06b06e63c4426f8fe287030e04288850512110e0647384fb11c90df61be85f91c110dce036806b06e50df62fc80d501a60314036806b06ea425c92889431c3239141be81f91ea63d6c1878f0486fb494406980c500d20f9a1b9d2d71e350d760368cdd24250d5e88c80690bf6107c1e788c686a301b431c85df0bc23602198c64b0c9a221a197c13b2576227409d932708761904269805b05d24b74173843a865b17dc1e886710d0635e2189c67b234e4112102c5ad040a16f2186c7b314690aa67b286231eb10a8e1518fd705523ec2151c29d05463efa17ec0cd1ab20dca17bc46d07d10b861a2833885af40fc26a42c1990a1c52152c50f13ad011625f8045077d0a3e33c8643050712e425b803084cf3d9c7ac423189be3f7a0f5c4cb0975040e7278a710b81021604281eb0205076e1a58d50837f13740a841b796fa2e941f08b92835f031c06d849c83333dac2c28f6c832f12c4277412b89be246a091d08b02a103f626c82f318ea140c4e74007a0123de47ff8ff5000e3e6a076c2311a0103662b49063123502fe3a08dbe816f0bcc4f88c6b0a32335a052c5371c6e14cc2684065895e04fa01fc4af169d005e16080651516005c03284eb058203f41a2803f18021a1c05280bf023e02da05fd29d19d102961598ce8807f00fc03282c109d633ba01fc0a5007e01941608345033a02fc3bb879f01b22f4c285911c81b30b0403283450d962f7a05fc2c100ca0d14052819d007e129407e812d101a131c28583b70b2e2f4a052c0fd007e04b425e806509d60b041a28c5f0df21bd48568779216602946f48b1901b20bf2052d29f17f500fe03284eb05820d1401f8cbb17d606741a28065058206bc5f580bf01f900fe0d7806509d60b0407e8687007e0294076819d174234ec1a7811f1c5503b669d811f163a03b45d940a5807e06bc03284eb058203f43438941014a27ec982929c814b04944218122807f13ac1a282c100ca2fec0d780fd09b21a1c09589b9032e18ac16c82dd05be00fc28c8c4d17a500fe09281db05fe00fc052874a807f04940ed82ff117222ec1bf8385054206dc3cf87a10dee1b9c0dc81bf02f60664072803f1b9a464418686dd0a52109c35140a58dd21b3c36f80a483b71c9c36f81b79aba30320cbc12511720bec90a87270e461ba436786df0e8e06e40df8385033203941508c4d17a614642c4817f0aae01c40cb412b8d0e34ec08f8345058201940d780fd128204aa0d7c34900ca0b0462740fd858203f20d0c19d0f9903f600b84eb069601941a2868703422bfc5148b43033a2d2407e879f0b1611fc2418b1f164e1e5c59a84a50f12027c68e40fd95fe28a45a1819d0dee1e2c07e90cd023e34ec59a41a18696005c03284eb16862d242ac8b5282572d9c8348c0c8247225c67940eda182430c3e640d9894a20348668bf7098e142c2ab80470ea902fe98e8ccc816f34ec6604065817e02dc06c8065002e03b409190fb19ed048e2f480be81db1a8437587c50a2e17a433640bf816e036403284eb0d0e048c07680bf189a1a84391874706fe0d4c53140bf8d421c8c3a387270d9e496c87480bf18e103b605b806501b2048c35087270d9e03b427581a121d204aa0d0c065016e03b48a48a728257452435087230e8e496c65e4123869203b405b80650d0e048c2548c4d252a303a091d149186903b605b80d9002e13ac1a4868701da305c61f8a55189a0acc61940ed802e250c05b80d905b6019427580ed02460674637893119da438c2e78b9b05ee178c6724123816e019406c86a10e4e1b4400b84eb0d0e297c53d8c4d14de129426383b70b2d03b605b806501b21a843908733002e2c3c09180ed1509048e05b806501b21a84390873305b60cc41a687cd002e250c275868718de24c46768b9b189a438c43c8cb50bc214548c089f5185e34b2076c0b700ca036435087210e662c3c39386cf002e06f404f8c77016e019406c86a10e421ccc16d8b0f2166005c2758687189a30ac34383cf2612115c2f08425234a438a06cc345002e2ffc091834501b2019405b801701da14345e786cb17ad048e06c8345016e01941a49149177103661a280b700ca0d2406c812302563bf45aa412b868a019405b86810d0e0d2406c81231142227c51e84d9061644945e086490bba19ac43c87bb0f860b5c37b86e90dbe02944d58d3b026604e468b40a582fe05ec0dc81bf0b1a03ac01c80a51b99048e28b8bb50f2e2eda06cc0b700ca0364076c0ed070a441c3a3811b8c4e3802076c61f25a619b206cc51701da1a1c69d83450696146c28b811b0266005c5a084a9099e016405b80650d0203641bf87470e464304626828316ad046e4d68797135d))) (q (q (ReplayFast.packedGroup 6 0x1f940358069177e017c01080150176000c20f81410046034c06281f30a9a48ba05dc0150042017c09f841f00be035c00182cf0fc901b61cf83ba80bf097405d805f01ae000c167825300da0a2441d813b065101b606b805f04a6000c167825d017601b42f089430a1a03bc3dd8777000608c408f8289a64e0ca2118cd8f107903be48586670c9624aa05dc00300d601a411880bb01ae000c07782cf107503be4a1806d00be1784035850d01de0a2424f84f285134ae4323864d113103be05d84e080bf017c036c0d700060b3c424405f81ae017c001806d00d601a4010801503224aec12e8389028e062c18f80ef1be2007c43d88eb0bc614d202fc06d00d2017a0c7c69b03da0e5206bc289031e0d4406b80c50bf6097424e435186a2063c001802301ae031403580690042005409f85fb0932276c3f2435180d201b41f3434384520a62198c023061f153469c428980da01a412f418f831e01b403485fb04bd063e0c7830f068623bc4118069000626742a683510662000c036806b00d2007c6b9885511ce0a2443d831f06c2096447888a30422206a144c64b05110d46001869b004634e21a1c18f061e1534001869b0046008400a85a303da4baa198c3310a3a14143fa43318fde1424473430f831e0c3c19880bb1c220e8a198c30f0006350c194430f91de063c198801f0176047c4a1806d00d21fbc12f82590a361784108830f10f641043dd8723221e088c42a4331831e007c19480d3018a01ac034813b03e62efc3f7418f831e01b403483e70af10a269818812831f01ac034818f05110c3e036806b063e10ec1a692b711e10a26036806b00d2276c3f7825f04b216e42d340bb817611d20a2c145060d0976001806b00d208c60f6819083f7190467f419b8a9235520aad1350d6e1cfa0a2c64109a903be034888e816b02d403b400b8696002a06ac4fb0d6102ee09d8b4080bf088c12e4003870201a421380bb00be000c20d848f0fe1000e21380bb0702000c2ec87f280bf109c00180bb0fe60d5c011806b00be12a45a08db51dd64964400855308521faa02fc37d084e02ec3ff89430fea4cd43e186df0a02192c02f8588817703bc1c0806d00d6051406a80bb0be2250443140bb8176051406a815500d201ac1c081912576047c1ab819b110e41a4495419b80d601a43cb8dc709e619141f181fb084105561c092bb0276215c42d40d5828a02ec001890906ba03520a2c14500d201ac1c0819106ae02ec001806d02aa216448a837311060c7c909834d06860d642f0819a82ab05140358381257601b409d887106e6213c2f883d11afd051605d864b00d201ac1c081912576047c03682f50512051418f8231061e0554942430f80d63c4c78a84db1e2d08c632584d901ae034c03483e30b0210846bb81fb8bc2438c16c887e82ab0d5c0aa806d084e01a426f84dd1cb63e547fb83e31fe603ac487415580d62e0c1188f10828b0d5c0368069069a12ea05dc00306fa244c05d892906fa000c489838112c60dcc260889481774aec1be813b10de047c1ab835d12c641a444a4003884e0e041be835700d6000c3ff80bb028a4aec08f8155094a128c49b89290ad613ca0aac37f00d21d1c3bb84c7076e106c2478900828b0df400184270ffe03be0fd83be817701b4035834d063e22541aa89628007109c1ab806d00d6000c05d834d063e1fac1aa8800817703bc05d87f481df01ac6da8eeb0aa620041a888f90bc61fea001c003128612f495d811f028a34ac06ad2bb09c201a4035819101aa03bc279815481df0d5c0778155a2e624aa077c553069a15ac0d587870a2610a443b40d5884e0e041ab806d00d601a406a8f111fbe3e4472b830f0bc203bc2108e9d07c605547f2430f86b2437444c40d581aa034c1ba419b804601a42c88420828b01ac25e84e106ae01b418f835d1bea4ab41a680bb1e5202fc49040bb89f6343a001c50d0b06034c06292c900d601b4001831f069a14342c1814506ae02ec0cd8df50c8a017c95f419b9a1e216a001c50d0b06000c05d83310986017e213835700da01ac03481fb1e0a3d747a98e4300be441a05dc50d00d613cc95d8553023e2172001c0bb0a1a160c1ab842701a60314036806b00d21f6c0fc87eb1e0a3d747a98e430c9a410418792bf0f8a11ac0e586fb00060e0a05dc50d01761eec3bb90a5076e1f0c36f838100d24b342c64145884e0df41ab819b0289130e19892be8337047c036806b25761ffc0cd87f51b6a3bac2a9880106a21fec2f188f9069a0d5418f87ea8337192c27d80bb0f8a1bec036806b00d2441c1bf82c5069a066a0a2c2f5097a109c01080150986133427087f5028a13ec77244e180d60a22266c37d084e0bd425e806b0999130e1be842705ea12f403584c3099b0a243ff44c39b6a154c0358eeb05ea12f4144806d004200540a288011dbe3b441a887fb0b9a172c4f544c180da01ac2f884e086e70d5c06a80d306160d541ba8372897322a478a44b782e201ac0348021002a05144ed442780d601a42138bbe887701b403585f11a9d109e0b887ce883f01ac03489da87030e0421d43bf80d6476a1c0c0d3018a07c4035806d083e0c7c1a683bf06ae0df4477801f06ba239c1c08d0e877f007c213887b077e4aea213c427076e01b403585f11afe07ea213c35706fa23bc00f806d00d6) (ReplayFast.packedGroup 6 0x1cd409e8017028a3ce410e82630dce173c32686670f72411c00b87c50df61ebc08f86eb058e18e454646eb816633f20a2c13d0b9e193433387bb0e4606b4860811f238e208c0a246e798160b1c60241279556270c2e7864d0cce1eec3918a57109606b43bb813d043a1b9c61a9027024e310426484b1076e170431f86310faa354a373c21d0af630a22abc557194d17c62418aba829b181c80440b18c6a02c209ec13d029a2e344d38b971ba228da0a6c6e70b9e3ce42f886670f72411c0a68cd918760b1c670414d8dce3ce42e785f10cce1ee4823814d138628141638a088dcf06b409e86e7171a424c4d346e78b9e19b43dd8723035a04f48e390c085af167c12c40bb81760b5c50d46e18bf6088c913414d829a05b40e88f60827b173c09e85fb200d1ace06282711bd91ac614882990b3e4b1209ec13d0dc21acc2f885cf0cce1eec39186b1035915ee6988d450af51b8609e8223108e2af4698857b8af61b9209ec13d043e1acc2f885cf0cce1f0436681ad0dc22dfc51b8bab134e2e5c1f09297176218a420746e19dfa047c37289d90bea299a09ec13d028b07d47b0413d843e1cf41a5854d027a0f2c1ed830f060104f61a58903067a04f40a2428581ba0a1230fc5fb0c3d0b9e2fd82e68da7038c97445438d36150a368c5f7240d07ae1d681ea886b152c21a44238b56108a35dc02d0e210ffe23683fe850b034414245f58c9a4c0a2d7c54b26150e660748398874717d42d7433d8e7a0e8a0d3c33d034d1ace2e785ef200d1ac68c38a128d5f01643cc4397816e0e5a353c6a709f614544d946a7936214245f146a5814e357a2abc0b3170d0e5e16781db027a0e5a29ec0a9052f0a6414b82cb04f50e5e10e83970412361410e82591bb6022c44980c915f910e629e843901b605242ab4695854a401a17ec51d0a0a27ba13bc27704b5033e06782fc8d1b1a3463684fb18c91a3628285111965079e01880d703ce184a1abc30f06ad008e25680228bcf087c16782608b9f179c2f085e30b9e43247918673843e2af22e7c5cf194108c611883a28caf0b3c55e435786ae00ac011461f891e187a173c63f05ce0ba4118920885170a2c6cb46398cd6441c3dd82c50dee457c14c4221844204dc993462d8d36473a310c69b03da1a9a30fc3cf1a41186e08f819a8c27064c08681908c2314342808cae842b006c10a92ae844f089c09b87ae8c172d8c5ba45f18c9217c2301cc2d069e2f82058c64105d21eaa02ac0b100a917c6325864d1729179e2f485e70bc631e20adc15b1dd517b629e8d5a8a270f2c17385128bcf44942f48ab28bbf043473745d9896a158a2dfc597157916266bf85c3095a12be25785888b2316fc2f18ca10b22178c2e7c6cb15a916fe2f091448b3308fc6f845918bc617a463c4589844a085c0184419879e123c20c457b8b5616b428945798192037424d456f9b8642dc24d418983ce06221b5c15d06d60c7a2b4cc9b0a1a32222b1c6612511108e1e485ba84bb170c1e4825c815f032c06d81f680ab015405784228ac3151c3444557918a11dc29e454383da20222a0d18518e514f625585491336043c2a1436986d20dac06b4537802e0a5a289c13d0a250f1e2a883d709a2133c1e3841e87af154425680c5083e0f5c26b4535a5ea1342299c6470ab21d32295c52b13261424595452b89f614544ca452993ba13ec28489e88a2704d4018450f818a107c67f44eb85de4a0a273c36122a913860548458899b056401844c782321aba261c61d0c22467a260c22106090b4e0f782d28977187c308919a896f0d6c9478559033a2cc2251c4a90a9a4744411449f83da08da24cc2cf258a402a249c12d21c5122e34d888480d7140403541bb837614ba240c0c509a10e2e979838a88f70b2c16880d688eb0324832443b8a4e0362213c28906490b5e05d896e8007000c16b428f80060a3a141c00305050b0600182c08627000c189441f80062a621f3c0030d190426001810885e3000c17843c5800616fa1dfc00326510e8e001932c8707000c6dc43818006442a1bec0031301069e00181a686e7000c68b435d80064b7a142c00305090d5e001915886a3000c23d433180062192194c00312690c3e001923685cb000c24542898006406212ec0031a4908c600183c48437000c705418b800636aa07ec0030e1903be0018bd881bf000c3c240d78006037a069c003092500c60018030818b000c81f40bb825a049c4c840b785ca3612035c55521dd01a60928e2a80bf1f2c2a040238006086a010c0fd016d007e1e38730802b04340b440038006017c00a801f0901005605d805f1d22017c0018aa10176017c0118633002a008412e813f19fe01ac03489db0fe61f8432b92b301ae37fc27c8ef48177017c00f80030902062c011c05f0bf2017c4668002803f017c0118231003e3a44959401f803e017c70c8553128608c4011806b11ce196427a84b111d2156447840238046000c144805f0d3203bc06280bb01a601ac1948069177e0c3c0f9432989b202ec02f83291016250a194c00300be1a64144833101dd0a2607784d90176000c02f86990042005419486730c6604fc67f40ef81de08c602f8aa1000503be02f873b0176007c06bc4b70fdd02ee02f825d0006374c83a805f1c32250c0348e230bee16e42d392c680bf000c06b82cf00be)) (q (ReplayFast.packedGroup 6 0x115c93e85c51cde14fa22bd11324ee14fa1a7c2e306420b9c69b908723ae0c947258258869745d4228423184622d8454a430f8a2e2aea184c00b19490c0e02c80511ad50b5668281d986720dd419c81d92121040608087bf23f60b52180c04f01150ba6174835b06aa2eda174cb5906a62daa057c0af20f901fe899845680471cec1738023069601fa16bc0dd224509f68298cca8463300c624834f1751089e06480cb0c1905be12a85a682d725445b7835b16ba2eea079c0f30521030e51a82d68047008c173873b001608c2058cb9916da0d4c1aa8b5a809b327462c4023844601340118301044e18fc259404d8446013203fc00b15ad013601183010c7e17ec69340238046013403f80b1044609f2058c023009a030c18440238e22008c17380cd018607c41b786af11ba05bc04c8bbf13461fb43f188050fed008e1878513060618d46b185130606008c173836f02d6276c4d180b108623f8a0b5c2e9016205aa289c02305ce0dbc39d82230602089c32086350586002c30387d516e603b4218901a862b19e42b041fb8c0e04d60058b7301da3fa2011c30f004607ec1814023861e153409a8023099e144c68440238c82008a187c2e703ea0c3c0618d59019e013435788dd01a203340fa857d1eb63d8c18a88b1115a230a357c16f012e026470989a30fba1f8a187c3091a820c3c02582230f310c3e173800b03ea0c3c5df873b140d0c3e18780b125810c261118309060218fc28985c08cdf33d42ad8cde8c3703b480644d38aee134a2e5c249200d17262fe8e268aab03b481c44d389924012173c22305cd13266688cf915d2155467142e7a13a02dc44e82e68927472c334404d809a022c0258308880b3bac2e04347a2ae0d841a1c1d7063d0cbe24983428443088472440b7868e02dc111909d06120cbc42385130446359484e4021880a00821cbc7311a8a0312197c0b7065e0e5a202c2f309a50fe62a8845682ef3e6c0bb8f0a845f1014117435786ae17242e58ffa86af3e542e38fa086873fd47108e5e84433e541fc8f98841748e466f8cc909f231f205bc347044602dc1138df8816f0d1c111889d04420d5c1058abd213a18d431d8641068e0b3c05b427d8f320c2213ac4c91589082e1e48df8826f09f413a40b7861204dc84380b706860a4405680c9041516269a1839285a71a6c16944d389a6146427f89f089a728042838cd68927124c72e83f51cb5124e1fe8d9087e70f5424a422f845e3fb219ec11f0cdd0c3e180830300ae41b2183c0ed0299098e1318c6918c213dc639426384c63ddc27c8cd484c7370465f423195ae02dc652422f9cbe0fcc7fa42298f362af2113c6af0611076e2fd83d10b1106861b982891271049e912859a80d70224247841a8017002c5c3806b024e02dc54f406b801628dc03581ad024e06841eb8b8d22a2144430f8b7e80d7002c0938ba7034201ac3968b8d0a1a173c33687bb0eee2a7c1a586e7060d01ae0d0800b146e2e9c09385cf035a454c5c692e107aa04c45cb82110a0201ac8c5861b173d06860058b86826335143728d31026604e41b940b786960c1c39e82291bf60c0409b830e8017002c05b800b0c9a173c0d682d902624c5c8718211023e1b94509812d158904c60058abc816f04c4388864d0b9e19a43e286fb016e2a92098c00b155502de1a7837e8017193409385cf001606841a5822903b60c1c05b811f026204dc19e83b7079e089c33487bb0f8a1cd43bb86fb04c62fa45e885110991089e0ed85cf186a306c2888e730dcd0686005864d024e173c0d682d9078e068433490e30f721f1482386fb044e04b43588cca844f19342e786690f8a1bec0598a8c8343049c00581ad078e0b6432685cf14ae124c61a400b8c9a049c2e78c290cd21eec3e287350eee1bec0d0834b03b61cf4114826319122f7438782270f5e002c288813104e208c462b41a1834219342e786690f761c8c39c81ac8343134c3268c290b9e19a43dd8723035a430408f931704220b643dc872b0e6a15346ad8cff09ae0f6c53388ff045e32540d08bdc89a719342e786690f761c8c0d687390c9a30a42e786690f761c8c0d690c1023e4c5c10887c30dbe134c64d8c572062145c968473994ce243464443bf8dca0f5498f822b00050c1e1148307077e18fc8f646e7823e04dc09886e709910efe114873d060e0efc31f8f468e5b04ec38bc3d525d91c562828ab68e23088c843470f9ab21ebc08f8137026213241b9908e8e1b0f241ec80308dd72f242828be289a70f440a784d2878f351498f83c687af35141ea9295238a0f5a373c3b70679076e09d81da8d67450c018430f87920c3a2abc4ab248a2312093c1270aae269c284851d0a2a2e5c5bf8b8d0f2e2e1a2abc64d0b9e155c4e186690f8a1bec3dc904714121ac688086152459155e09385cf0a2a155c61a90dd06aa332a2abc6b1024e147432685cf0d6619a43e286fb0aae02cc63f45578c9a173c33487c50df61e5c2ab46b398361e5c61446b1824e142432685cf187619a43e286fb0166338231cc97109f625ca117c0c50c821acc138822f22220b8210ec2190b8105161e4870e827b0f546b841278b9e04f40938b770cda1f1437d8385153e0b1400b9125043e0a442cf86b10bf6096a093c127028a445c56c4145824e173c32686670f8a1bec3dc90470f76) (q (ReplayFast.packedGroup 6 0x161c6c48ea88717196c2f58598870316ec2de805b0581017602e837286fb0f241ec828886d7323c545407f80fe12521a1d1610cc20d0a1b3c2ef250d05960b2837c80bf15b4219805e8697181c2aa4303a42e0c0c03243378c7a19042634227844e1ea2196c55106960fe218dc66f1a010c3e176932e80db4c3c0364163896a058a042c491014e0b44042430589d600c20f4c1e91f5905761b5815d063e22bc0c8418982ba062204dc15d031a074c18f406b81360e9a032d0f300ca485a01fc023079a43cc90b8d6b00d600fa164ce6309ea3a8a13ac61104e90ab6247854f079a4d146bf871f0b460ab48d084528523153c48c4265942615f4562426186921a6c8288d7e84b70f541cb42378a92155a107c5b1041d007e256801e83631b441964009a352036c33d836f047e1d640d88008838f071c23442238a920e2c6ad42038a2215f20f7c2230a02146c4f7414f805e449455e41098dd613ec5e540f18c6213ac1b940c3992213ec64440558c961924491402f805e030c02a81090a25030e02a802f0186008c078814f1922141462b4055805e01541e885be80ab07bc02a85cf005e329c55e86650d3a19b43e286fb046e080c2a48d108407326c62b8533192907be01781ef029f0f440a78d7e83df329c01180c3005e03c402a85cf0cda1f1437d87b90efe1f043668ca1157a30a46488c5703de496c1f08bdd081e080c25583450a9a0f6c1e5854301e60cdc0d34243a236150211bcc2924b62f720f7cc57194232549248c9081e325041ee402f991207bc01784fb192100be0f7830f01862af4011802f191232842cb85cf0c9219a43dd87770e46008c0d683b7227e04b4533402f802e1b9c2e085bd005e090c07891b7146a0a5a0f7c0230b9e07ba106c9b712e907be64481ad0afa299a0f6c27d0a2225220c9d0b1067503c666e824f236d0156078810900aa15a40c980f10046173c32b85fb04c208dc51a885e832703c42fd80890bce2af2069c6011519015607881090cae03c413280c300aa0d9c1b08365069a008c2e7819303da0d24148829901364984069801b015a07bc2cd855311f210da0f6c023018603c402a836506ce096c0c9c69b03da122c10686870c5a1674182848d0132160460383b3032616f202ac0f10212015416782c8861f322428a89d88593008c06180f100aa0c3c12dc5cf0bf6050c17940558d363c9401180c3093e050c34d80f106f2173c2fd826100aa096c1c98619068216f42e1927d0826259c2e28e851db63b5477d8ebd1d9e3bbc07382c884cb195c132430f8d3607b41ca86870c5a1584209857b13390bce4b38ee684cb1a6c0618abd069219141488299146a1574344861304ca17042d69260846f17ec2b1420d83da21f2078c65701e107961ed83cb034104462f68d5b1ae20eac21c40f18222030c11b811101e2030c01181e5041a0bcc254866107321a0c34382650736427c27880f706360962106c02301e2079408880c307ba12ca0f2c11101e2030c0f2830e822304441a4829101e2030c011866507022eb434d820d1a05191634d83490d610e061a48299146a122c155864502c21012088c38101e1040e088810281e3195c078434385d60d041b087e90c320d0a2b1c14312ce3bfa2b0c5c10b8609348f44543a3aa3ed429f40f1818603c42f792ee841f0bb4107423786920a6451a8291046e082412c423786920a641b08265046e1a2c99592aa83cb07942a6848b03da255c2a18941068211cc2b185611f6a35c22b1c9570a8617b48fc4399895234ec29a8563027d08361b28361041903c6357837901862af41a48291053228d424a82590c0e08241b09157046e1a2c07881cf03e605c42d389491fba406c7418f8905420e62370c36124c11abe35780c30b8218fc31885ad0dc22af41a482910e1f082493083208dcf058477546e18d360d04358c36107251abe34d8613157919165d682ab048646da274c66109d235320c9c1ed0325184e1a482990d160e6a106c20d04f617ec01791c48b5f0b3c8bd4533890614ca2bec12d0e6e2e743334193882a064c2bdc61314e10c6609683191219158634d859d046e07842c040c380162af48058d6d224a0b3c061451398ae145c64d4503a1c22432187c30f155d13d68ee87a289833de47cd8fff0762397a259c715155d11667bc8ea101423f3222bc1ff014110de504851519950e06557851119110c5634d83148517140c8ca405380a60a2a1a7c4951ffd0c1606985a285cf15349384275a27632fa111ccd50a1227fa0a0c48f086d008e39d8022819f0b9483d402380461eb40678ad682130f446de40cf819e1eb401140cf9e72088c33282e700463e8c1718d37210e1a1c55e86e10af6033c2e0928d0c7a18c42d583810b5e0d3c219823d08ae0c8c2e2810d06e60c1402884b308b249cc83e8d4a819f088c55e857b0dc2008c8438d3700b20f240a0827502c24874084823b019d09d61db811f0b221954332820b04e9050611180231a6e2af42bd805902820434370908705ce13042d9927d0ec61efc8bf44c18cca088c0118d37157a15ec02c82e30282044c1db86e1023e3e8c34085910c864964322843104eb199c3dd877704e90e06893805122ea02ac22880cb21fd033e33082e709824a440b080cf24ee0e0427a434386860cea1a7c2e3064a44c41a744b38c7a) (ReplayFast.packedGroup 6 0x87c2e08017076e17e41978c6918fa035463040558d12113c14c40338012087c2e087c7059600cc02a80d101b6033408c813504ae34c42fc86cb00460304343801708aa0aac98882351d42397c0b884f48183002410f85c10f8e0b2c019805501a2036c0668119026a0f246988f470d961a2422480c0819f0a2419340c181a2093410f8257059e17e4892847d018210740c840cd8012033c146904e80ab046409a82d1049a087c12b82cb059e0b142fc85e1224a033423d821b012e14dc4ae80970016015418f866912ca1f140b886fb054a0e1446a40cda24a1b2c10f85c10792046409a82d1049a095c1678d311e8e17e4004815d093a030400b8689089e06440668164832309340058cfb04ee0a940b88bac82bb0464019824d043e095c1678d310bf21b2c89280230012153c8278017051a11540ae83e303be0c7c0c8800b07b90576004904f002e153c08c8135043e34c42fc86cb004626942188234823304d4168824d043e34c42fc86cb023205740ee81d303c207a424e925d000d057608c821f08f6025c1348280823304d4019824d059e087c2e083c91e8e002406d82f102320574192866123ae0d14688904f0a96112492f415d859e0b5a08cc24d059e0b5c7a3821f0b820f2416782f101b6002418e8119210649ec1388d1a826b449430340c185560cbc2604033849a095c2fc9125006611e482d40338012087c2e084450d1209fc00b86cb224a111c220809d05960b3c1e48d311e8e00cc31a91b90062198c0608159063e057413440c18862001a019c009043e1704222868904fe344416791250b82111c04e83c91e8e00cc134836f03ba109a019c5c1088e02747a3803306fa04d2019c017013a170432191b906420a0c29d800b03d603b45b98a8b1de23d240d98eaa801318dc33c8681224a087c75386070b820024019843d0532095c06040098c7618bc33d85af23520dbc00491b485e7087c14b42a5854a399427a8ea4854b4ac427a8e9f0b9a3a5a13bc24d000d097e2ac819d13c5091e28390d8848b156c2618468847f156c70689c8847b008c0d6423b8a7242ea11ac14324aa0ddc77242298ab221d210ac5cf06e1081e98f8491252907a62a7859c83b71a642fc86768337236c99840c58cd246b43248c7a810f0a7c24b405d8ab613dc6c589c8809b1c3402e40158db644b4271846b144a1f7a001c003068e0cdc00a804d03b6021c0cd83b2805f121c01740878d960852026c04d21aa17ec34a8591054a0e6c183404d8bf60fb41a3830b097a0f444688597018a01342c881e91f3e3fbc7dc82390e121aa41038251010e12bc26742079cc600ec1e040c5840e09da00ac003068e435400a8591018a1a6c1cb82290862050c25a897906ee42f41a68d0312cd08a606280150b22000c19b8397045208d411d931b1ec908ee00180150b220cdc0628397045208d412f854d071e3d92114c54d09d200bc11480fb07aa376c83542358b7235fa114c259005e34c41c391e8818b435400180150b220314114821f093108a61a3819b8b22050c4b384b4818b008480385ef072a00bc10f8398802b005486a83a3010710c40a1899f1dc9005686a802121aa0e5c1834003847608fc00a824b049e091c0cd8083010e121c0178003018a08541d940c5847e08a2001c487005e43540ed83d1018a12bc00183c5095a043c965419b849e091c11f90d51bb63a4c1a1819b0862401c2c88a9b15962a9c4c58545158d066e74990d503d22b5a00ac19b002a050c2fd85e707da08fc25e83d1009a16440f48e631fde091401d8fcf01d201e435c86a90781013686a8ad6802b066c0a190d5047e01342c882f30a9a10dc1f28605033608f41a781e9048a116c00a41e9805e05261ea85c2802b398c0308fb906f207a47e7801502920a7478c8f3f038608d48d08f64869f08fc1248395005d0bce0108395098d01361d190d500420e54026834e833708fc24085fb0bce066c264859105e513261d98229a1aa0a94183419b890217ec2f3823f04760f440cd84e9044a000c34186870451066e1e881db033608fc86a84ac8903435424084311dca08fc20f814c890308fc11d84c90a9a134c2748225090113a6372802e89a713241d1c54d086e0e8a264c23f21aa00841ca8d5b09a61644263c5cb005d12d677286a70a5243ec29544b3a3120bfa11acfcf0ece08d475144afa13e12ba19bc633066d12be3418dd6895b181c2bb84c90c3511b67ca846b1f39116e22d860d1ff211b4807449f8b220dc220fc3770c0225e21e5c5f910a108ae2bb822a843b08742488d7e841f09c4107405d80ba17021a5c4cf0796107a166c3730b6a14f2160c3c907b216cc1448031058247d40b1422b89920d2a00dc01b045602a4166421d8b5a0872248c63d1e860312234d1990a021752229c6790a96360a21cc48318f90d9e330836685a7193c2e942158d360d241678d6d1a060b4c10a86e0886f087c6b6849923c62462219cd6d144e09ea211c54d0a1e03141e584ce883b0a24274416385de058a207c0810062108c1e482550b810fe63c08ea887bb267c2188143074d0ece2fd85c907662afa1cdc5fb07350ece24783cf083a41aa1d3c0ed0c0e3c021d1c69b1b322b5a1cdc65f074608fc2d485d70bb6131a1ccc39515790e5e11f85a90bde429a1cac01f1ede12bc94a43938ab6))))) (q (q (q (ReplayFast.packedGroup 6 0xcc01480491bb628d436580aa805701443d280b7213500a60138f5301c23b448d08051265639240148171006600ac0e887a520de09840f94029804e3d4c0198da3006a05c499591a1089e24740e88176804f009c014802b82ee3922014cf53005207547ce81cf1e62036c0138f0b01063e4c0b88033009e022c7cd802307da05d426e8f951da2050c1e688c51b9e10ec7cb4029804e3c2c02d80831f263a5c7a98171006600ac7cd817702ea39247688df7211a3e7c1f680291f220ad41c4837480533e5426f80290192018c073808f039203047ce83511f420d5c810916705ed03067ca80e70b0a032c07c905d1f2d00ae0b880331ea61f2418f4027805605c47a981d102d2009c6d1816d0066008c00181f0806b00d4768402b9d2e3d4c0e8817101a2016c0b380270192039c7ca80671ea607440b8874f1da200f49298f310366059c082802d003200ac01980d51f2207143ae8f8b01820f9c0f840d583a2059c013838905ae03f2068c05b01a20352070c0351c9103567688f5303a205c40198da31a6607c4748882321ae267c2c88f9f04a6251c0a740d186ce3d4c0e8805b01063e4c0b8803300b207c409f838905c61cba035c0591b460eb41d792592135016e7c680831f2605c4019805b1bee01aa02dc0831f26008c7a98e4904b2016c7cd817702f2426c76840cd87de3e52041ce9701063e6a065c6171f41032623184611f420d447ce40c78046050a060c08f057a3e8405182af22e100ce0198f52806b05e47cd4033818e032406580ef1d2e03dc72480350066038470a8880817706ac2928539085e3e5a04dc6231f190216011814681071dbc7ca406b8c463e7a019c0331f323e6c02fc3f51f2901567cd83fd1f2901362428f30806703fc7a940218bd60082018c21f029d008632d86790d8616a41ec837d0c860a3c10282b0800f02ec4e38a5d024a2c52002c005000e3a9c3188671002e087c0a486cb224a082c80385cf19f6179463e40078012087c00285c3000e0f64753863f02924604365912500461a2482786a50892113c14b80210286022c0188d9923924122018c02318ce00c40a181f512f23afc7648ec11c623b3420683b08063050c0fa91c91d9a3afc7648ec11c6217941d84021843e00142e180090d12113c02a854b0502413c00383d91d4e18c40188671004100c60b885cf001603c412582c88043087c0a4912504ba3a9c365806a800f0d241678054800b1b2c10f9125004600242fc8005000e00841a48e930d12413c3cd82810152152c1b9804d02b600c2010c033043e001c2fc912519f600142d986310c7e16942f086cb001203b430380210a961a2400b8c7d1a02336c02f86910fa61c2c2e883e119bd017e1a68b7306420c2c104805e804317e489280050c0e001c076821f19f616cc2d586cb00421a1c00b9127051a0a1c63e8cdf07c2407c7c082a306f63efa010c033043e00840988007000a16b42fc86cb224a00248278281059a01ae0ad804d855608aa019cd110a9600241a2904f043e008409891250bf2001c00285b30c7e1b2c18382ab080a05840af90aa804317e400386cb043e0024010904f1ede005c01180828043008c2fc8007000a16cc31e86cb03ea00cc34380170042133c0a1899f1d9500ce00385f90d96449401180090f3600c60a1899f175a0e9a003c0050b5a087c01980170502001c16680310bb2002a018c5ad1ada49846814007843e00cc00b8281000a16b4318863f0c7a1b2c89280311d260b3c6b680a904de0dcc00384330b1100c60048033002e087c140879b000a16ac2d6863f001600c414c80a90bb20dca018c21f002e0a040118257049a0d9c8758031028602a40264033843e3dbc019405f9fe23eec7bd8ffb0402011c1cf82130dfe1c1489a86bf04720ef47d0824f11c100ce89286cb0bf200cc303820b201100ce89286cb000a16cc4a4803304ae08ba019c0050b5a18c431f821f00660a4c14c8e93068a1c3c0054033843e01ac89280050d9625242d986310c7e18f40548373045e001e6ed824f09d6002c1a48d031b0e122c6b68bf5211a41c408e40058d96087c89280091a6217040198055002e0d241a280050896017c3038085129207b4003824f065d02162f086070caa19a43dc904720121a3460990250211017e10f85c1001200cc02a8d310d9644941db85f900be005c105405f951633ec1a28017004631f49518cb117e24b6c59d4005a24a087c0198293000a00242e080550b3e0d141a485f90016181c1b78b7301da3df47ea8eab08ae3e92002c005043e00cc149805f0012170402a83450692005c343806b079234c47a385f90d96008c0608431010a026c538810d0056033412c82b903cd03361278187063e167415d9276813701ac066824f0136062c06b831f04da1332066c25903121db2060c21f052611647bc81ff04123e6a002c05f043e170436580090066015400b8d310bf20aac22c8ea11ef23f3400281ff0e3603947cd86c7049e464c72f8079065e41f47b0405f8012087c2e0803300aa0d1400b868700d634c42fc86cb01ba0304149827b03fa017c155845880bf036c06e82e500be10b2060c21f0b82112c004803300aa0a1c69886cb01b6032c06e9125068a0d2403583c91e8e17e40608df7049e03341b681fa819b036c06e828924f6103c0ac92348183) (ReplayFast.packedGroup 6 0x3d4a020c00100823e4c02c8f5320de3c2c7cc8f9b00f63e740208f9300560fb40038f9509be020c20a8e4900de1ab4292908902a23cc429c80d91f2d020e0158f5300f63e740ea80330842061c0f9407b9f3211847cd85850aa601047c98059005600040038f5320de3c2c26e808300f639240c384f313d901ee1f6800700f5020e26e81cb000e1b6c3c981bf0ace3cc403fc525035501ee07586b7242101060208f5280d71c7420140419f3201047ce84611f361614003803300d63c2c26e807b03963cc40d581cf0a4a07cc2b381870f2a39248c9840280f701047ce8f9b1f3201ac78584dd000e00d47ca406b8066060404140419ea607540208187260d0106019800100560edc7a9806b1e1607547cc80071c92100c0f986b70db61bf405d8f3102a21364020406b9c96106a025ce49000e1d0a01ac123129500ae015803501923e4c7cd8e49080e00ec003807b0d721aa41e08eb918e500d67cd802b1f2600040198035048227848338f99080231a402080611f2901062bb8525000e392420186b70dfa10bc7cb8477247e47842bf40358cca00cc7ce80350cfe196434186850d320104724804b0116060c27940419f3a3e6c01580331b463d4c02085851f3201fc0d787568083001c7cd84d900563e4c2038f531396148c0c087831e16065c36d806a806b3e6c0158f931ea6423421f8e491e16101c26e8c68805700ac02c8001010900ae7ca8001000e043408790a31e163cc401584d902a242247cd80cb0d7a001c1fe86ad11663e642258e96805700040868f0b1f2a3e6c15584df18d20fec2fc8f9e800300047ca402784a2026a000cf9b004e3e640198001008216147a98f9d03aa06040f94001800200d426c80271f3200ac785806f01973924064d08d1ea501be00386ad21123d4c035c15103563cc2000c03509b23e6c0138f9907ea117c015800700660a540358f0b09e615d42b980d705363d4c8468e4901d6000471f81c91e623e4471b83631ac101ae6b88059052a00d47cd80271f3200cc02085851ea63e740ea8181073a15cc0fc806b01ae0d940674041806a13647cd80271f320fd401584bd000e272c28f81830d561ab472440359f36009c7cc83f500560304634402b9f36009c02080351f2a106c015806189be01840c18f0a80573e5401a8f9307da3e6c0138f99097a001c4a5841b0ebe1aac28f85851ea63e740c3802a806b010403783ed1f36009c7cc84bd00660f341e184151c923e5401a92a11d2d00d601a80c189be3c2c036c43f1ea500d600388b30d7a1aac35b86db00b6147c7cb85851ea63e7421f823b006a3c2a020c02700de3e543cb84d907da3e6c7cc84bd000e00cc9508e9700823e4c1e184151c921ab402d90890d563e5c28f85851ea63e740ea823b03e63cc40c081511e1501064a5804100d901be7cf80270c3a3e62030c4db09be3e742ef8f0a805707549834027805612540308f9300de3e5c1d0802b097a001c01983ed1f36009c09d92a11d2e01041dd87510d7e44b436088b31c9224fc7ca812b1e15009e030806f1f2e03046b8802681830fb47c983a1097a13643d8844d1d2e01041dd8751225a246c7ca406f805600cc0374027800e15dc0134061805600cc030806f88e2126a030c0610826392401580331f2a3e6c7cb806f1f3a11cc24d406f800e136c02d8f5326563a5a032d3150a41018624a802b9f2a00ac7a9405b87fa016a01ac1511e6100ae7cd80070056112c1e684cb08823a5c7cb8035211a06047248f0b07fa137c02dc07d116500d67cd8007006601bc72483fd03e6073c0ea81d113a223147ce84ed240100ae7cd80071f261cc46b884a9062206ac21f8f9d1e623c2c26e81230f39009e5018f9c800f00cc0b88f53004e3e640038e491f3605dc0bc81d11da210fc1ce8661005600d40fc90d5175a12a4142907c806b3d4c0038e4902ee3e6c0bc8ed1087e00ac019817103a204340f880b7057d00ae7a980071c9205dc7cd81791da20e7408681d1004e3e640198035091a016c015809906d206a2015c0651f1a3d4c0038e4902ee07440138f99006a1234019805b03163e2c14e85931f3a160c7cd81791da210fc26c839d00563a5c071806102e2368c7989273038e3e5c35d814080b7009c7cc8f5300b600d2041c1d103e501967a980071c9205dc0e88171006600d43e480271f323d4c02dc593000e39240bb8f9b02f23b4421f8907073900d67a980071c9205dc0e88171006607ca001c023000605b2003c0271f3205c40378f53006a165400384d70096008c0314007804e3e647a980350b263e747cd817100de3e4c00383ed1f2a0e7c3ce875b0d52008c0b88143008a3b42003c0351f36009c7cc8f5302e200cc07d808b1da200640118175000e3c2c28e81d102d23a444cf4035804e3e640b8806f1ea600d476880fb0096008c02d8063828604fc08984ce80b7008c341868703ea39dc0a180650add00d67cd8f5302ea41c4785402b804e3e647a98171006600d4724805b03e63e6c0bb81791da24cac247802a80b700d47248061004e3e6407a8f931ea605c46d181c1039e07540e981d11e623e747c88f0b012205cc768838d26563e3422180e905423e5c1d0846708de36ba01ac0271f323d4c0b88ddb009228d4011848f1f3601940a190711da205d47854029923a45b2013c02702e2)) (q (ReplayFast.packedGroup 6 0x3e547cd84db1f3a13647a9800d03a2000c7cb84651b46160c2c98f9907ea009c724818502da005619b8014804f00047688007006e03ac0204015800233fc7cd8f5303a2000c7688007006607c40b681d722ae435486b8f3123aa267c31c84fd033a1a9a006cf951e160e447ca80031f2e0e94232800d22ca1b72006c0031f2e3e547858015074a11941f5800d00023b440838067012a001c01981530fbe0544923830b1f3a3cc47c8809901be0d5c7cf82551ee6010c2158769002608045fa8f8a802b000c7cb83a508ca45943ad400d9e163e540018f9700023b440038e49006e0054013800d1235009e02a8e48802b3c2c1c88f94801b1d7c8f590890d8202d49314003801a3a5c00a804900063e747cd80011da200cc7ca84db015a110c2238f991f26252c98788f4802b000c7ce800d1d2e3e6c2128e49004e00540748f991f1a110c0298f9507fa007626d80011da2001c07a814f1f2612fc032879c80070004768800d1d2e3e6c003801d0886111c7cc8f930006392420186b90d5223d47ca4003803a003474b84471f26110c7cc8f9b013a00047688da31f2a23d43a8912d12a6252c78584d91ea6077c0c2800320fd0076015801d23ed00ae0068e97006602b200ace4901d6009a006cf531f36001c0068e491f2a0ff44598015006a3cc200ac00d1c92001c7cd8f9507fa22cc35c86a9084a012c7ce80011da214e400a822d1f260e7c0224015884a00340258f9d0a7239247cd8f9507fa11dc0718f99120a42140168f0a801b3e6c0008f95002a3e4c0158f9907ea003200acf951f3600f400c8f0b00023b441f88015001a183c7ce40199f3600047688007006607440c2808b0032013c0b48f931a9230f201ecf951f360004768800707da003401584171f263e7c25f803d1e1606140268f9d09b61e743ad875f0dae1aac38085211e621644929404d8b2641c201ecf95073e0004768800709be00f46f180bd24c61b743548044807b12fc01e8e1d0eb50056433908b0f3900367ca8f9b00023b440038f99001a039c0d98f31009a3c2c01680591f3a161400a40598a7211dc842402d800e160c00a8f9d0a7212140169080802b117c00a9220809b073c482907f20e2045497d8d3e8097392407180279f363e5c0008ed11c9200dc00380271f32102c2c2846100831dec03b40279f3639240198471004e126c003844308823a5c7c984071bbd009e7cd80011da2392401b800700ea1adc89686db0f26219c78580271f261e747ca40278b063e6c724822d0a4a154c04e80011da200dc003803308223e7c7ca846d09b60ffc2b38fa1039a0ea47c8400f80fa01da006c041001a3e6412a8026801b3dcc0008ed1001e00347cc80e7007a1dca020ce49000e1ca2007cf9900023b4401e80071f36017c00787191c91009e0138f9e801f3e647ca845f001e3e6c025805f01ce0004768803d000e00cc05186c70d92459c36c86c5025e122425e858509ee3d4c7ce83e90706010420a8f9f0c460d5c15b8f8c80830104634404b9f363e6407380011da200f400380a30d8e1b64097805f00023b4401e8f991f363e5c07380a30d921b1422e848909ee2e447ca400f9f323e4c0668f991f26001c0008ed11f3609e436386d901ce12fc3b0800f25a901066b48e9701ce0eac7ca845f0066013c0458041030a3d4a020c4d90002001c0198f0b09e606341c1829b1c7e197479840358d7245f40008ed103661b4a015c3ab009e104c6db40019f2a01047c98f9b0002160c00383f1005612f42a684cf022600d478584df25ce1e0c89686db002a246c0a88f9d009a3e5a01ac001005601042db806c805700ac74b803501063c2a01ac04b0002153c7cd80411f260fc400384df00b231a42478f9908a2106c01a80c71e62061c08784850b3501667cd84df029600cc0158e97220601047c98001000e368c279856b0ae2005c4d4858f1e6200d47cc402b80963e6c0208f9307e200040158f99091e016478584df18d20184279404b80664a8474b802b1f32000402c8f0b00960184236405980563e647cd80411f260fc400080071c96392445986b7225a1e74035404b9f3601047c983f10002160c00384df0f1e1d7c84486ab02a2148c798814f021e01ea015cf9b00823e4c1f880010b06117c073802b091239243b88e4b22ce254c78540419f3600040038f9500823e6407a8e9700963e5c02c8e4900b6136c035cf9d00c3164c7a9405980823e6420980c8809701048d78f9880833e547cd800700660fd402080610ee2464c0258f9700d63a5c45980591c9101ae22392a080c33e547cd83f508be00042c1806b00c23922035c04100b30164063406181d61222025cf9b07ea459c48d84d9018101067ca8f9b07ea012c0308e4901d601040758f9b07ea117c6a3800080c33e547cd83f500c20f44634404b899612f47ca8f9b07ea117c23f80010b06001c26c851f0f061c0c896877112363e5c3b5856b08ee375474b80e7091101060258770805700042c1800700d5000603780410066000422192a0800300ac000807f1c920224063407f9d2e01fc015407b8046393a037c06f00f63a5a041c10d004646ea037c00100de392c0158e4900ff0fb40038dde80f70144000806f021a0212037cf9700560fb40038f0b1f363e5426f891b0ebe42240a880d91e6201fc7a94059830e) (ReplayFast.packedGroup 6 0x17e02888d6804323f402888d712b6152c01283451b5a00842588945124a156c32880608043008402f855312b6152c01283451b5a018202fc95b0a9600941a28dad00be0084030c821128a334c37a86e30d9e411c3d3874b0d1e3b1c2c540218c9e194c4a7895b011a0084448405f8a96256c01283451b5a25142ad905f1249017604880950126234c4978bff197e42d4199405183b6256a012d1f50049012e00b92e1061100ae1e88596802f002402580170952087c02e83db0ea6017c34484d500a200aa02fc04b0d0615440228ca480bb005c10f828100ba002449c85ab0bb20682025c941009634ec25485350046176409f405d8c7e3cb4177805d012e18ec0f2405d85da0bac00b82f280b72b1484989888093168429a911f09a1010e28c911c807f13e486d4037809200fc01b83d7192100de2828043009200fc01b8c57078e2aca01bc03711fe00ec55e4037879a00da024d239008600fc30f80c2808709d401185cf0086047c121805b0092084402a405b807e04cc49383308093192c25981ac808701240218c9a8093145c2808c69242e3242021d217048500fe0f78cab05fa00fc02185090ffa00ec4c44043924e00ec564403f939a142463440378e3e00fc01b40338066010c02485f71af618c433a40498066010c864824519f6180402e86072192091467d86010ab613642c180490aee4032024c13d1991010e019805b06a60d6c122855b0086120c02484ff047e161c3cf87230f163ccc02f80b700c206b494f86a12362047c1088717259e3312030c723035a4a7c3508ad71992047c01a405f989e23646258c4100422dda021c03300b60d4c1ad82450656156c328858300be1f448ff868f0bfe01840219055183101865bf8c7d195a252202fc03300b60d4c12287230f163ccc02f929f0d4246c408f82110dca0184608405f8066016c1a9805e80b7156c328805b2431017e02f80231605017e05b81ac80b746cc3eb86df05161f6437d87d104be1c8c12284f709fe273492d805b016e017c030cc5d18c6114c558405f82620f541088d7123622c5a02dcc15027a3042019c19b00c2016c02f8063181e120c27f8033047d018e2f9805e80b7018402d81b100c6321c5508d8d184d018e0308063036201948d987d90df62a8492d8c2080cb06c41ad83531702172461040638ab6194427b80630f3e1f4489440638eee48a48524061848a329202dc60123fe1f443e9878b0f7a3ccc02d805d00c2325c9548c8a80c318048ff87d70dbe01743ec86fb0ab62a840d88c2106a62f3202fc55b0ca2017c62a860121ee48ac62c81db181d017e0248ca080b7194428084c30ccd012627f804880b3164433440578b9e19a202acf6f029d014e1ad91e4809f129c2af83f9048d012e341867e8093120c1c9402d8d2e00b201dc3d1043900be18b802e806b351401a40399a8a0e52008c125037100065bf83cb000231f40088ab3224a0f541db8591018a1eec3bb872318c2450453040119566087c0a78c7c80032dfc02785a90796012c4a4860700a6170c02a8001049e39947f88f7b01d2011c03c86b90d520ef41cf8ffa8003004401c80011ef6021c61c8ea5012e376c02480f08073391c7388e4d010e011c38486a9077a0e7c73c401181d200447d38f75008e01e435c86a9077a0e7c7d44011853e00e47bf803b00221cfa01cc03902aa021a02ac5a90bc218c47e8824d23d239841a68055018a08543e29043183d01566408c1d003a33ea029c5a90796087c2da86071292403c2c88ab4809f17042dd85ef04a6092412a89490c0e00047328fd11fe200ec39f829f00231adc35c91350d5208cc00883bc80970f2c025404d8422047c026404b98fa012c530404d862e13a2025cbd118fe173c91e90fb0422047c096831709d23182022c21f000a053a021cc7519022f4c0cd8c1c808316448d6403d859e35b410f8ef2806f0f343cb848f1afe0ab499284ab2206468409340358aa20efa019c5ff20a900b634c82308057402c34e402987a215344aa805700c5009e38985bc803f0f847fd401d8c9e381200cc5ab0b8100562098608801f1c5c1ea85510272007c1e39127015644bc196400d80a2447a003c4bb06b1000e0cc8f70800300ac0068f951ea6000c7cb80011da2001c00a8f99003241c47248221006e03ac0074019802a3e640158f53001a07447ca80031f2e00cc6d18583003a06140138e9701ce4c341f68018804f28d4014844f0619007600a8f9900063e5c7ca84651c9208840134015805600347ca8f5300063e5c0008ed1000e00b42c185930b2a3e6c7ce8015003a0614724805b07fa3a5c48d80f50ebe3e4c3558da8803b3d4c0e880031f2e00047688007006607c40b6816724a634ec45581171e6234d4293820c802b00b40068da3003a00547a9802d0b2600cc00681d1003a07c400090d72466165476890df1a76241c3308377133e0d3424f904d083d00767a9802d0b263e747cd802b001a3e540018f97000e00cc0c281611c92016c1fe8e9718d2123c8a7801c805b00ac7a9800d00063e5c7ca83a500023b4400390711c9200dc7cd805b07fa3a5c05c80f50d5223d47c9402b9ea600340e88f9509b23e6c26d8f9d005600b49338f98805b3e547cd800d1ea600ac8388e4907fa000c7cb800700023b4401b80eb00ee1adc37e92d88057))) (q (q (ReplayFast.packedGroup 6 0x8f4031806d000e01040098cf10002424c8c18b8b079e01646b587bb013e44aa020c0130002001c0208cef00ca010c2fb84191551010e021801300ca33bc00080070bee38f432d8a9c808701a40098001000e33bc8788cf10046460c1aa804280d32844032c0130002001c67786970bee087c6b340578d960002009c0510026015c10f8ad080af014400980571ede325a009ca7d00d20494676851d00da17745c191070cd617d494c929705421eec3dc87c305ba0b7c37b877f0dd205f40bf817b014201c403981c9036a068c37786f30de24534009826b00ca055c1ef835f0aca1392036c041188101a601180511686015c034811f00462a5c01a803080d3008c53e8041161201445a18ced0a3a19ac3e286fb0f761bdc0dc806924b633c2034c19500462bdc678804100462c24676866b0f8a1bec1bf834d222e2b946f58a9680af29f4028802302e201044db805716122d0c5968ced0a3a37443358cf10f761f0c5de91170dee1ba40dc817b0386042c93f81a280af0144677851d14fa173c2be8cb880a317e484b8006808702fc59f40078082310467880070046010c57b8353017e2cfc8928a96800f010c673800714f90136020800a800f33c4028804d17f62a8c0039153048a2d7c5f2801717dd01361a9889700ae0d64568804d192d015e2e78cee80a32fe416d83530106225c03482f9025a084496789f7196e04c46494043804606b4678804300a2010462082d906aa02cc17c87450422411c96781e32201010e0218b9e80a30104021800b19dd001e1aa8006808701046208ce7008633c40288057069a33bc1758de72162196c1914057867e0bac33d837f017e1d148238cef19d646cc03685eb0b520e04667405195a201441a680bf07162b32028c65b05d6366434281930645010e6738023159e06b46788245199e005c02b4041959e010402880430d360d8468140518086008c0048b2103b633bc0218009029e0844678864700a1010e0218ce680f31a6c68140438082010c175836122ae42c46a681db19de33c41228cce8087076c677823d008216446788043247a08440a790fb023e160c37280788087010c0ed8cef19e209145f74043847a160c0ed8cef19e2191c03d80012152154c02b804103b633bc02c87c30dbe005c97c8043130d01ee0208079002e488a03cc1db00ae33ba031c125025229b202fc64f0e6e33ec28590c90001013608f812d006a32ea020c1db19de008c0d6804100620134020800900ad013602085cf2696053c108802316424c5c5c24041804601340208a97153a284456182d92126017c4c38ab90bd218840004041808200042f4807900d62a745088503158501062e7804100f1013601185cf153a013454b40618bc61b52000c00100f601840118063163501ee030838b00f5018603d80610be6306c63f8b7f00c201ec04292cf0422021c0118a90810f431430a8764810b4494030c00118f100f62a6806080032acc000803d00f5000611e800115660214391807b18ae2dfc5309061121a0f5463040858fa2000463f8b7f058e306a000c30b000208f2041c8db247501ee63e807b156608f462b800900c6002a026d317009a1fe203dcab318fa008c4768c7318ae298403d820718c101fe138821901e501f64258807008501ee8a981ac80d71444035407980462a5a03bcbaf19be0dac7aa407595a61434562406f80b2124a036c219041d00262a78009123101662c88059006e19b202cc05925c2016400b8591235a2b02035c517197d016603580590c92164433691ad00da331c288802f18f501b6892806b8b2246b456c400d9b9200343514067801a1a7a032c00d033d004e006801280c70c2c000406189220d2c2684003800606da02fc12d054d015e6738a7d22a632e2028c5cf0cd21eec39191b117f1010654e8a11262e1fe40968211023e2b0c90b814e805f087c0174025825a0bfc676918880433f2c0a7400d801a00941bc800b12be008402040258042003402b800d0c8e017c00686470c9a226c012800d0c92253c46b84e7116900960488093066a08440068649062e253a010c845047a1eec37b8091011e208468581bd023e244401a88fc801b0144006802110690036010800d004620b2006c0250042014417a806100c61f9c0fa81250122023c7478f2b001a3b0a031c0250042334c367874b00c620bc059884c80c7256c010802500c2210466986f50e6639fc41986cf0e961b8c3d38e1b05d60dfc41b834d090634b42c684ff107d01864ad805d8bf2425a012c8030043256c0308025129a1a5c4148021127a024404a808f0cfe24b425381ba804b0184010895b00a2024404a8821004a234c497805d197e018c37c86f50e0e42cc298852d0a5e39ac48f85530c4a18ac32c801709de22340a58d3c80c7018401288210122023c01081bd023e017465f803511f5017649780510122025404784bd17ee01743c886e31a1606f419e81ac804b256c34b8021004a024404a893317ee14c42968911124a154c00b84a2804b1e44376895b0d2e009402880910126235c19988b5068a413c47e4061904200844ad8091012a023c030893d19a61bd40dd90b3094a129c2968917125a154c8c740618042024404a8cd30dea42cc6918932804300844af405f804621ca010c02110420244049805f19a61bd439983331169) (ReplayFast.packedGroup 6 0x1400380198bfa42fa003c0051ffe3fcc00385f92001005e8cb80048027076c00240118bf20012005c00b0b7200da007d23105ae1272006c3d107e500061fb800080130fd4000400787f60002002c029001a0024002804b00350016004803500221944003800500320d4c46d8692800b00340028549095600a4004802b1a221a740118013004a003c94a8049046d004e1a28012800f136400680050a9212ac014802b0aa6014c0038345001e004e1eb803d0a6a01fa007c00d000a008c1114007801a00142a988c5032a08f40088009006a00641a98005005200346978013022100160088005001a002401480170096006c015803b0002007402a804f000e003c010401da24a00a200bc029001a002401a8011005e01042148031002e006c0cd80190cf60d1434e879b00410036014803f000a002401a8011003a008434e854b001a34441a98018803b008401f80050a8e010c015805900320bac006834d1bd60b840d2826f05ca05140d383d909c1003601c8043061600cc00480350022007c02b90ad0ef21c2c01181ad009a048489f82fb05fe4c041db86290c4e084402385c30586178402a804505a6174400e829f073e003202cc23d0022002401a804d112d010e0218032807f00a4019803f008700c4004803500220d5402b8039215a243411e403f808600640198021047a002401a8011002600fc02b90ad0ef20bfc89f8211076e0b0c05f805480af00443e98dbf224a015201fc013068a0bac292834d06760654858803f1a9a006a01fc0110abe1c946d8878d008a1de4864803e808700e40198011001200d41a9819d008608f2003c007140d01560038cfa80a7001c18d404d800e0daa022c00701d9010600390328073001c5454035800e313a019c007199100c60038bae805f001c67a402b800e257200fc00712b1006e0038cde8033001c6044011800e3402004c00700220014545800900323024014802b19920acc11e4009800e00a400d8cf50012008200dc0071516006460480111a02160c019801f19bd00660038011000a006466484a50062340433d802900420a448198cf5004606b4545802f06160d244ae90c1063201dc39083b72166006c1e986410c6a18fc21283b51e8e0c4a00cc0070cf600a4010829119ea2a2c017830b00460f1c00c4031800e329401181ad002600a2017c007004606b40088005005234045d7915706c206540178a07151600c403c8cf480630494114402f800e0d84008802906924cec0c784e70959006e8599047233a432a009c007023e00d41b54011800e00a41a4831519ea00444ae8ca50a961b2c749821f1ada449421c80a70152004c13880ed0c0e400c83386b28033001c5d781ad140e01f402b4011800e00a41a48d0112ba30240178cc91516008c0d6836b194a0c5421a854b0036006467a84b1253e017c393804d0d9e0d340208289065234b41b98a070286058c0ca8010805f001c0148c091a022a2c0178cf50066337c00b802b175e000405b81ad00fa281c1eb8ca4805f00a42a48679123100a60038ad68043001c652401f800e33d40028001090634041958a8b033a12dc5d78023035a0acc4218cc9140e4be405290591e7500660038d0119ea00cc66f401387920062003c007003e004c00380390042007c000814f092a00a42dc816e805300a400f8021092a00042f885912001008602c87bb0e4600a400380230042053c41c8a930422085c11282ff084628344c140298062008601c8006803f001c01c802f1579001e00f80232392014c003912504fa181c017800100421474011801f02863c02003c053005e0004010851d043e001c3dd87770e46173c11e8129040600a417d93010c560b7c26280470772084c37f881f00cd008600f89e500a600bc2e78001003e08f4101897a803f014c011821f008a00840a7867d117a007c330830f0dce3a9c79681030581007e029802f003e173c11e8001040629e4029821f005e011400387bb0eee007c0008511004222f485283b71e5a47142e180190c62016a00fc05300aa000410f9125029e007c004806b04fa053200fcccb00a60084892801f04fa127a00fcc35069a0d4c02a8053004244940008be90c0e4ce413e8cc5003e32ba02ac02f00a708f402a807500a5016e1178081049e0c1202acac5047a2af402d861f00021444029823c804300bc01040538b9e0992028c30b05d2180a01fc03f0001013669786a1032a1c8435a853e808704b46974041975e30241ad8d00800f016400340378b4e106c00040298252046c2ee40259d660b9a010c21f000d004e01c8673000d002e2048000800f0154005814f0002001c009806b00122b12009c0010046173c18b800700de1f0c36f800b035a33145c68ccb14e617d440e806113ca2fa41a68341031e447465f4007862e472c2e780010a22199c3e186df0f72411c0058023035a15f451b8a8d150e034c3fc805300c2471c523834d0682063c88e8a82800b001c002805d00262b42002c013000e001434b8cee800b01440098005192d004e0268a7d002632e42c8823d000e45440128511042200040a78021094218f431885ab1d8a00da009c029269600a40a782190026001c4ea88f7007900a655c801307ae261a009c007004605c400980010082010c1818029029d010e020823d0086424c641404394fa)) (q (ReplayFast.packedGroup 4 0xc0d7926b039e0002001c011003a18c42de80290006012c00f80f70015000e0088005003a18d40128685001a18c402485bd0006037402240038022011c002801d0c6a0094342800d001e0cec6cd916f002e319c3188049005215fc000803f24ea1272000c0470052001c7ae8009000212e4001400f801a004400e8635004a1a140238005001e07746cd802a801f0044012801d0c6216f40148005001e002c2dd802f060201243428635001a45bc013917924da008c139803b006e0634087835d1b41004e2bc804f0029003600280210022007431880270b7645bc014802d006a096c0068007002600e2016c011003a18c40248005002e181c01680290042007431880471fc6098c6bd8abc805b011c012802d007a00cc01884f720123fd42e3900680733f7c0048fe28027013401c8b88801f004c007404f8026483a002c3cb0009013600980508097004c057402d805a0012024cb390009011e9288004808b004c16a40438026089a020c0130f7d00fe0098100807b004c0b5403b8026076201cc01305d100de0098474806b06c400240338026182a018c013016100be00992308057004c6ba4029a12e0012012c67700090086009836e803f004c0fb401d8cea001200dc01303e9006600c8004800f0014009801b000e21a40fa8f5e8037) (q (ReplayFast.packedGroup 2 0xa431880490b7635ec00980070006010c1544003800a000400b80110052007431880490b7635ec0098007000600bc020826680070014008801d0c6a0094342800d0002005c0148631009216ec6bd80130b7a0ce4003813704cd0006008802522de005c002801d0c6a1a140068c67008e00a4007833b1b36) (ReplayFast.packedGroup 1 0x170022001400e80290c6201242dd80011af6004c00c801b000a004400e8001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32199 : (runProg 6 (evenMask 217) (s32199,get4 s32199 0) p32199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s32199 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4046 u127 127),(R (R Z7761 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4887,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z5570,Z1829,Z1829⟩,⟨(R u56 Z2830 56),(R Z6616 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4328 u38 38),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1105,(R (R Z5035 u78 78) u127 127),Z1105,Z1105⟩,⟨(R u56 Z2036 56),(R Z5707 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3199 126),(R Z6879 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4546 u38 38),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5339 u127 127),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2248,(R (R (R Z5871 u53 53) u117 117) u127 127),Z2248,Z2248⟩,⟨Z3489,(R Z7169 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z573,(R Z4768 u22 22),Z573,Z573⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5454 u38 38),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2453 u127 127),(R Z6320 u16 16),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3722,(R Z7551 u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4107 u53 53) u78 78) u117 117),(R Z7808 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R Z4944 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5598 u38 38),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6688,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R Z268 u22 22),Z4372,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1137 7),(R Z5223 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R (R Z5743 u38 38) u53 53) u117 117),Z2083,Z2083⟩,⟨Z3318,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z446,Z4602,Z446,Z446⟩,⟨(R Z1389 u92 92),(R Z5365 u38 38),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2266,Z6028,Z2266,Z2266⟩,⟨Z3563,(R Z7283 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z620,(R Z4798 u127 127),Z620,Z620⟩,⟨(R u1 Z1666 1),Z5486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u108 108),Z6408,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3760,(R (R Z7596 u28 28) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4227 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z4969 u78 78),Z958,Z958⟩,⟨Z1951,(R (R Z5628 u53 53) u117 117),Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R Z6775 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4418 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5772,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3359,(R Z7069 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R Z488 u78 78),Z4654,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 Z1530 126),(R (R Z5393 u53 53) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2345,Z6168,Z2345,Z2345⟩,⟨Z3611,Z7362,Z3611,Z3611⟩⟩,⟨⟨Z705,Z4830,Z705,Z705⟩,⟨(R (R Z1738 u38 38) u50 50),Z5516,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6472,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3862,(R Z7674 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4288,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R (R Z4998 u53 53) u78 78) u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1986 7),(R (R Z5668 u53 53) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),(R (R Z6845 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,(R Z4468 u127 127),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5316 u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R (R (R Z5813 u53 53) u117 117) u127 127),Z2204,Z2204⟩,⟨Z3427,(R (R Z7131 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z529,(R (R (R Z4720 u53 53) u117 117) u127 127),Z529,Z529⟩,⟨Z1580,Z5424,Z1580,Z1580⟩,⟨Z2415,Z6248,Z2415,Z2415⟩,⟨Z3649,(R (R (R (R Z7449 u16 16) u28 28) u92 92) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z751 71),Z4861,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R Z5541 u38 38) u127 127),Z1773,Z1773⟩,⟨Z2666,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2666,Z2666⟩,⟨(R Z3974 u78 78),(R (R Z7736 u28 28) u92 92),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4060 u78 78),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,(R (R Z5582 u53 53) u117 117),Z1835,Z1835⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6636 u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u84 Z187 84),Z4340,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1113,(R (R Z5050 u78 78) u127 127),Z1113,Z1113⟩,⟨(R Z2052 u38 38),(R (R (R Z5713 u38 38) u53 53) u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R (R Z3210 u118 118) u122 122) 126),Z6920,(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4554,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5344,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2252,(R Z5972 u16 16),Z2252,Z2252⟩,⟨Z3500,(R Z7211 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z593 u92 92),(R (R (R Z4780 u22 22) u53 53) u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1640,(R (R Z5463 u38 38) u127 127),Z1640,Z1640⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6336 u16 16) u108 108),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3733,(R Z7563 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4119 u78 78) u127 127),(R (R Z7827 u99 99) u108 108),(R u65 Z29 65)⟩,⟨(R u114 Z908 114),(R Z4950 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1893 u38 38),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),Z6708,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,Z4386,Z292,Z292⟩,⟨(R u7 Z1145 7),(R (R Z5236 u22 22) u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R (R Z5752 u38 38) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,(R Z7005 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z456,Z4614,Z456,Z456⟩,⟨Z1393,(R (R Z5372 u38 38) u127 127),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6052,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,Z7290,Z3570,Z3570⟩⟩,⟨⟨(R Z646 u78 78),(R Z4812 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1678 1),(R Z5493 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6424 u99 99),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3787,(R Z7617 u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4246 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1000 84),(R Z4977 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1961,(R Z5637 u127 127),Z1961,Z1961⟩,⟨(R u57 Z3020 57),(R (R Z6808 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4428 u38 38),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5281 u22 22) u53 53) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5784 u53 53) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,(R Z7077 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R Z492 u78 78),Z4666,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u126 Z1541 126),Z5401,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6188,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3616,Z7369,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z722 7),Z4840,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1744 114),Z5522,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2620,Z6488,Z2620,Z2620⟩,⟨Z3868,(R Z7684 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4299 u53 53) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5010 u38 38) u78 78),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u7 Z1993 7),(R (R Z5676 u53 53) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6855,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4482,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R Z5323 u53 53) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z5821,Z2228,Z2228⟩,⟨Z3437,(R (R Z7136 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z541,(R Z4735 u78 78),Z541,Z541⟩,⟨Z1590,(R Z5430 u127 127),Z1590,Z1590⟩,⟨Z2427,Z6264,Z2427,Z2427⟩,⟨Z3665,(R (R Z7457 u16 16) u108 108),Z3665,Z3665⟩⟩,⟨⟨Z794,(R Z4867 u127 127),Z794,Z794⟩,⟨Z1790,(R (R Z5547 u53 53) u117 117),Z1790,Z1790⟩,⟨(R u56 Z2683 56),(R (R Z6564 u28 28) u92 92),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3986,(R (R Z7740 u28 28) u92 92),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4072 u78 78),(R (R Z7778 u99 99) u108 108),(R u1 Z17 1)⟩,⟨Z864,(R (R Z4929 u22 22) u78 78),Z864,Z864⟩,⟨Z1856,Z5588,Z1856,Z1856⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6652 u99 99),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4355 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5196 u22 22),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2071,(R (R (R Z5721 u38 38) u53 53) u117 117),Z2071,Z2071⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6937 u16 16),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4575 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1361,Z5350,Z1361,Z1361⟩,⟨Z2256,(R (R Z5992 u28 28) u92 92),Z2256,Z2256⟩,⟨Z3506,(R (R Z7248 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4787,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1653 u92 92),Z5473,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2488,Z6356,Z2488,Z2488⟩,⟨Z3741,(R (R Z7588 u28 28) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4196 u22 22),(R Z7843 u108 108),(R u65 Z34 65)⟩,⟨Z935,(R Z4956 u78 78),Z935,Z935⟩,⟨Z1898,Z5609,Z1898,Z1898⟩,⟨(R u121 Z2955 121),(R Z6733 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4396,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5248 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z5759,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3337,(R Z7033 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z469,Z4624,Z469,Z469⟩,⟨(R (R Z1470 u30 30) u61 61),Z5377,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6068,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3579,(R (R Z7322 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z651,Z4816,Z651,Z651⟩,⟨(R u65 Z1703 65),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6440,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3830,(R Z7636 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4256,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z4981 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1971 u118 118),(R (R (R Z5649 u53 53) u117 117) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3030 57),Z6830,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4440,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1220 84),(R Z5290 u22 22),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5794,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3386,(R (R Z7097 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z515,(R (R Z4696 u53 53) u117 117),Z515,Z515⟩,⟨Z1556,(R (R (R Z5414 u53 53) u117 117) u127 127),Z1556,Z1556⟩,⟨(R u126 Z2391 126),Z6204,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,(R Z7394 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z736 71),(R Z4848 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1752 114),(R (R Z5528 u53 53) u117 117),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2634,(R Z6508 u99 99),Z2634,Z2634⟩,⟨Z3882,(R (R Z7696 u28 28) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z156,(R Z4310 u127 127),Z156,Z156⟩,⟨Z1054,(R Z5016 u78 78),Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z5686 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3119 u92 92) u122 122),Z6862,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4510 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5328,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R (R Z5834 u53 53) u117 117) u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3446,Z7144,Z3446,Z3446⟩⟩,⟨⟨Z546,(R Z4741 u78 78),Z546,Z546⟩,⟨(R Z1602 u127 127),Z5435,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2434,Z6284,Z2434,Z2434⟩,⟨Z3691,(R Z7486 u16 16),Z3691,Z3691⟩⟩,⟨⟨(R Z805 u78 78),Z4874,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1820,Z5557,Z1820,Z1820⟩,⟨Z2700,Z6580,Z2700,Z2700⟩,⟨(R Z4006 u38 38),(R (R Z7747 u28 28) u92 92),(R Z4006 u38 38),(R Z4006 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u78 78),(R Z7792 u108 108),(R u65 Z21 65)⟩,⟨(R u114 Z897 114),(R Z4939 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5593,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u56 Z2885 56),Z6672,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4366 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5204 u22 22) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2079 u120 120),(R (R Z5731 u38 38) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3303 126),(R Z6978 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4588 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,Z5356,Z1367,Z1367⟩,⟨Z2260,Z6012,Z2260,Z2260⟩,⟨Z3524,(R (R Z7255 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z603,Z4792,Z603,Z603⟩,⟨(R Z1657 u92 92),(R Z5480 u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2501 u108 108),Z6380,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3756,(R (R Z7592 u28 28) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4212 u22 22) u38 38),(R Z7850 u108 108),(R u1 Z38 1)⟩,⟨Z943,(R Z4964 u78 78),Z943,Z943⟩,⟨(R Z1920 u117 117),(R Z5616 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6744 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4413,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R Z5260 u22 22) u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R (R Z5764 u53 53) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z7059,Z3352,Z3352⟩⟩,⟨⟨Z481,Z4644,Z481,Z481⟩,⟨Z1495,(R (R Z5386 u53 53) u117 117),Z1495,Z1495⟩,⟨Z2336,Z6092,Z2336,Z2336⟩,⟨Z3595,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4824,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1714,Z5511,Z1714,Z1714⟩,⟨(R u114 Z2602 114),(R (R Z6456 u28 28) u92 92),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3858,(R (R Z7650 u28 28) u92 92),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4274,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4989 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1976 u118 118),(R Z5661 u38 38),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3047 121),(R (R Z6840 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4456 u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R (R Z5807 u53 53) u117 117),Z2189,Z2189⟩,⟨Z3415,(R Z7124 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z522,(R (R Z4713 u53 53) u117 117),Z522,Z522⟩,⟨Z1563,(R Z5420 u38 38),Z1563,Z1563⟩,⟨Z2404,Z6224,Z2404,Z2404⟩,⟨Z3642,(R (R (R Z7434 u16 16) u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4855 u38 38) u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1757 114),(R Z5534 u38 38),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2662 u99 99),Z6524,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3886,(R Z7719 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4320,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1074 u117 117),(R (R (R Z5025 u53 53) u78 78) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5698 u53 53) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6868 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4526 u38 38),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5333,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z5852 u127 127),Z2244,Z2244⟩,⟨Z3454,(R Z7163 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z561,(R Z4746 u78 78),Z561,Z561⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨Z2449,(R Z6304 u16 16),Z2449,Z2449⟩,⟨Z3710,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z809,(R (R Z4879 u53 53) u117 117),Z809,Z809⟩,⟨Z1825,(R (R Z5562 u53 53) u117 117),Z1825,Z1825⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6596,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,⟨Z4022,(R (R (R Z7752 u28 28) u92 92) u99 99),Z4022,Z4022⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4055 u22 22) u78 78),(R (R Z7762 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4888 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z5571 u127 127),Z1831,Z1831⟩,⟨(R u56 Z2834 56),Z6620,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u84 Z183 84),Z4330,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1107,(R (R (R Z5038 u53 53) u78 78) u117 117),Z1107,Z1107⟩,⟨(R u56 Z2047 56),(R Z5709 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3202 126),(R Z6880 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z386,(R Z4548 u38 38),Z386,Z386⟩,⟨(R (R Z1337 u92 92) u122 122),Z5340,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2249,Z5956,Z2249,Z2249⟩,⟨Z3491,(R Z7184 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z574,(R (R Z4773 u22 22) u38 38),Z574,Z574⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5455 u38 38),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2454,(R (R Z6324 u16 16) u99 99),Z2454,Z2454⟩,⟨Z3725,(R Z7553 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4108 u53 53) u78 78) u117 117),(R (R Z7823 u99 99) u108 108),(R u65 Z26 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4945 u78 78),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R Z1870 u108 108),(R Z5600 u38 38),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2897 56),(R Z6692 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z269 u38 38),Z4374,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1139 7),(R Z5227 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R (R Z5746 u38 38) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R (R Z6999 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z447,Z4604,Z447,Z447⟩,⟨(R Z1390 u92 92),(R Z5366 u38 38),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2267,Z6036,Z2267,Z2267⟩,⟨Z3564,Z7284,Z3564,Z3564⟩⟩,⟨⟨Z625,Z4799,Z625,Z625⟩,⟨(R u1 Z1669 1),(R Z5487 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2506 u108 108),(R (R Z6412 u28 28) u92 92),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3762,(R Z7601 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4228 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z4971 u78 78),Z969,Z969⟩,⟨Z1954,Z5630,Z1954,Z1954⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z6783 u16 16) u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4420 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5269 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5773 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3372,(R (R (R Z7072 u16 16) u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4658 u53 53) u117 117),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u126 Z1533 126),Z5395,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2346,Z6172,Z2346,Z2346⟩,⟨Z3613,Z7364,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4834 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,(R (R Z5517 u53 53) u117 117),Z1740,Z1740⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6476,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3863,(R Z7678 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4294,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5001 u78 78) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3069 u127 127),(R (R Z6846 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4470 u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),Z5317,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R Z5816 u127 127),Z2207,Z2207⟩,⟨Z3428,(R (R Z7132 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z535,(R Z4730 u127 127),Z535,Z535⟩,⟨Z1581,Z5426,Z1581,Z1581⟩,⟨Z2417,Z6252,Z2417,Z2417⟩,⟨Z3651,(R (R (R Z7450 u16 16) u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨Z754,Z4863,Z754,Z754⟩,⟨Z1779,Z5542,Z1779,Z1779⟩,⟨(R u56 Z2671 56),(R (R Z6548 u28 28) u92 92),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R Z3976 u78 78),(R (R (R Z7737 u28 28) u92 92) u108 108),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4062 u78 78),(R (R Z7766 u28 28) u92 92),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z4921 u22 22) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R (R (R Z5583 u53 53) u117 117) u127 127),Z1836,Z1836⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6640 u99 99) u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z189,Z4342,Z189,Z189⟩,⟨Z1114,(R (R (R Z5052 u53 53) u78 78) u117 117),Z1114,Z1114⟩,⟨Z2058,(R Z5715 u38 38),Z2058,Z2058⟩,⟨Z3228,Z6923,Z3228,Z3228⟩⟩,⟨⟨(R u1 Z398 1),Z4560,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5345,Z1341,Z1341⟩,⟨Z2253,Z5976,Z2253,Z2253⟩,⟨Z3501,(R (R Z7217 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z594 u108 108),(R Z4782 u22 22),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1641,Z5465,Z1641,Z1641⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6340 u16 16),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3735,(R (R Z7568 u28 28) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4120 u78 78) u127 127),(R (R Z7828 u99 99) u108 108),(R u65 Z31 65)⟩,⟨(R u114 Z909 114),(R (R Z4951 u78 78) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5606 u38 38),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2947 57),Z6712,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4390,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1146 7),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z5753,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,Z7008,Z3325,Z3325⟩⟩,⟨⟨Z458,(R Z4618 u127 127),Z458,Z458⟩,⟨Z1447,Z5373,Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),Z6056,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3572,(R (R (R Z7297 u16 16) u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z647 u78 78),Z4813,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5499 u53 53) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6428,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3789,(R Z7623 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4248 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R (R Z4978 u78 78) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1963,(R (R Z5643 u53 53) u117 117),Z1963,Z1963⟩,⟨(R u57 Z3021 57),(R Z6814 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4430,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R Z5283 u22 22),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2171,(R (R (R Z5785 u53 53) u117 117) u127 127),Z2171,Z2171⟩,⟨Z3382,(R (R Z7078 u16 16) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4670 u127 127),Z493,Z493⟩,⟨(R u126 Z1544 126),(R Z5402 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),Z6192,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3618,(R (R Z7379 u99 99) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z723 7),Z4842,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1746 114),Z5523,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2623,Z6492,Z2623,Z2623⟩,⟨Z3875,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4300 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5011 u38 38) u78 78) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),Z5678,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6856 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4494,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),Z5325,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5828 u53 53) u117 117),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3439,Z7139,Z3439,Z3439⟩⟩,⟨⟨Z543,(R Z4737 u78 78),Z543,Z543⟩,⟨Z1591,(R Z5432 u38 38),Z1591,Z1591⟩,⟨Z2428,(R Z6268 u99 99),Z2428,Z2428⟩,⟨Z3668,(R Z7481 u16 16),Z3668,Z3668⟩⟩,⟨⟨Z802,Z4868,Z802,Z802⟩,⟨Z1791,Z5549,Z1791,Z1791⟩,⟨(R u114 Z2694 114),(R (R Z6568 u28 28) u92 92),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3990,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4074 u78 78),(R Z7783 u108 108),(R u1 Z18 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1857,Z5589,Z1857,Z1857⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6656,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4356 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5197 u22 22) u38 38),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2074,(R Z5727 u38 38),Z2074,Z2074⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6942 u16 16) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4582,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5351 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2257,Z5996,Z2257,Z2257⟩,⟨Z3517,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4789,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R Z1654 u92 92),Z5474,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2489,Z6360,Z2489,Z2489⟩,⟨Z3750,(R (R Z7589 u28 28) u92 92),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z35,(R Z4199 u22 22),(R Z7844 u108 108),Z35⟩,⟨(R Z938 u20 20),(R Z4959 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,Z5610,Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R (R Z6738 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4402,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1161 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R Z5760 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3339,(R (R Z7043 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z470,(R (R Z4635 u53 53) u117 117),Z470,Z470⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5378 u53 53) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2325,(R Z6076 u99 99),Z2325,Z2325⟩,⟨Z3589,Z7334,Z3589,Z3589⟩⟩,⟨⟨Z657,Z4817,Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5508 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2589 114),Z6444,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3833,(R Z7639 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4263,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1009 84),(R Z4983 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1973 u118 118),(R Z5652 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3031 57),(R Z6835 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4443,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5795 u127 127),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3388,(R (R Z7108 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z517,Z4702,Z517,Z517⟩,⟨Z1557,(R Z5417 u127 127),Z1557,Z1557⟩,⟨Z2401,(R Z6208 u99 99),Z2401,Z2401⟩,⟨Z3633,(R (R (R Z7413 u16 16) u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z739 71),(R Z4849 u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1754 114),Z5530,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2635,Z6512,Z2635,Z2635⟩,⟨Z3883,(R Z7701 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z159,(R Z4311 u127 127),Z159,Z159⟩,⟨Z1070,(R (R (R Z5017 u53 53) u78 78) u117 117),Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R (R Z5689 u53 53) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z6864 u99 99),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4512 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5329 u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5837 u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3447,(R Z7153 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z548,(R Z4742 u78 78),Z548,Z548⟩,⟨(R Z1603 u127 127),Z5436,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2438,Z6292,Z2438,Z2438⟩,⟨Z3696,(R (R Z7491 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨(R Z806 u78 78),(R Z4875 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1822,(R Z5558 u127 127),Z1822,Z1822⟩,⟨(R u84 Z2701 84),Z6584,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z4010,(R (R (R Z7749 u28 28) u92 92) u99 99),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u78 78),(R Z7793 u108 108),(R u65 Z22 65)⟩,⟨(R u114 Z899 114),(R Z4940 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5594 u53 53) u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u56 Z2888 56),(R Z6676 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4367 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5206 u22 22),Z1129,Z1129⟩,⟨(R Z2080 u120 120),(R (R (R Z5734 u38 38) u53 53) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3306 126),(R Z6988 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5358,Z1384,Z1384⟩,⟨Z2261,(R Z6016 u108 108),Z2261,Z2261⟩,⟨Z3545,(R Z7258 u99 99),Z3545,Z3545⟩⟩,⟨⟨Z606,Z4794,Z606,Z606⟩,⟨(R Z1658 u92 92),Z5481,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2502 u108 108),Z6392,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3757,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4214 u22 22),(R Z7851 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R (R Z4965 u78 78) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1921 u117 117),(R (R Z5621 u53 53) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4415,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R (R Z5261 u22 22) u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,Z5766,Z2131,Z2131⟩,⟨Z3353,(R Z7064 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z482,(R Z4646 u127 127),Z482,Z482⟩,⟨Z1496,Z5388,Z1496,Z1496⟩,⟨Z2339,Z6100,Z2339,Z2339⟩,⟨Z3596,(R (R Z7357 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4825 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1734 u38 38),Z5512,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6460,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3859,(R (R Z7651 u28 28) u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4278,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z4990 u78 78) u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1977,Z5663,Z1977,Z1977⟩,⟨(R u121 Z3048 121),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4462,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),Z5313,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z5809,Z2194,Z2194⟩,⟨Z3422,Z7126,Z3422,Z3422⟩⟩,⟨⟨Z523,(R (R Z4715 u53 53) u117 117),Z523,Z523⟩,⟨Z1566,Z5421,Z1566,Z1566⟩,⟨Z2407,Z6232,Z2407,Z2407⟩,⟨Z3644,(R (R (R Z7444 u16 16) u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R Z4857 u38 38),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1758 114),(R Z5535 u38 38),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2663 u99 99),Z6528,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3895,(R Z7723 u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4322,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1075 u117 117),(R Z5029 u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2023 71),(R Z5701 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6874 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4527 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5335,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2245,(R (R Z5864 u53 53) u117 117),Z2245,Z2245⟩,⟨Z3456,Z7165,Z3456,Z3456⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4747 u53 53) u78 78) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5442 u127 127),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2450 u127 127),(R Z6308 u16 16),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3713,(R (R Z7530 u28 28) u92 92),Z3713,Z3713⟩⟩,⟨⟨(R Z810 u78 78),Z4881,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1826,Z5564,Z1826,Z1826⟩,⟨(R u114 (R u84 Z2708 84) 114),Z6600,(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩,⟨Z4030,(R (R (R Z7753 u28 28) u92 92) u99 99),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4056 u22 22) u78 78),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4894 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R (R Z5577 u53 53) u117 117),Z1832,Z1832⟩,⟨(R Z2851 u53 53),Z6628,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u84 Z184 84),Z4332,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1108,(R (R Z5041 u78 78) u127 127),Z1108,Z1108⟩,⟨Z2048,(R Z5710 u38 38),Z2048,Z2048⟩,⟨(R u126 Z3203 126),(R (R Z6891 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z387,(R (R Z4550 u38 38) u127 127),Z387,Z387⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5341 u38 38),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2250,Z5964,Z2250,Z2250⟩,⟨Z3496,(R (R (R Z7192 u16 16) u28 28) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z577,(R Z4774 u22 22),Z577,Z577⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5456 u38 38),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6328 u16 16),Z2459,Z2459⟩,⟨Z3727,(R Z7557 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4116 u78 78),(R Z7824 u99 99),(R u65 Z27 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4947 u78 78),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1871,(R Z5601 u38 38),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6700 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4376,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1141 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R (R Z7000 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z452,(R (R Z4607 u53 53) u117 117),Z452,Z452⟩,⟨(R Z1391 u92 92),(R (R (R Z5369 u38 38) u53 53) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2295,(R Z6044 u16 16),Z2295,Z2295⟩,⟨Z3566,(R Z7287 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z641,Z4800,Z641,Z641⟩,⟨(R u1 Z1672 1),Z5489,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6416,Z2507,Z2507⟩,⟨Z3763,Z7604,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4239 u22 22) u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R Z4972 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1955,(R Z5631 u127 127),Z1955,Z1955⟩,⟨Z3018,(R (R Z6789 u16 16) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),Z4422,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R (R Z5273 u22 22) u53 53) u117 117),Z1182,Z1182⟩,⟨(R Z2160 u58 58),(R (R Z5779 u53 53) u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3373,(R Z7073 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z490,(R (R Z4659 u53 53) u117 117),Z490,Z490⟩,⟨(R u126 Z1535 126),(R Z5396 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2347,(R Z6176 u16 16),Z2347,Z2347⟩,⟨Z3614,(R Z7366 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R Z4837 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1741 114),Z5519,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2613,(R Z6480 u108 108),Z2613,Z2613⟩,⟨Z3864,(R Z7682 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4297 u53 53) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1044 u22 22),(R (R Z5007 u38 38) u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1990 7),(R Z5671 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R (R Z6847 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z5319,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z5818,Z2210,Z2210⟩,⟨Z3430,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z538,(R Z4732 u127 127),Z538,Z538⟩,⟨Z1584,(R (R Z5427 u53 53) u117 117),Z1584,Z1584⟩,⟨Z2418,(R (R Z6256 u28 28) u92 92),Z2418,Z2418⟩,⟨Z3661,(R (R (R Z7451 u16 16) u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z790,(R (R Z4864 u53 53) u117 117),Z790,Z790⟩,⟨Z1787,Z5543,Z1787,Z1787⟩,⟨(R u56 Z2672 56),(R (R Z6552 u28 28) u92 92),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R Z3982 u22 22),(R (R Z7738 u28 28) u92 92),(R Z3982 u22 22),(R Z3982 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4064 u78 78),(R (R Z7767 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1837,(R Z5586 u127 127),Z1837,Z1837⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6644 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z194,Z4343,Z194,Z194⟩,⟨Z1116,(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),Z1116,Z1116⟩,⟨Z2061,(R (R Z5716 u38 38) u127 127),Z2061,Z2061⟩,⟨Z3231,(R Z6928 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),Z4562,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,Z5347,Z1355,Z1355⟩,⟨Z2254,Z5980,Z2254,Z2254⟩,⟨Z3503,(R Z7234 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4785,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1646,(R (R Z5469 u53 53) u117 117),Z1646,Z1646⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6348 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3737,(R (R Z7578 u28 28) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4191 u22 22),(R Z7833 u108 108),(R u65 Z32 65)⟩,⟨(R u114 Z910 114),(R Z4952 u78 78),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5607 u38 38) u127 127),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6721 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z295 u78 78),Z4392,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1148 7),(R Z5245 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5754,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7027 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4619 u127 127),Z459,Z459⟩,⟨Z1461,Z5374,Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6060,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3574,(R Z7298 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R Z649 u78 78),Z4814,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5502 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6432,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3823,(R Z7627 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4251 u22 22) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1003 84),(R Z4979 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1965,(R Z5646 u127 127),Z1965,Z1965⟩,⟨(R u57 Z3022 57),Z6817,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4432,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R Z5287 u22 22),Z1210,Z1210⟩,⟨Z2180,(R Z5788 u127 127),Z2180,Z2180⟩,⟨Z3384,(R Z7080 u16 16),Z3384,Z3384⟩⟩,⟨⟨Z503,(R Z4671 u127 127),Z503,Z503⟩,⟨Z1553,(R (R Z5408 u53 53) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R (R Z6196 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3619,(R Z7388 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4845 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,Z5524,Z1749,Z1749⟩,⟨Z2632,(R (R Z6496 u28 28) u92 92),Z2632,Z2632⟩,⟨Z3880,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4305,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,(R Z5013 u78 78),Z1050,Z1050⟩,⟨(R u7 Z1996 7),(R Z5679 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6858,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4500 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5326 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5831 u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3443,(R Z7141 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z544,(R Z4738 u78 78),Z544,Z544⟩,⟨Z1600,Z5433,Z1600,Z1600⟩,⟨Z2429,Z6272,Z2429,Z2429⟩,⟨Z3689,(R (R Z7484 u16 16) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z803,Z4869,Z803,Z803⟩,⟨Z1818,(R Z5550 u127 127),Z1818,Z1818⟩,⟨(R u114 Z2695 114),Z6572,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3996,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4082 u78 78),(R Z7787 u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R Z4937 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1860,Z5590,Z1860,Z1860⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6660 u108 108),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5198 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2077 u120 120),(R (R (R Z5728 u38 38) u53 53) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6955 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4586 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),Z5353,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2258,(R Z6004 u99 99),Z2258,Z2258⟩,⟨Z3519,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z599,Z4790,Z599,Z599⟩,⟨(R Z1655 u92 92),Z5476,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2495,(R (R Z6364 u28 28) u92 92),Z2495,Z2495⟩,⟨Z3753,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4203 u22 22),(R Z7845 u108 108),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z4961 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,(R (R Z5613 u53 53) u117 117),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z6741 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4407 u53 53) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5256 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z5761,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,(R Z7049 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z476,(R (R Z4636 u53 53) u117 117),Z476,Z476⟩,⟨(R (R Z1472 u30 30) u61 61),Z5380,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z6080,Z2332,Z2332⟩,⟨Z3591,(R Z7349 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4818,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1706 u99 99),Z5509,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u114 Z2590 114),Z6448,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3835,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4266,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1012 84),(R Z4984 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1974 u118 118),(R Z5658 u38 38),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3032 57),Z6838,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4452,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5303 u22 22) u53 53) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2187 u122 122),(R (R Z5798 u53 53) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3390,Z7116,Z3390,Z3390⟩⟩,⟨⟨Z518,Z4704,Z518,Z518⟩,⟨Z1560,Z5418,Z1560,Z1560⟩,⟨Z2402,Z6212,Z2402,Z2402⟩,⟨Z3635,(R (R (R Z7424 u16 16) u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z740 71),(R Z4851 u38 38),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1755 114),(R Z5531 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2660 u99 99),Z6516,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3884,Z7704,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4312 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),(R Z5019 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),Z5691,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R Z6865 u99 99) u108 108),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4518 u38 38),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,Z5330,Z1288,Z1288⟩,⟨(R Z2241 u99 99),(R (R Z5848 u53 53) u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3451,(R (R Z7154 u99 99) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z550,(R Z4743 u78 78),Z550,Z550⟩,⟨(R Z1604 u127 127),Z5438,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2440,(R Z6296 u16 16),Z2440,Z2440⟩,⟨Z3707,Z7500,Z3707,Z3707⟩⟩,⟨⟨(R Z807 u78 78),Z4876,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1823,Z5559,Z1823,Z1823⟩,⟨(R u84 Z2702 84),(R Z6588 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z4014,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4096 u78 78),(R (R Z7799 u99 99) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R (R Z4941 u38 38) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1867 u99 99),Z5596,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6680,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4368 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5214 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u120 120),(R Z5736 u38 38),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6992 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨Z1386,(R (R Z5359 u53 53) u117 117),Z1386,Z1386⟩,⟨Z2262,Z6020,Z2262,Z2262⟩,⟨Z3546,(R Z7261 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z609,(R (R Z4795 u53 53) u117 117),Z609,Z609⟩,⟨Z1659,Z5483,Z1659,Z1659⟩,⟨(R Z2503 u108 108),Z6400,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3758,(R (R Z7594 u28 28) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4218 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R Z4966 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1922 u117 117),(R Z5624 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z6769 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4416,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z5767 u127 127),Z2136,Z2136⟩,⟨Z3355,Z7066,Z3355,Z3355⟩⟩,⟨⟨Z486,(R Z4647 u127 127),Z486,Z486⟩,⟨Z1497,Z5390,Z1497,Z1497⟩,⟨Z2342,(R Z6112 u16 16),Z2342,Z2342⟩,⟨Z3609,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4827 u38 38),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5513,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6464,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3860,(R Z7656 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z87,Z4284,Z87,Z87⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4992 u78 78),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1981 7),Z5664,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),(R (R Z6843 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4464,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),Z5314,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,(R Z5810 u127 127),Z2196,Z2196⟩,⟨Z3424,(R (R Z7128 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z525,(R (R Z4716 u53 53) u117 117),Z525,Z525⟩,⟨Z1578,Z5422,Z1578,Z1578⟩,⟨Z2412,(R Z6236 u16 16),Z2412,Z2412⟩,⟨Z3645,(R (R (R (R Z7446 u16 16) u28 28) u92 92) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),Z4859,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,(R (R (R Z5538 u38 38) u53 53) u117 117),Z1760,Z1760⟩,⟨(R Z2664 u99 99),Z6532,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3922,(R Z7729 u108 108),Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4324,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1103,(R (R (R Z5032 u53 53) u78 78) u117 117),Z1103,Z1103⟩,⟨(R Z2024 u99 99),(R (R Z5703 u53 53) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3195 126),Z6876,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5336 u53 53) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2246,(R (R (R Z5865 u53 53) u117 117) u127 127),Z2246,Z2246⟩,⟨Z3458,(R Z7167 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4749 u78 78),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R (R (R Z6312 u16 16) u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3715,Z7538,Z3715,Z3715⟩⟩,⟨⟨Z811,(R Z4882 u127 127),Z811,Z811⟩,⟨Z1827,(R Z5565 u127 127),Z1827,Z1827⟩,⟨(R u84 Z2712 84),(R Z6604 u99 99),(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R (R Z4036 u53 53) u117 117),(R (R (R Z7755 u28 28) u92 92) u108 108),(R (R Z4036 u53 53) u117 117),(R (R Z4036 u53 53) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4058 u78 78),(R (R (R Z7764 u28 28) u92 92) u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4899 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5580 u127 127),Z1833,Z1833⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6632 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u84 Z186 84),Z4334,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1110,(R (R (R Z5047 u53 53) u78 78) u117 117),Z1110,Z1110⟩,⟨(R u56 Z2049 56),(R Z5712 u38 38),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3209 126),(R Z6913 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4552 u38 38) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u122 122),Z5342,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2251,Z5968,Z2251,Z2251⟩,⟨Z3498,(R (R Z7198 u16 16) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z583,(R Z4776 u22 22),Z583,Z583⟩,⟨Z1634,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1634,Z1634⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6332 u16 16),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3729,(R Z7561 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4118 u78 78) u127 127),(R Z7825 u99 99),(R u65 Z28 65)⟩,⟨Z907,(R (R (R Z4948 u53 53) u78 78) u117 117),Z907,Z907⟩,⟨Z1882,(R Z5603 u38 38),Z1882,Z1882⟩,⟨(R u57 Z2941 57),Z6704,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R Z4380 u38 38),Z289,Z289⟩,⟨(R u7 Z1143 7),(R Z5233 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7003,Z3321,Z3321⟩⟩,⟨⟨Z453,(R (R Z4608 u53 53) u117 117),Z453,Z453⟩,⟨(R Z1392 u92 92),(R Z5371 u38 38),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3569,(R Z7289 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z644,(R (R Z4809 u53 53) u117 117),Z644,Z644⟩,⟨(R u1 Z1677 1),(R (R Z5490 u53 53) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2522 57),Z6420,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3764,Z7611,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R (R (R Z4975 u53 53) u78 78) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,Z5636,Z1957,Z1957⟩,⟨(R u57 Z3019 57),Z6805,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4426 u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1202 56),(R Z5275 u22 22),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5782 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,(R (R Z7075 u16 16) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4660 u53 53) u117 117),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u126 Z1539 126),(R (R Z5399 u53 53) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2377 126),Z6184,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3615,Z7367,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),Z4839,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5520 u127 127),Z1743,Z1743⟩,⟨Z2619,Z6484,Z2619,Z2619⟩,⟨Z3866,(R Z7683 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4298 u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1992 7),Z5673,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6852 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4478,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z5320,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,(R (R Z5819 u53 53) u117 117),Z2212,Z2212⟩,⟨Z3434,(R (R Z7135 u28 28) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z540,(R (R Z4734 u22 22) u78 78),Z540,Z540⟩,⟨Z1585,Z5429,Z1585,Z1585⟩,⟨Z2423,Z6260,Z2423,Z2423⟩,⟨Z3663,(R (R (R Z7452 u16 16) u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z791,Z4866,Z791,Z791⟩,⟨Z1788,Z5544,Z1788,Z1788⟩,⟨Z2674,(R (R Z6560 u28 28) u92 92),Z2674,Z2674⟩,⟨(R Z3983 u22 22),(R (R Z7739 u28 28) u92 92),(R Z3983 u22 22),(R Z3983 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4065 u78 78),(R (R Z7768 u28 28) u92 92),(R u1 Z16 1)⟩,⟨Z859,(R (R Z4927 u22 22) u78 78),Z859,Z859⟩,⟨Z1838,(R Z5587 u38 38),Z1838,Z1838⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6648 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4344,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R (R Z5056 u78 78) u127 127),Z1119,Z1119⟩,⟨Z2067,(R Z5717 u38 38),Z2067,Z2067⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z6936 u16 16) u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4564,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z5348 u53 53) u117 117),Z1358,Z1358⟩,⟨Z2255,Z5988,Z2255,Z2255⟩,⟨Z3505,(R Z7244 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4786,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1652,(R Z5472 u127 127),Z1652,Z1652⟩,⟨Z2482,Z6352,Z2482,Z2482⟩,⟨Z3739,(R Z7584 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4195 u22 22),(R Z7839 u108 108),(R u65 Z33 65)⟩,⟨Z917,(R Z4953 u78 78),Z917,Z917⟩,⟨(R Z1897 u53 53),Z5608,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2954 121),Z6732,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,Z4394,Z296,Z296⟩,⟨(R u7 Z1149 7),(R (R Z5247 u22 22) u38 38),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R (R Z5757 u53 53) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,(R Z7032 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z462,Z4623,Z462,Z462⟩,⟨(R (R Z1469 u30 30) u61 61),Z5375,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6064 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3575,(R (R Z7303 u16 16) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z650 u78 78),(R Z4815 u38 38),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1695 65),(R (R Z5504 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z6436 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3824,(R Z7629 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4254,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R (R Z4980 u38 38) u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1968,(R (R Z5648 u53 53) u117 117),Z1968,Z1968⟩,⟨(R u57 Z3029 57),(R (R Z6829 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4434,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5792 u53 53) u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3385,Z7093,Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R Z4695 u53 53) u117 117),Z514,Z514⟩,⟨Z1554,(R (R Z5413 u53 53) u117 117),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z6200,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,(R Z7393 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z733 71),Z4847,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1750 114),Z5525,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2633,Z6500,Z2633,Z2633⟩,⟨Z3881,(R (R Z7695 u28 28) u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,Z4306,Z141,Z141⟩,⟨Z1051,(R Z5014 u78 78),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z5680,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6859 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4506,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z5327,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u108 108),(R (R Z5833 u53 53) u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3445,Z7143,Z3445,Z3445⟩⟩,⟨⟨Z545,(R Z4739 u78 78),Z545,Z545⟩,⟨(R Z1601 u127 127),Z5434,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2432,Z6276,Z2432,Z2432⟩,⟨Z3690,(R (R Z7485 u16 16) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z804,(R (R Z4872 u53 53) u117 117),Z804,Z804⟩,⟨Z1819,Z5551,Z1819,Z1819⟩,⟨(R u114 (R u84 Z2696 84) 114),(R Z6576 u99 99),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,⟨Z4002,(R (R Z7746 u28 28) u92 92),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u78 78),(R Z7791 u108 108),(R u65 Z20 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4938 u78 78),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1863,Z5591,Z1863,Z1863⟩,⟨(R u56 Z2884 56),Z6664,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4364,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5200 u22 22),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2078,(R Z5730 u38 38),Z2078,Z2078⟩,⟨(R u126 Z3302 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4587 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),Z5355,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,Z6008,Z2259,Z2259⟩,⟨Z3521,(R (R Z7254 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z602,Z4791,Z602,Z602⟩,⟨Z1656,(R (R Z5477 u53 53) u117 117),Z1656,Z1656⟩,⟨Z2500,Z6368,Z2500,Z2500⟩,⟨Z3754,(R (R Z7591 u28 28) u92 92),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4207 u22 22),Z7848,(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R (R (R Z4962 u53 53) u78 78) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,Z5615,Z1919,Z1919⟩,⟨(R u121 Z2958 121),Z6743,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4408 u53 53) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z5259 u22 22) u38 38),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z5763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R (R Z7058 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z480,Z4642,Z480,Z480⟩,⟨Z1487,(R Z5381 u127 127),Z1487,Z1487⟩,⟨Z2334,Z6084,Z2334,Z2334⟩,⟨Z3593,(R (R Z7353 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4822 u53 53) u117 117),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1712,(R Z5510 u38 38),Z1712,Z1712⟩,⟨(R u114 Z2596 114),Z6452,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3854,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4270 u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1015 84),(R (R (R Z4987 u53 53) u78 78) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1975 u118 118),(R (R (R Z5659 u38 38) u53 53) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3046 121),(R (R Z6839 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4455 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R (R (R Z5308 u22 22) u53 53) u117 117),Z1235,Z1235⟩,⟨(R (R Z2188 u108 108) u122 122),Z5800,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3413,(R (R Z7118 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z519,(R Z4706 u127 127),Z519,Z519⟩,⟨Z1562,Z5419,Z1562,Z1562⟩,⟨Z2403,Z6216,Z2403,Z2403⟩,⟨Z3641,(R (R Z7430 u16 16) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R Z4852 u38 38),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5532 u38 38),Z1756,Z1756⟩,⟨Z2661,(R Z6520 u108 108),Z2661,Z2661⟩,⟨Z3885,(R Z7717 u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z163,Z4314,Z163,Z163⟩,⟨(R Z1073 u117 117),(R (R Z5020 u78 78) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5692 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z6867 u99 99),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4524 u38 38),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1296,Z5332,Z1296,Z1296⟩,⟨Z2243,(R (R (R Z5849 u53 53) u117 117) u127 127),Z2243,Z2243⟩,⟨Z3452,(R Z7155 u99 99),Z3452,Z3452⟩⟩,⟨⟨Z555,(R Z4744 u78 78),Z555,Z555⟩,⟨(R Z1605 u127 127),(R (R Z5439 u53 53) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2448 u127 127),(R Z6300 u16 16),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3708,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R Z808 u78 78),Z4878,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1824,Z5561,Z1824,Z1824⟩,⟨(R u114 Z2706 114),Z6592,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z4020,(R (R (R Z7751 u28 28) u92 92) u99 99),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4105 u53 53) u78 78) u117 117),(R Z7802 u99 99),(R u65 Z24 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4942 u78 78),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5597 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6684,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z247,Z4370,Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u120 120),(R (R Z5737 u38 38) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3317,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z440,Z4595,Z440,Z440⟩,⟨(R Z1388 u92 92),Z5361,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2264,Z6024,Z2264,Z2264⟩,⟨Z3547,(R Z7279 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z615,Z4797,Z615,Z615⟩,⟨(R u1 Z1663 1),(R (R Z5484 u53 53) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,Z6404,Z2504,Z2504⟩,⟨Z3759,(R (R Z7595 u28 28) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4219 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R Z4968 u38 38) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),Z5625,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6770,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4417 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5266 u22 22) u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R Z5770 u53 53) u117 117),Z2151,Z2151⟩,⟨Z3357,(R Z7068 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z487 u78 78),(R Z4648 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,Z5392,Z1498,Z1498⟩,⟨Z2344,Z6120,Z2344,Z2344⟩,⟨Z3610,(R (R Z7360 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4828,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1736 u50 50),Z5514,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6468 u99 99),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3861,(R Z7672 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,Z4286,Z88,Z88⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4995 u78 78),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1984 7),Z5665,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4466 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),Z5315,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,(R (R Z5812 u53 53) u117 117),Z2198,Z2198⟩,⟨Z3425,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3425,Z3425⟩⟩,⟨⟨Z526,(R (R (R Z4719 u53 53) u117 117) u127 127),Z526,Z526⟩,⟨Z1579,Z5423,Z1579,Z1579⟩,⟨Z2413,Z6244,Z2413,Z2413⟩,⟨Z3647,(R (R (R Z7448 u16 16) u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z749 71),Z4860,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,(R Z5540 u38 38),Z1767,Z1767⟩,⟨(R Z2665 u99 99),(R (R Z6536 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3939,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4326 u38 38),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1104,(R Z5034 u78 78),Z1104,Z1104⟩,⟨Z2030,(R (R (R Z5704 u53 53) u117 117) u127 127),Z2030,Z2030⟩,⟨(R u126 Z3198 126),(R Z6878 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4540 u38 38) u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5338,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2247,(R Z5868 u127 127),Z2247,Z2247⟩,⟨Z3488,(R Z7168 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4750 u78 78) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5450 u53 53) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u127 127),(R Z6316 u16 16),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3716,Z7545,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4885 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R (R Z5568 u53 53) u117 117),Z1828,Z1828⟩,⟨Z2825,Z6612,Z2825,Z2825⟩,⟨Z4042,(R (R (R Z7759 u28 28) u92 92) u108 108),Z4042,Z4042⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32199 ok32199)
