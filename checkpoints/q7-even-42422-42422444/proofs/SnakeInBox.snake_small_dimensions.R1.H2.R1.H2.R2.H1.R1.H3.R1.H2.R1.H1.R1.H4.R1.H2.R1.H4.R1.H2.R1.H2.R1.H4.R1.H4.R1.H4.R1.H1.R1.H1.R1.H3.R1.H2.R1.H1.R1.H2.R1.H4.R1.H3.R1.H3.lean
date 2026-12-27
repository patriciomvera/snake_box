import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s38262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (node (lf 1253521) (lf 1008918473160097803) (lf 1253521) (lf 1253521)) (node (lf 1548461) (lf 1026919679543509044) (lf 1548461) (lf 1548461)) (node (lf 15101305051) (lf 1103490770289606676) (lf 15101305051) (lf 15101305051))) (node (node (lf 1188963496369373188) (lf 3277145) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416508069) (lf 6641602569237720039448) (lf 12416508069) (lf 12416508069)) (node (lf 11953940565911115702276) (lf 8412634134196832010298) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1099005867796758692) (lf 1103509465611436106) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 11879456909) (lf 1026904286984699928) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 6715425585324827770924) (lf 4228243499) (lf 4228243499)) (node (lf 13893198019) (lf 1026940575230492762) (lf 13893198019) (lf 13893198019)) (node (lf 69826572574823) (lf 7010555458514021908492) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13745439023113) (lf 918834388602028086) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 9150566939844758159404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728595) (lf 1035947768579670106) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 8560054952304818077732) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1026937272333533268) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309487) (lf 864791191529979958) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393756454942) (lf 1103478676735262756) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (node (lf 15637881009) (lf 819738702581776408) (lf 15637881009) (lf 15637881009)) (node (lf 125908377182341) (lf 9150620990736868098106) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161191059) (lf 109962705862667) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8264961094718503436332) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 13422805104) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 828744804740546580) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404224882845061103626) (lf 100064618856502) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651925142) (lf 6863008549512073887796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704818709) (lf 9150621013826612281444) (lf 5704818709) (lf 5704818709)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 119856096477274) (lf 12148056227) (lf 12148056227)) (node (lf 12953575609) (lf 954863184077553718) (lf 12953575609) (lf 12953575609)) (node (lf 17248821471) (lf 1103509463195516966) (lf 17248821471) (lf 17248821471))) (node (node (lf 647185) (lf 3408249) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 109961364357144) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893181639) (lf 8265096213702441074752) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642343) (lf 7453151215494289850380) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268876947) (lf 94565516541963) (lf 10268876947) (lf 10268876947)) (node (lf 3959857203) (lf 7822284272944942678060) (lf 3959857203) (lf 3959857203)) (node (lf 7449731143) (lf 1026932872743518284) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 6272631657866327261206) (lf 2023603) (lf 2023603))) (node (node (lf 1810587) (lf 102263037575179) (lf 1810587) (lf 1810587)) (node (lf 12416622745) (lf 8265006135112823734324) (lf 12416622745) (lf 12416622745)) (node (lf 135254830104774) (lf 1103478674856214536) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293449) (lf 891813893100847152) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1117018059967332363) (lf 1368103) (lf 1368103)) (node (lf 6644359235) (lf 1116992771199991862) (lf 6644359235) (lf 6644359235)) (node (lf 1859779) (lf 134703329247300) (lf 1859779) (lf 1859779))) (node (node (lf 1302663) (lf 774702707851493400) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 8412697165899917639704) (lf 103915728511147) (lf 103915728511147)) (node (lf 1044949476249747652) (lf 1035933474928508992) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040878283) (lf 828752500785184780) (lf 16040878283) (lf 16040878283))) (node (node (lf 7822230218758660702340) (lf 954862082686615563) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347856916) (lf 7822338316140471222316) (lf 169328347856916) (lf 169328347856916)) (node (lf 12396644407632502292496) (lf 1026937270790029396) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 7674611231267590848538) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596055) (lf 105561572507659) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 8412670159695316156468) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 134702523580428) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 1044949475108126800) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548869) (lf 3227943) (lf 548869) (lf 548869)) (node (lf 1843345) (lf 1035940073541779532) (lf 1843345) (lf 1843345)) (node (lf 69823350956087) (lf 1116991671688364084) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 1103512760522489876) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490069641) (lf 3440987) (lf 13490069641) (lf 13490069641)) (node (lf 11879637129) (lf 7527046284777389129752) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289283) (lf 8412670162993851039802) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 1103509466953613406) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940553) (lf 1035911484024225803) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 8043591158634331406380) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 1026943873765376096) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 909828289194442764) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893333) (lf 954863185889493046) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586627) (lf 1117012562812010586) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 891813892295540772) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 1035944469373550603) (lf 12013854883) (lf 12013854883)) (node (lf 864796144299327646) (lf 1008916279908368438) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195679) (lf 1103492970386636836) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 9887797121270329483274) (lf 3244399) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1044936280432230564) (lf 900825488791437336) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 1116994970625966138) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 936849886690279432) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013756563) (lf 954857688062918700) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 7084387488397454164012) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 990906280989769868) (lf 954875278705459276) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129454063665) (lf 7010501419716539875348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579283) (lf 954865381221548043) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719541) (lf 8264961099116549947444) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364932) (lf 1117018060370149476) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260675) (lf 1071957877524906022) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 1035951066443415563) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171377) (lf 8412697182392592056374) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 1103489672254357546) (lf 1859683) (lf 1859683))) (node (node (lf 385055) (lf 3539321) (lf 385055) (lf 385055)) (node (lf 12550758563) (lf 8412634115505134338072) (lf 12550758563) (lf 12550758563)) (node (lf 15503843527) (lf 9150539929242110165056) (lf 15503843527) (lf 15503843527)) (node (lf 1621361844068098148) (lf 8781316788803793485836) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 14295408787) (lf 1116987274916986924) (lf 14295408787) (lf 14295408787)) (node (lf 12550840499) (lf 8486367059599694495788) (lf 12550840499) (lf 12550840499)) (node (lf 14966989007) (lf 1117004865827897420) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 855785094336987158) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1220749) (lf 954868683179196480) (lf 1220749) (lf 1220749)) (node (lf 136902151184537) (lf 954873084245606452) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830006422) (lf 1103490769484300296) (lf 135254830006422) (lf 135254830006422)) (node (lf 3244301) (lf 1044936280431722544) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73735) (lf 3162443) (lf 73735) (lf 73735)) (node (lf 10847144912192639614982) (lf 126452897808486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235326147) (lf 7527136375461634375738) (lf 15235326147) (lf 15235326147)) (node (lf 7047258181) (lf 134705074077790) (lf 7047258181) (lf 7047258181))) (node (node (lf 1695903) (lf 819738704125280280) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 8486511163792654336024) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747592) (lf 1116998269160849472) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15973761226) (lf 6272640659568023879692) (lf 15973761226) (lf 15973761226))) (node (node (lf 84022336846697872777953286) (lf 1026919677798285323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 918828889500385324) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573325) (lf 9150621005030519259220) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 936849887898239002) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564831) (lf 123158725189728) (lf 1564831) (lf 1564831)) (node (lf 855787295844155546) (lf 954862085505450036) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765570287405265141786) (lf 1103492968776024076) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 8781695118660283990078) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 286731) (lf 286731)) (node (lf 15101075609) (lf 1117004866834595916) (lf 15101075609) (lf 15101075609)) (node (lf 69823216672799) (lf 7822257256844736544822) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810645) (lf 1103489670912180246) (lf 1810645) (lf 1810645))) (node (node (lf 106507) (lf 3211615) (lf 106507) (lf 106507)) (node (lf 15637733513) (lf 8412490000317058220056) (lf 15637733513) (lf 15637733513)) (node (lf 125907840344261) (lf 8412697184591615311930) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 828739306377019400) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1204243) (lf 1116976279800709144) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 9150395803058917769260) (lf 16040468655) (lf 16040468655)) (node (lf 42336231399437) (lf 1035953272043389028) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 1071957875780075532) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393367) (lf 1026920779659116598) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841255) (lf 9150611975841031946284) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916691) (lf 1026943868799320160) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 1044936279626416164) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1117009265149542484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581121) (lf 109963377623094) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 1103475378334548006) (lf 14967070879) (lf 14967070879))) (node (node (lf 11610988677) (lf 3342703) (lf 11610988677) (lf 11610988677)) (node (lf 1044936280432214152) (lf 918844285347528728) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1468216364241534982) (lf 1026930679088971840) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 9076870068535266394278) (lf 6051198665889813790732) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 29138736029715) (lf 981879286095626284) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460911) (lf 8043618180232095678508) (lf 12953460911) (lf 12953460911)) (node (lf 5436465227) (lf 981896876469731404) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 891813891221798932) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 1008908580441292858) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 900822192135553076) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653250196) (lf 136347898544240) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3416479) (lf 828759099868315690) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 1117015862219309152) (lf 12148056197) (lf 12148056197)) (node (lf 17248559289) (lf 1008906380545622070) (lf 17248559289) (lf 17248559289)) (node (lf 6913024035) (lf 134702523875376) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187979) (lf 3359103) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 918817895323631640) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 981890279399964736) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 6272586616372495335436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14295441557) (lf 837768490630152203) (lf 14295441557) (lf 14295441557)) (node (lf 12282388643) (lf 918844286689706028) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 8486484175180238897236) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 6493992588950267789338) (lf 2007221) (lf 2007221))) (node (node (lf 1810573) (lf 1008911878976176192) (lf 1810573) (lf 1810573)) (node (lf 34638576050203) (lf 109963243290676) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120868889) (lf 1103509461182251016) (lf 8120868889) (lf 8120868889)) (node (lf 3162383) (lf 1044939579503476798) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 126452293746699) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 9150449853951027707962) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 1103509464806129726) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1140957193) (lf 109961364463640) (lf 1140957193) (lf 1140957193)) (node (lf 846771849111306380) (lf 1026904285441196056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12175202411205714526218) (lf 112163608723532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857051963562) (lf 828755799320117260) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10256632915856606773254) (lf 98963563118603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424759956) (lf 8265096202707324796972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 1117009264277127252) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956299961) (lf 8781587012478017601562) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14966579355) (lf 126457259802635) (lf 14966579355) (lf 14966579355)) (node (lf 12685107381) (lf 8412724202890844700724) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1103464382010146836) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)))) (node (node (node (node (lf 548899) (lf 3326251) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 981901273039798283) (lf 2885984291) (lf 2885984291)) (node (lf 106115691405487) (lf 900825490804703286) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 1103489671180615706) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1155211) (lf 3490145) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 7527082313574408159256) (lf 12416491657) (lf 12416491657)) (node (lf 125907571875973) (lf 8486529196882861523002) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643271) (lf 828744803935240200) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1812127763) (lf 819749693805658123) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 900819992575393836) (lf 12819226791) (lf 12819226791)) (node (lf 5436448781) (lf 126457259884646) (lf 5436448781) (lf 5436448781)) (node (lf 7584211025) (lf 7674755338759085572108) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416393353) (lf 100064618741814) (lf 12416393353) (lf 12416393353)) (node (lf 135802505322663) (lf 1035922480751755308) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569923) (lf 1117015860944175200) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 828759099599880230) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1026940568519524363) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 21475369008) (lf 918834387998048310) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818512) (lf 1103489671985922086) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994520702001000833034) (lf 1026930676404617240) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12027736546106338197510) (lf 7822338327135587500096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 828743704692031500) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801122309) (lf 1026915282369413164) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 837764096207568940) (lf 12953460881) (lf 12953460881)) (node (lf 5302214727) (lf 1008918474234003532) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 8560145015501272629268) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 102262098051083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622839) (lf 837768494254080052) (lf 16711622839) (lf 16711622839)) (node (lf 16577716423) (lf 1103466580228128776) (lf 16577716423) (lf 16577716423)) (node (lf 3178761) (lf 8781442906086034505770) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 125353386180708) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1026920779055136822) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1103496269726875696) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 954846691403137048) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 8486529200181396406336) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 7453178237092054122508) (lf 16712016101) (lf 16712016101))) (node (node (lf 12147925125) (lf 918833289090400308) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 1035937877001551916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297862) (lf 1008922872280514644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 828753601236353050) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 105562176880704) (lf 2080595991) (lf 2080595991)) (node (lf 1414162721943142426) (lf 8412634130898297126964) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 189124053729304) (lf 1103472078054785036) (lf 189124053729304) (lf 189124053729304)) (node (lf 3293455) (lf 1044943977549987910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 136348770959472) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 109963645943866) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867797004484) (lf 1103512763743715396) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 5435957257) (lf 981868287690473483) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 9150620972045170425880) (lf 3288719399) (lf 3288719399)) (node (lf 13893214411) (lf 1026937276695609428) (lf 13893214411) (lf 13893214411)) (node (lf 827469) (lf 7453250294686092181516) (lf 827469) (lf 827469))) (node (node (lf 12282159251) (lf 837769595309211702) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 954857687458938924) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 8486529214475047567450) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284664) (lf 828755800930730020) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302681) (lf 13422878846) (lf 1302681) (lf 1302681)) (node (lf 12953559213) (lf 1008905281033994292) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867162) (lf 1103478675661520916) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277083))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 1581209) (lf 1026932874287022156) (lf 1581209) (lf 1581209)) (node (lf 1564735) (lf 1035926877858742324) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1103496267847827476) (lf 14832853205) (lf 14832853205))) (node (node (lf 1188963496839159814) (lf 3342681) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11208532105) (lf 6862963498122637312024) (lf 11208532105) (lf 11208532105)) (node (lf 112713432342723) (lf 918836586081779770) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 1103512764146368586) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 1026904284635267083) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 900818893063749676) (lf 7449468971) (lf 7449468971)) (node (lf 14698537163) (lf 1035947774485250138) (lf 14698537163) (lf 14698537163)) (node (lf 62129856897071) (lf 855785093665898508) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1677910037) (lf 918834384642424843) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957927) (lf 981879285223211052) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 9150621008329054142554) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 8781415881189735350308) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1026937269984591883) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309471) (lf 9150449851752004452406) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913288357932668928030) (lf 134702523777060) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 9887652990688889487364) (lf 3228009) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637815433) (lf 7527109335172172431384) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172896167502018) (lf 1035930177333149754) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 6494019600652427411464) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403111059) (lf 918828891043889196) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8486322023603420708908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724033677) (lf 136352864649336) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161873) (lf 7010438369321756573716) (lf 7584161873) (lf 7584161873))) (node (node (lf 10404368998033136959498) (lf 100064014286859) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076626847213796245654) (lf 7084369478396991160372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 1035953267077333092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 936849888703545382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 119855223881739) (lf 15369281699) (lf 15369281699)) (node (lf 12953575601) (lf 9150539923744552026166) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 1103512761730449446) (lf 15101305041) (lf 15101305041))) (node (node (lf 253963) (lf 3424633) (lf 253963) (lf 253963)) (node (lf 11611234467) (lf 7822338305145354944536) (lf 11611234467) (lf 11611234467)) (node (lf 15503794375) (lf 8412670166292385923136) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 7674512144379207122956) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516071190675) (lf 94567329038380) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 8043645201829859950636) (lf 3557187619) (lf 3557187619)) (node (lf 7449862223) (lf 9150611993433217990732) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 828752501456273430) (lf 1859795) (lf 1859795))) (node (node (lf 10403094669) (lf 109964048785472) (lf 10403094669) (lf 10403094669)) (node (lf 16711622837) (lf 8412580087702768582708) (lf 16711622837) (lf 16711622837)) (node (lf 122059885166742) (lf 134702523547656) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326217) (lf 909828291610361904) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 1117018061242564708) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 100064014762038) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 134703463465030) (lf 1859747) (lf 1859747))) (node (node (lf 1433735) (lf 774702701744422923) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 8486484142194890063896) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 9150620994035402981440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040878251) (lf 7010501415318493364236) (lf 16040878251) (lf 16040878251))) (node (node (lf 1237015) (lf 981883680853491723) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 8043699245025388494892) (lf 169328347742228) (lf 169328347742228)) (node (lf 12396716465226540220432) (lf 9150611997831264501844) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040055) (lf 7674638252865355120666) (lf 2040055) (lf 2040055))) (node (node (lf 6375858207) (lf 112163608911948) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 8486457135990288580660) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 1103486371706159116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277077) (lf 1071984267011932264) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3260711) (lf 155655) (lf 155655)) (node (lf 1843393) (lf 1035940071326973963) (lf 1843393) (lf 1843393)) (node (lf 69823350956063) (lf 98964503134260) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 1103472078725873686) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490135177) (lf 3490139) (lf 13490135177) (lf 13490135177)) (node (lf 15637815463) (lf 7822194189957278826520) (lf 15637815463) (lf 15637815463)) (node (lf 125907840311491) (lf 954865383100809274) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1103512766159634536) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1450129) (lf 83571944325144) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 8264952087519248678956) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921925) (lf 123158725001312) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143398363182) (lf 936849886958714892) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84122774184073) (lf 981884780365135883) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 1008900882987483180) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 8486529217773582450784) (lf 1745107) (lf 1745107)) (node (lf 140753864720572) (lf 909828290805055524) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 116557293158484) (lf 15235080355) (lf 15235080355)) (node (lf 864796144299262110) (lf 1026930678417883190) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321423) (lf 1103496268921569316) (lf 15101321423) (lf 15101321423))) (node (node (lf 11611021453) (lf 3260783) (lf 11611021453) (lf 11611021453)) (node (lf 1044931881714614408) (lf 8043645190834743672856) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 918844288031883328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 1044936277747367944) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 954857684640038923) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 900822191598682156) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 990904631520952460) (lf 9150539935839179931724) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931))) (node (node (lf 12550660251) (lf 954865384912748602) (lf 12550660251) (lf 12550660251)) (node (lf 12416639157) (lf 819754095744565300) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 1117019159479058534) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293443) (lf 7305766428382346068006) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 123154362925152) (lf 12148121765) (lf 12148121765)) (node (lf 12953559217) (lf 981884781841825846) (lf 12953559217) (lf 12953559217)) (node (lf 6913040483) (lf 1103490771766001706) (lf 6913040483) (lf 6913040483))) (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 6862972516324592599178) (lf 8486421091800106762264) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486430125394151096454) (lf 954868682575216704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 6272568601973985820684) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117110136283283) (lf 94566456066059) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 864785693971841068) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 112158642667596) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 936849887629803542) (lf 2040053) (lf 2040053))) (node (node (lf 1548437) (lf 954868679756480523) (lf 1548437) (lf 1548437)) (node (lf 16711622809) (lf 1008916279774150708) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568218308758) (lf 1103492968507588616) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260685) (lf 1071957878195994672) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 126451354222603) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624729795) (lf 7822284280641524072506) (lf 13624729795) (lf 13624729795)) (node (lf 7047258149) (lf 134705745166440) (lf 7047258149) (lf 7047258149))) (node (node (lf 1695919) (lf 837753102903230488) (lf 1695919) (lf 1695919)) (node (lf 846773498580123812) (lf 1008889886931681304) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1044949476249731208) (lf 954875284611039308) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15973761194) (lf 828753600296828940) (lf 15973761194) (lf 15973761194))) (node (node (lf 10256524826167014998022) (lf 1026919680415924276) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916265447573) (lf 9150503889449974857772) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085573321) (lf 1035944470984310868) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023607) (lf 7674701303260138422298) (lf 2023607) (lf 2023607))) (node (node (lf 1826975) (lf 125357748445284) (lf 1826975) (lf 1826975)) (node (lf 846779546229620890) (lf 8412697181293080428596) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350219) (lf 1103496267310956556) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 8781587038866296668234) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 548875) (lf 548875)) (node (lf 1008911880251703440) (lf 1117004865827602443) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 96111964126363120197550110) (lf 8412553067204515938358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810637) (lf 1103496267982045206) (lf 1810637) (lf 1810637))) (node (node (lf 221195) (lf 3277151) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 774702706307989528) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 981886980865081402) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 7453115184498247565320) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1543675923) (lf 83571944439832) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 810742499382820908) (lf 11745452199) (lf 11745452199)) (node (lf 5167996941) (lf 125357748256868) (lf 5167996941) (lf 5167996941)) (node (lf 16040911023) (lf 7453340366678639755276) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876937) (lf 1026920777309929483) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841239) (lf 1026915281496997932) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794259) (lf 1035951067114553440) (lf 1794259) (lf 1794259)) (node (lf 1720444884563509310) (lf 1071957877390688292) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 116557293273172) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 7822338321638029361206) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1103478676869480486) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 13758472325) (lf 3482023) (lf 13758472325) (lf 13758472325)) (node (lf 1400875) (lf 954873082366558232) (lf 1400875) (lf 1400875)) (node (lf 12027736546106338197510) (lf 109964048597056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 6124985642184786214924) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46732801122323) (lf 1008900880973791243) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 8264979109117012951084) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 9150566957436944203852) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 936849887495585812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14698373275) (lf 1026922976333217803) (lf 14698373275) (lf 14698373275)) (node (lf 106115288719513) (lf 8264979113515059462196) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967005383) (lf 1103458883646619656) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 7010555475006696325162) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 123154363039840) (lf 15369412773) (lf 15369412773)) (node (lf 17248559281) (lf 8486529194683838267446) (lf 17248559281) (lf 17248559281)) (node (lf 15504023779) (lf 1103489672657010736) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 3288703019) (lf 8043735262827291246616) (lf 3288703019) (lf 3288703019)) (node (lf 128107132035271) (lf 8412724209487914467392) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016103) (lf 6493947545257412608012) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516071190661) (lf 864790088797028363) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 954873083708735532) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 981901274516242516) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 828752501724708890) (lf 2023543) (lf 2023543))) (node (node (lf 14832279693) (lf 1026926277217255488) (lf 14832279693) (lf 14832279693)) (node (lf 1414164371814629418) (lf 1117002670831239220) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120967193) (lf 1103512759717183496) (lf 8120967193) (lf 8120967193)) (node (lf 3211535) (lf 1071961177267748926) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 136347495825415) (lf 15503515811) (lf 15503515811)) (node (lf 15235375299) (lf 954873084648259642) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 1103512763341062206) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 3288473613) (lf 918817895927611416) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580074636) (lf 9150611964845915668504) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175256455500821782538) (lf 1117004871196672076) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 925797) (lf 7010528436916257636364) (lf 925797) (lf 925797))) (node (node (lf 10268893331) (lf 98965375549492) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 8412670155297269645356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085524113) (lf 8412724223781565628506) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 6272640672762163413028) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819095703) (lf 13422878832) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 8486511179185817124916) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1103472078591655956) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1008922871206674439) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405471) (lf 7527136373262611120182) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701903) (lf 1103509462390210586) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1269899) (lf 3514795) (lf 1269899) (lf 1269899)) (node (lf 15637880997) (lf 8412526029114077249560) (lf 15637880997) (lf 15637880997)) (node (lf 125908377247941) (lf 1026922977138868282) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 7010438362724686807048) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10134659219) (lf 837764092583575563) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 7527091331768779194412) (lf 16040452263) (lf 16040452263)) (node (lf 5167947789) (lf 1117019164847833190) (lf 5167947789) (lf 5167947789)) (node (lf 7584210993) (lf 8191264172823892541452) (lf 7584210993) (lf 7584210993))) (node (node (lf 828746454143238280) (lf 100063074762763) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322647) (lf 1116987273641852972) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569875) (lf 123153758945376) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 855785095410728998) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1026940571136852058) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421873) (lf 8043735279319965663286) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212113) (lf 1103490771497566246) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 139275) (lf 3539315) (lf 139275) (lf 139275)) (node (lf 10994520702000933650442) (lf 1035937875659374616) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113812943986883) (lf 8265060184905422045248) (lf 113812943986883) (lf 113812943986883)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841))) (node (node (lf 10182981044251920580612) (lf 1035922479140667403) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864788446912544912) (lf 837764097147093036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989323) (lf 9150593979034708475980) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 8781505944386189901844) (lf 2007219) (lf 2007219))) (node (node (lf 1269909) (lf 1116994971229945914) (lf 1269909) (lf 1269909)) (node (lf 136901614297241) (lf 837768495193604148) (lf 136901614297241) (lf 136901614297241)) (node (lf 14966907031) (lf 1103472077786349576) (lf 14966907031) (lf 14966907031)) (node (lf 3211529) (lf 855785095679164458) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 125351842578443) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 1035927977370370102) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 1103509463866605616) (lf 1892579) (lf 1892579))) (node (node (lf 1302667) (lf 3506559) (lf 1302667) (lf 1302667)) (node (lf 3288703013) (lf 9150539907251877609496) (lf 3288703013) (lf 3288703013)) (node (lf 114912455598217) (lf 1026926275673751616) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 8191048000041778364428) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295408773) (lf 918833285130780683) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 109962706419756) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 9150593983432754987092) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 6494019610548032061466) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112411) (lf 105560632983563) (lf 4228112411) (lf 4228112411)) (node (lf 11584834533905444192282) (lf 918833287546896436) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 189124053827608) (lf 1103473177566429196) (lf 189124053827608) (lf 189124053827608)) (node (lf 3326223) (lf 1071965575314260038) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9739988966106397196292) (lf 3391829) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 9060728944) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953868503918561476612) (lf 109963646058554) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099005867797004452) (lf 1103492972668338246) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5436219409) (lf 981868290979348504) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 1116976278525575192) (lf 4228259887) (lf 4228259887)) (node (lf 120410282221763) (lf 116561655234644) (lf 120410282221763) (lf 120410282221763)) (node (lf 827437) (lf 8560054939110678544396) (lf 827437) (lf 827437))) (node (node (lf 12282224791) (lf 837769590141796363) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 8412697176895033917484) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322190992) (lf 1026940569324912730) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521933496) (lf 7010528450110397169700) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1581215) (lf 13422805003) (lf 1581215) (lf 1581215)) (node (lf 1581245) (lf 8486529193584326639668) (lf 1581245) (lf 1581245)) (node (lf 999920078253801626) (lf 134702523645972) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293467))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 1843353) (lf 1026932871938015243) (lf 1843353) (lf 1843353)) (node (lf 35738356244535) (lf 9150620987438333214772) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 1103503964429336596) (lf 14832853197) (lf 14832853197))) (node (node (lf 10268778629) (lf 3359067) (lf 10268778629) (lf 10268778629)) (node (lf 15637733541) (lf 7084324427007554584600) (lf 15637733541) (lf 15637733541)) (node (lf 117111478853827) (lf 9150503897146556252218) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273482279) (lf 1103509466014089296) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1187977) (lf 1026904287253135384) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 7527082324569524437036) (lf 4228243495) (lf 4228243495)) (node (lf 14698504387) (lf 119860190117978) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574767) (lf 882806691430170636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677910025) (lf 954863185621057590) (lf 1677910025) (lf 1677910025)) (node (lf 101717107957911) (lf 8412724198492798189612) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704933443) (lf 1117012562409291866) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 7010555471708161441828) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597573) (lf 3326257) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1026937272601968724) (lf 15235063971) (lf 15235063971)) (node (lf 7084410014100092207262) (lf 918844287360794678) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913288357382577569822) (lf 1103489671851704356) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 9887797105876965343236) (lf 3342697) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637880969) (lf 8412553050711841521688) (lf 15637880969) (lf 15637880969)) (node (lf 7822338331541218279556) (lf 1116994970223247418) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 828759097586614280) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013723795) (lf 918828887084204043) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678124) (lf 819749697698054188) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 990906280989769924) (lf 8265096220299510841420) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584161841) (lf 7453178241490100633620) (lf 7584161841) (lf 7584161841))) (node (node (lf 10404369013426299748362) (lf 864793387331960843) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9076653869361651826838) (lf 7527091336166825705524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 1117018059967430756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 999900283486847014) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3326271) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 1026943867054456843) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744817) (lf 954863185017077814) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821457) (lf 1103478677137915946) (lf 17248821457) (lf 17248821457))) (node (node (lf 385035) (lf 3449251) (lf 385035) (lf 385035)) (node (lf 12550774955) (lf 8043699234030272217112) (lf 12550774955) (lf 12550774955)) (node (lf 13893165251) (lf 8486457142587358347328) (lf 13893165251) (lf 13893165251)) (node (lf 1621357445551800420) (lf 8191020978444014092300) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117108257235091) (lf 1116987274648551468) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 8265006130714777223212) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 1035940071998275660) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 828753600967917590) (lf 1859763) (lf 1859763))) (node (node (lf 14832328853) (lf 918839886160166976) (lf 14832328853) (lf 14832328853)) (node (lf 12953526425) (lf 864790092018352180) (lf 12953526425) (lf 12953526425)) (node (lf 135254830104726) (lf 1103486371437723656) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178765) (lf 936849889374634032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 125353386295396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713411) (lf 1116992771602710582) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 134703731900490) (lf 1876069) (lf 1876069))) (node (node (lf 1695879) (lf 774702708119928856) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 981868289167409176) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 1116998268758130752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040681643) (lf 7453223273088327909388) (lf 16040681643) (lf 16040681643))) (node (node (lf 30238650343447) (lf 981883684142137396) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740197) (lf 8412634126500250615852) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716473473078771728) (lf 1026937271729553492) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130743) (lf 891813891624452122) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302683) (lf 112163608428555) (lf 1302683) (lf 1302683)) (node (lf 855787295844221098) (lf 954862084565925940) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224209946) (lf 1103489670241091596) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326229) (lf 8560181067388035842110) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 548871) (lf 548871)) (node (lf 12953264273) (lf 112159246647372) (lf 12953264273) (lf 12953264273)) (node (lf 34638576148527) (lf 900822192269770806) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843421) (lf 1103478675795738646) (lf 1843421) (lf 1843421))) (node (node (lf 7379382255801213173892) (lf 3539291) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508041) (lf 8043555118842196099096) (lf 12416508041) (lf 12416508041)) (node (lf 125908377182403) (lf 9150539925943575281722) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 5460866824533992112136) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1712273) (lf 83570400100363) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 8412526040109193527340) (lf 11879702695) (lf 11879702695)) (node (lf 5436448843) (lf 1117015866312949856) (lf 5436448843) (lf 5436448843)) (node (lf 13503584177088541343790) (lf 999900281742016524) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 101715094462613) (lf 1008906378532012043) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 8486529189186280128556) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698586323) (lf 1026943867859796064) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 936849888569327652) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 116555749425163) (lf 12013887651) (lf 12013887651)) (node (lf 864796144030826654) (lf 109963377508406) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 1103509463061299236) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758505101) (lf 3285391) (lf 13758505101) (lf 13758505101)) (node (lf 1044936279761125512) (lf 8412580072309605793816) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412670172896167501956) (lf 954873085050912832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7748434236364146507923) (lf 954857688331354156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 7527109346167288709164) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989720716) (lf 954875279644983372) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974899) (lf 7010510426915794632724) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 981886979388424203) (lf 14698143899) (lf 14698143899)) (node (lf 101717107974297) (lf 819754096684089396) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 126452293828710) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 8560145025396877279270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 123152819290123) (lf 11611185285) (lf 11611185285)) (node (lf 12953526449) (lf 8412724203990356328502) (lf 12953526449) (lf 12953526449)) (node (lf 6778806339) (lf 1103496269324222506) (lf 6778806339) (lf 6778806339))) (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 918817894384107544) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 8265123235300205346880) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608659657) (lf 7453160222693544607756) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268876933) (lf 819754097288069172) (lf 10268876933) (lf 10268876933)) (node (lf 12148170899) (lf 9150449846254446313516) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 1117004866230616140) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 1044936278686892054) (lf 2007269) (lf 2007269))) (node (node (lf 1810581) (lf 954868683447631936) (lf 1810581) (lf 1810581)) (node (lf 9150449853405433594008) (lf 1026930678283665460) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8120967253) (lf 1103496267042521096) (lf 8120967253) (lf 8120967253)) (node (lf 3293453) (lf 909831590682116158) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1117019160485757030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161600707) (lf 8412580091001303466042) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 134706147819630) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7600842271574581133446) (lf 864774700399067160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 1008889887871205400) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 1008918480139583564) (lf 1663051) (lf 1663051)) (node (lf 15973564586) (lf 7453232280287582666764) (lf 15973564586) (lf 15973564586))) (node (node (lf 10256632912558071889926) (lf 1035926877187244043) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 918828890439909420) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 1117009263874408532) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 7674755346455666966554) (lf 2039929) (lf 2039929))) (node (node (lf 10671579287) (lf 125357748478052) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 981883682330198068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733373595) (lf 1103509461450686476) (lf 121510733373595) (lf 121510733373595)) (lf 3277079)))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1117004867103031372) (lf 1335331) (lf 1335331)) (node (lf 96114251522628260181950494) (lf 837769593765707830) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 1103509462121775126) (lf 1826911) (lf 1826911))) (node (node (lf 352267) (lf 3318163) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 9150359763266782461976) (lf 11879620745) (lf 11879620745)) (node (lf 125908377215173) (lf 8412724206189379584058) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 828743704423596040) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 810742494416699403) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 6863008545114027376684) (lf 12819226795) (lf 12819226795)) (node (lf 5436448837) (lf 1117018065336205412) (lf 5436448837) (lf 5436448837)) (node (lf 131407076245678) (lf 7453367388276404027404) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12416393365) (lf 1026920779927552054) (lf 12416393365) (lf 12416393365)) (node (lf 100617327796375) (lf 1035922479812231212) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 9150621011627589025888) (lf 1728707) (lf 1728707)) (node (lf 1720444884026638398) (lf 6494019617145101828134) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 116556688949259) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926223028272) (lf 8043699250522946633782) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 134702523793446) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 981894680130830360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1468229558381068294) (lf 1117002671636545600) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 9076843046387410583718) (lf 6272559594774731063308) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 29138736029701) (lf 1008900883859898412) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879686289) (lf 8412553061706957799468) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 981896877409255500) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 1044936278552674324) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 1035930175722176523) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 8412553066105004310580) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005335) (lf 1103463281693196296) (lf 14967005335) (lf 14967005335)) (node (lf 3547567) (lf 7305703380186586021930) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 1035953267681312868) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 1026920778115612726) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876195) (lf 1103490772168654896) (lf 1876195) (lf 1876195))) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 8412670144302153367576) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 1008911877164236864) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 828747003226963980) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235077) (lf 109963243479092) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 1008916279237279788) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 8412724220483030745172) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 7453223280784909303834) (lf 8523817079) (lf 8523817079))) (node (node (lf 990895282450497676) (lf 1026926274868150283) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1414164371814629402) (lf 109963243405364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 189124053827668) (lf 1103463281961631756) (lf 189124053827668) (lf 189124053827668)) (node (lf 3244303) (lf 909834889216999492) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 136348502524016) (lf 12282355879) (lf 12282355879)) (node (lf 8338874188302428700867) (lf 1008916280176803898) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 1103490773510832196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957261) (lf 954846692946640920) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 1026904286380720152) (lf 1433647) (lf 1433647)) (node (lf 12175256455500754599946) (lf 112163608838220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 925773) (lf 7231889365801174908940) (lf 925773) (lf 925773))) (node (node (lf 10671562903) (lf 1116991672695062580) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 954857686519414828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322191048) (lf 8486511200076538052698) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 828753601907441700) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14966579351) (lf 13422911600) (lf 14966579351) (lf 14966579351)) (node (lf 1548475) (lf 1008905280094470196) (lf 1548475) (lf 1548475)) (node (lf 120410684874907) (lf 1103473178103300116) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 1008922874092453972) (lf 3422871587) (lf 3422871587)) (node (lf 106115691372719) (lf 7822284278442500816950) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701855) (lf 1103473179177041956) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1400971) (lf 3391845) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 810731503327019032) (lf 15637717129) (lf 15637717129)) (node (lf 117111747289221) (lf 9150611983537613340730) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 828747002958528520) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403094675) (lf 864785690750451723) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 7822239236948668891180) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 126457259999334) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913489) (lf 8560199054298754662412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 1116992772206690358) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 94566456623148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1117015861346893920) (lf 1744981) (lf 1744981)) (node (lf 141303889002688) (lf 882806693175001126) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 1035947767908483083) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575613) (lf 8412670160794827784246) (lf 12953575613) (lf 12953575613)) (node (lf 141302345490641) (lf 1103492970520854566) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 109961364242456) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512067) (lf 918839884616663104) (lf 13490512067) (lf 13490512067)) (node (lf 62129454243941) (lf 7231790286609372577804) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83418980840614172431630340) (lf 94565516541959) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 900825490133614636) (lf 1466419) (lf 1466419)) (node (lf 7449731147) (lf 1008918475173527628) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7674755343157132083220) (lf 2023651) (lf 2023651))) (node (node (lf 1269901) (lf 1116994971498381370) (lf 1269901) (lf 1269901)) (node (lf 12953526453) (lf 900825490670485556) (lf 12953526453) (lf 12953526453)) (node (lf 16577716375) (lf 1103473177297993736) (lf 16577716375) (lf 16577716375)) (node (lf 3227913) (lf 999900283755282474) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 125353654616164) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033746499) (lf 9150620988537844842550) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1103512762401538096) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433739) (lf 3539327) (lf 1433739) (lf 1433739)) (node (lf 3020201997) (lf 954846692342661144) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 9150611986836148224064) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 8781343810401557757964) (lf 16712016073) (lf 16712016073))) (node (node (lf 14295670933) (lf 918833289358835764) (lf 14295670933) (lf 14295670933)) (node (lf 29140480991253) (lf 1117002670294368300) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412365) (lf 1008922873220038740) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 7010528444612839030810) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375596059) (lf 1116998269764829248) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559979) (lf 9150503893848021368884) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 1103475376589717516) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 936859785516154954) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3424597) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 8456634379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 8043699252721969889338) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003056068993060733092) (lf 1103509465343000646) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9731940489) (lf 1008889885857349643) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 83571340345368) (lf 7449485359) (lf 7449485359)) (node (lf 13758980291) (lf 1117009269243183188) (lf 13758980291) (lf 13758980291)) (node (lf 630829) (lf 8781415867995595816972) (lf 630829) (lf 630829))) (node (node (lf 6715326495144419672198) (lf 864791188308672523) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 8486484153190006341676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322158224) (lf 9150612001129799385178) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410180968632) (lf 7305676355290286866468) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1843359) (lf 954875276826345483) (lf 1843359) (lf 1843359)) (node (lf 12685058221) (lf 1026919678603984948) (lf 12685058221) (lf 12685058221)) (node (lf 990912328639266970) (lf 1103486372243030036) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326235))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (node (lf 1581201) (lf 1026932874555457612) (lf 1581201) (lf 1581201)) (node (lf 69823350956091) (lf 1035926878798266420) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810651) (lf 1103509461987557396) (lf 1810651) (lf 1810651))) (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 12416589991) (lf 900814493674995736) (lf 12416589991) (lf 12416589991)) (node (lf 125907571876035) (lf 8265096210403906191418) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 1103512764549021776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879456905) (lf 1035911486239457304) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 7822230229749414133804) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 119860190232666) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291535) (lf 891813890684928012) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1677893641) (lf 954863182198259723) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091751) (lf 1008900882047959084) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933395) (lf 119855224062042) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 855785095276511268) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1138823) (lf 3375413) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 1035944471588290644) (lf 11476983971) (lf 11476983971)) (node (lf 864796144299327662) (lf 954873084379824182) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321435) (lf 1103490771363348516) (lf 15101321435) (lf 15101321435))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 837753101091291160) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 102263038017594) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 855785093397463048) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161207443) (lf 918828891312324652) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 819749698637578284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 936861435992506508) (lf 8412670172889455689804) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7583965233) (lf 828752501322055700) (lf 7583965233) (lf 7583965233))) (node (node (lf 85232590957989897410068490) (lf 918836583665713163) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 7822239241346715402292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 125352782200932) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 1044936279760633894) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 1035951068658057312) (lf 125905692565667) (lf 125905692565667)) (node (lf 17248559295) (lf 8265123229802647207990) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564942032) (lf 134702523826218) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 647179) (lf 3473785) (lf 647179) (lf 647179)) (node (lf 12550791339) (lf 8265060162915189489688) (lf 12550791339) (lf 12550791339)) (node (lf 15503777987) (lf 954868681635692608) (lf 15503777987) (lf 15503777987)) (node (lf 1621361844068098150) (lf 8559955859918876213260) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 12147925139) (lf 1116987273641295883) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 8412580083304722071596) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 9150621000632472748108) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 6494019608349008805910) (lf 1728691) (lf 1728691))) (node (node (lf 12684845197) (lf 918839882200645643) (lf 12684845197) (lf 12684845197)) (node (lf 16711688377) (lf 864790092957876276) (lf 16711688377) (lf 16711688377)) (node (lf 135254024700054) (lf 1103489669972656136) (lf 135254024700054) (lf 135254024700054)) (node (lf 3195149) (lf 999900284157935664) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 125352782102539) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 900825491073138746) (lf 14161584323) (lf 14161584323)) (node (lf 6778806309) (lf 134704134553680) (lf 6778806309) (lf 6778806309))) (node (node (lf 1433759) (lf 810731504870522904) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 8412724187497681911832) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 105561572900928) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15235375275) (lf 8781388846397831544844) (lf 15235375275) (lf 15235375275))) (node (node (lf 30238650327059) (lf 1026919680147488820) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740181) (lf 8486421102795223040044) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858317001) (lf 1035944470044786772) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023655) (lf 909828290133966874) (lf 2023655) (lf 2023655))) (node (node (lf 1302679) (lf 116561655423060) (lf 1302679) (lf 1302679)) (node (lf 855787295844221082) (lf 9150539922645040398388) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558295504352788506) (lf 1103490769752735756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 8781541996272953114686) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 15100747921) (lf 112157702848523) (lf 15100747921) (lf 15100747921)) (node (lf 69823216705591) (lf 7527109351664846848054) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 134702523662358) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3162463) (lf 1138699) (lf 1138699)) (node (lf 15637880999) (lf 8264916047727113371672) (lf 15637880999) (lf 15637880999)) (node (lf 117111747322053) (lf 954865384040333370) (lf 117111747322053) (lf 117111747322053)) (node (lf 65428391780423) (lf 6272523563778688778248) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14027202705) (lf 1116976279532273688) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 810742498443296812) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921869) (lf 123158725116000) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 1044936278015803404) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893321) (lf 1008906381418037302) (lf 10268893321) (lf 10268893321)) (node (lf 135802102669463) (lf 1026915280557473836) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916739) (lf 9150612004428334268512) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 999900283352629284) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 1117009264881107028) (lf 15235113123) (lf 15235113123)) (node (lf 860289795624386718) (lf 1117002670965456950) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070927) (lf 1103512761596231716) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936280432230536) (lf 864774698855563288) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 1008916280579457088) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 5682263784414951669772) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1220629) (lf 981879282806915083) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 7822257251347178405932) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 8412697194487219961932) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7453250299084138692628) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 981886982677020730) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297269) (lf 7084387492795500675124) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002017000365523092) (lf 1117019159881777254) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 8781505954281794551846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 1117015861950873696) (lf 15369347237) (lf 15369347237)) (node (lf 141300197695665) (lf 1008906379606097974) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 1103509463463952426) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 9150503878454858579992) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 8412697187890150195264) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257893) (lf 6051225687487578062860) (lf 15638257893) (lf 15638257893))) (node (node (lf 12147957909) (lf 819754091852234763) (lf 12147957909) (lf 12147957909)) (node (lf 12550856883) (lf 864785694911365164) (lf 12550856883) (lf 12550856883)) (node (lf 14966972619) (lf 8412697198885266473044) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 6272631660065350516762) (lf 2007253) (lf 2007253))) (node (node (lf 1548429) (lf 981890277923356683) (lf 1548429) (lf 1548429)) (node (lf 1531963) (lf 1035937877538422836) (lf 1531963) (lf 1531963)) (node (lf 6510256153) (lf 1103503963624030216) (lf 6510256153) (lf 6510256153)) (node (lf 3326221) (lf 936853188446388286) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 1117019159478976523) (lf 11745419427) (lf 11745419427)) (node (lf 15235342531) (lf 864793390553235514) (lf 15235342531) (lf 15235342531)) (node (lf 6778560549) (lf 1103489673596534846) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187857) (lf 109961364430872) (lf 1187857) (lf 1187857)) (node (lf 846773498580123788) (lf 8486529178191163850776) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 99739700883462732043010058) (lf 1026932878649098316) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15168258218) (lf 6494019602851450667020) (lf 15168258218) (lf 15168258218))) (node (node (lf 10256632915856673923078) (lf 98965107114036) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9002857885867424759972) (lf 8043735273822407524396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 116556689178708) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161192) (lf 8560226083593100328986) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12819095707) (lf 126457260073062) (lf 12819095707) (lf 12819095707)) (node (lf 12953559227) (lf 9150566944242804670516) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 1103512759985618956) (lf 122610245066955) (lf 122610245066955)) (lf 3293463)))) (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 112158642372619) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405495) (lf 9150422830154240180278) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034767) (lf 1103512760656707606) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 614411) (lf 3342687) (lf 614411) (lf 614411)) (node (lf 15637815461) (lf 774702707247513624) (lf 15637815461) (lf 15637815461)) (node (lf 117111478853765) (lf 1008908578629353530) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 7010429355525432049672) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5570207763) (lf 819749699241558060) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 7084369473998944649260) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 125357748371556) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211049) (lf 7453376395475658784780) (lf 7584211049) (lf 7584211049))) (node (node (lf 101715094446217) (lf 1035927978913873974) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 9150620983040286703660) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 1035951068054077536) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 828755801064947750) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 116557561708628) (lf 55528894341157) (lf 55528894341157)) (node (lf 21475369022) (lf 918834387058524214) (lf 21475369022) (lf 21475369022)) (node (lf 6510338129) (lf 1103486373450989606) (lf 6510338129) (lf 6510338129))) (node (node (lf 13758734477) (lf 3391859) (lf 13758734477) (lf 13758734477)) (node (lf 10994466657705893576714) (lf 1008916277895102488) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1468229558850871302) (lf 109964048711744) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 9076870068535266164902) (lf 6493920523659648335884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 1026915279751708683) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766673) (lf 8486340038001930223660) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 8412724216084984234060) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 8191210134026410508308) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 102263641997370) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 8486340042399976734772) (lf 12416639129) (lf 12416639129)) (node (lf 14161600663) (lf 1103464381204840456) (lf 14161600663) (lf 14161600663)) (node (lf 3383707) (lf 7453277332776530870314) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 1035953265466703883) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 9150611981338590085174) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1103492971191943216) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 8486457120597125791768) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147913) (lf 1008911878103760960) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 7010456379322219577356) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136316053) (lf 109963243511860) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 1026930677746794540) (lf 12550824083) (lf 12550824083)) (node (lf 16040845519) (lf 8486511196778003169364) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 6272640667264605274138) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 1035933474257109003) (lf 1302559) (lf 1302559)) (node (lf 1414164371814563866) (lf 8043699249423435006004) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 189122443116568) (lf 1103464381473275916) (lf 189122443116568) (lf 189122443116568)) (node (lf 3260687) (lf 936856486981271620) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3293521) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 136347495825419) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1026930678686318650) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1103509465208782916) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473609) (lf 981868287690473479) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 1035911484695953432) (lf 3288719403) (lf 3288719403)) (node (lf 120410416455883) (lf 1008922878186094676) (lf 120410416455883) (lf 120410416455883)) (node (lf 925741) (lf 7305676342096147333132) (lf 925741) (lf 925741))) (node (node (lf 12282175639) (lf 98964502642699) (lf 12282175639) (lf 12282175639)) (node (lf 9002857885867424645268) (lf 9150539918246993887276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8265082710607389065360) (lf 1008926170815397978) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445854497302812360888) (lf 6494019616045590200356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966841503) (lf 136352864723064) (lf 14966841503) (lf 14966841503)) (node (lf 12953559221) (lf 9150593965840568942644) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253867210) (lf 1103475377126588436) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244315)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1026937269984591879) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372703) (lf 8412580088802280210486) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357932669026382) (lf 1103475378200330276) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 1663115) (lf 3359079) (lf 1663115) (lf 1663115)) (node (lf 12416589961) (lf 8043600154838469885976) (lf 12416589961) (lf 12416589961)) (node (lf 125907840311429) (lf 1026922978078392378) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 6272631650169745866760) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013707411) (lf 109962706608172) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 8043600165833586163756) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 136352864600176) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913457) (lf 8781559983183671934988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738740763) (lf 1116992772475125814) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 1116987274044571692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704933397) (lf 1035953266137808996) (lf 5704933397) (lf 5704933397)) (node (lf 3162371) (lf 891813892429758502) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3522875) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 119854284357643) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389105) (lf 8486457137089800208438) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 1103496269055787046) (lf 15101321425) (lf 15101321425))) (node (node (lf 385041) (lf 3375481) (lf 385041) (lf 385041)) (node (lf 11745468587) (lf 1117002668952191000) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520195) (lf 9150503900445091135552) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 7305577262904345001996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182981059645083369476) (lf 94567060602924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691421747) (lf 7527136367765052981292) (lf 3691421747) (lf 3691421747)) (node (lf 6375989319) (lf 8486529206778466173004) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 6272586621870053474326) (lf 2023635) (lf 2023635))) (node (node (lf 1548443) (lf 102263642112058) (lf 1548443) (lf 1548443)) (node (lf 106115288703129) (lf 7822284277342989189172) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577519767) (lf 1103475376321282056) (lf 16577519767) (lf 16577519767)) (node (lf 3260681) (lf 855785096081817648) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1117018060974129252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570617411) (lf 1035927978309894198) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 134702926594110) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695883) (lf 126452897726475) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 8265123213309972791320) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 1026926276613275712) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 6272631652368769122316) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136283269) (lf 954862086109429812) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856932) (lf 109962706534444) (lf 169328347856932) (lf 169328347856932)) (node (lf 62128917192781) (lf 8486529211176512684116) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112407) (lf 1116998270033264704) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 8043735278220454035508) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1103478675124649996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 1044946176573243466) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188959098322862084) (lf 3178841) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637157) (lf 136348502573176) (lf 11879637157) (lf 11879637157)) (node (lf 11953940565910645915652) (lf 8265060181606887161914) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099004218327990436) (lf 1103512763877933126) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187981) (lf 1008889888743620632) (lf 1187981) (lf 1187981)) (node (lf 3154468903) (lf 1116976278928293912) (lf 3154468903) (lf 3154468903)) (node (lf 14698520779) (lf 116561655349332) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 828759097855049740) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 109963377696822) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 981879284283686956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008921229187940496) (lf 1026940570264436826) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105589) (lf 7453250307880231714852) (lf 2105589) (lf 2105589))) (node (node (lf 15100797081) (lf 981896874993221643) (lf 15100797081) (lf 15100797081)) (node (lf 1548469) (lf 9150611980239078457396) (lf 1548469) (lf 1548469)) (node (lf 999919527894007962) (lf 1103489670777962516) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p38262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79c1c5817ca2a7079c0765151807212aa8a7c4c30b8d402602c90088faf432c133c06d04cd033e3eb80cea29b043c2a380eca297043c8a4c54901d9451e19880ec8fc722b43f151458e42158a8a1c0952175450614383a0a27f21743dc513d88ba13d289dc2ff212944e642f886b919a21aa430c09d061603b23e8c069019e1f4446587b900fe001c46746258f1a18923eac0cf0fa21f5446588bd0f72218403e8009096144d606787d10faa232c45e87b910c244d4258513780ea0c340765135801201fa899c23b0de60c9a898c37b214544be1bd90baa25b02dc296512b807e029a894c6350c45449e07b85390f4d44962988069218d12ce03484b2a24721c42b147db8fb6033a890c78d0829447e06787d111961ee403f511da1ca21d23d3c0690f4d425e3e880ce919f425c13348b7919e22dc399407b80d201ea209c3d10825446e872881e810701a4041407b808601ea88cc06921214316034804500f9428e03490c5112a20341328015000e428a862c0690f821fbc8624843915a210a88bc7eb0fed445644a881690b322f442c511384420bba888c11b21d1219e4238866a16f42dc06747d38fa6033a856c3d1019e42b40d05015819e159480a87d0a21f01a407880a300fa443687287c8a21704640b442b587a20ad2884c30f0855441e04a82b4a20b101c21a510391aa20e64678838a20321e442387ce8f9b205c44a87cca1ff230c42647ab912a1eaa87ec7550edd43ee46a8887919e221a461c8c511851f663ec80ce90f7233c43d50f986820d8241bc4350f6f1edc41b50f784fe0e7a87ac34106bd43ce0f7842ea1e30d1420783d491a3234c46890848fbf1f7c46687baa1df0d041ea883711a622fc3b750ed8a9603b2875c5570c6543a603981f3071205f2870c34121c120464658810a1cf22f440450e5917a1ef285dc06b019e42ec0b850e390360ca2870c35f20ca0f5286fc8d3106d4376074842ea1b70d7c86cd0810edd435e40990c1064d40fe02a903e9053420c3b747b18f6208cc414835e8f8f23343e35093a1260c9a864c09500da086c86482b721ab201c869c8cd1025434603690c8a16f1f4446587c4900b03cc16c83268f5b014c02a81d48f43201440687a10f5a1ee443290b6a19f1f5406747a7819e1f443ea87a10f4e1ee443090b7a16e01fa866c8bd10c1432e406889510c9432610d8266a18f117425c50c580f600140b450c381460c8c3e390c1919a207285fc09f217b151407650b9a172033a3f5c8bd0fd542ee3f588bd0fa942e63eb903902d1208e3d68822a16f002425947e791961f9a854c06b2151424603d80cf21221ee23fcc8ad0ff1427e84f8804a16b07640b450b386320e8a858c8cb10091fd646687f490bb232c42e50af819e42b63fa88cd0fa542ae221842aa1530464853c0cf0faa1e9c3f5816aa14b046c0be47ed8fda22b440550a382d201ec850c7e7213f232c3dc509d919a1f7a84dc4d50b8142663d6880ca12f203406787ad0fb106e604d81b8a12b086c13241b9824606e2849c0cf1036424646587d0a11f035406b842ea11b094c8274ff7813606e2214c7551fed109e21480e7084d422e074842a906b1d3c247860f0b511ed63da8834a0cb419441b50898e9e1de2115c22904561d22843c177074542163aa8792a0b3416441b508386c24206460907f919e20a283dc75120f51ece46187b3109a10d283ec31f086941ee1a38370a0f304bc1b050778eca1d2c3cc83b50ef141d63988360a0e740bc01d47b78f6e2122837c74b0b1641ba838c75d0f2541be0ae85aaa0db10dc1bf906b909220be469882ea0d31d3c2c5861102a216aa415c82b086e1ecc426506791a241964698826a0c70cfc1b05061811613a282fc74f0692055c1b8505d8c0a1e2a45cc8b90e6521f6462887c907b222c44d883c910b234c442505b910a416646988bea0af2314415505587f61e2a2bfc315059515d62ba80d90afd19e63a68678a0a7008401b84a48447088c11083eaa0a316ec2d9812ca02f14cc39490168b9311ac2e4504f8ea20ef41fb836ea097412c826d04d0d7a1b0c6a3504d9a921afc6a2504b9a8635043608d3e9903320464286c319051df63cb877c8003001c00082f904ce41261939047900a232c40d504587e60faa821c3f90f15410603b8767099540fe03881050326023281ec009000a000429984b102d640ee4319039915a1fb281bc4cb0d321a743a4503587e20d241b7503383d618ca818c0df01ca00ea817c223044a1d22816c7630ee940ae2ab80eca053182c29450278e7a1d0c2e250178012000425890170ac540963cc877ca0471d843bd50218c3218e2447c8cb111d407e305852ca03b18fc80dc5490af94066085833aa02f217480ac8cb10e1404e18887148b93027c2a685068b87172439f85c28c7b1914321878a8c7718f431d878aa02317142e18767201d401e04f8465200d403e2a38077099a118c265500d83d618fc2a48632a01701c42a384d509954026038810909b60232803c51d0a8a141a802c5950b2e1d1c39c836f04930974124803aa007184c800c4010f153ffe309878a9ffb089c165489d919e22727fdc7470e7e0edc13c83a29ff31aac7f645738ad615cc0764ff78ede1e4445f8ff591a623427f9c58f0b2200ea7f8c72d06bd3fbe1a2840507a53fb6113831304f9) (ReplayFast.packedGroup 6 0x28a2924c403086d491e50592458dea29aa921c2c50dd549063798a6aa47f195433d523d858a0f921ecc34107b148ee1998454a47305742d543db868a103c1ed52378b06179a879c31507c243ca91ac06d10ca433484c90cf0022099a919c0970a7a226a918c09901fe03b2917c6050bf948b63e3885ea4571174914c4b9244f44fc03f514983d604348a448bd80d622f481d8170a44b1f9c3e25223808a488607b807ea43f196c374521da27e01f290dcf1f0d223c5a90cc12322b9485e31785930bed485638e86870e15484e0c6817ca423077c1bd8168a41f164c30086270bed435e167821921ad48363dc807ea417079c2218212a41307a41095207839e1e2a902c04300fd45863319160a4071a843538748a40318443c551ff88de11b43a451fd90ce12c2856c095060242b28fdc3ff06dd47e684f8266a2170dec88587ed04c9112e229844b0f1547de2a384caa3eb162c2d451f3a13e09928f8c73d0eed47be1a3836ea3db133c26551eb80e607cc07651e98c7e084a224c4490f15479e01f851723cb01f48f1d10d014947860fa817ca3bf0c4419d51dd887e10928edc6550cf14746215842d07ea47428a9c07322a54766078803f00f9475e18190cea3ab183c3c551d387a20c043f9881123a6005415d51d387a2076c0d051d1869e0faa8e7c40105e1473620d80eca3970c3c0fb914aa39307dc815510f84320adc887823aa38f1c548e2c65b0ddd470e2c58834a383211c407516583e601cc8b251bfa2ce12a28dec55722fd46ee1bc826aa3730e6c1c98748a36f0be4344871f0e1540ae18e902aa36b195437751b38fe6068a8d8c34107a546be28b80a4a35b0de421251ab8c1e16aa8d4c35f20fe212c21a51a782d61ea681c87a8a34b151c2bb50c781fe431a8d1c0d701aa10aa174c2e90f15468601c84a6a093412413351239136448a8cfc03504bd46760a382410075466e2d0813aa33307dc89e51978a12158a8cac16b222e068a8c9c8950e19464637786550cc6097a81bc0f705a240da8c7c21b2162204413282bb06f20f3c212518d879e06828c5d02f04bd462603f909f2275461e872807ea30b15548c1c4630995453607b914ca3031d443a583cca2ff0c7438a517d83e645ee08d817ca2f31bcc5485177863a45d62aa80eca1af0bdc86b82b6a2e70c74215517188c6133c254516f879e10c4212473386fa1ed4399516d88c612a28b5c2d3064d45a64288436a2cf11a42338748a2ab077444d514d8e4214dc2b1513d863a10b2895c6410f15449e4178826a21f200440a502d81e6012416c902ca1df04342bb50cb81e60be4024821705b2099440390c98f8e028a863c63d0af90e963b5839e873b0e743a083a4a18709ac84bd0cb097140de01f80a2a05b024486148cf80da233a80bc75921dd234e03b9036919b025c89347a180de1e8220ac06d08290ad604a82b4919703e42b048c5812e44f2312c5430c4922f629d90c69177024488748b981f6405a45ac077229912ce29984b29167024489548b185fe432203fc06900fd0206034808080fb01a403e41a181260682132c06d04c9029e04880a6856f025415b41a38126068a0d3c093034d12d603784b48147024405144f1812e13c2258c06f096112e603784b8896f01bc25b426980da09a2136c06d04d909ae036826a82e301ac0b8416b80d605aa0b6c06b02d905be035816e82d301ac0b444ef812e13ba279c09709e5029604880a48153024405442bb812a0aea27ac09709e90ae604a82b8834b024c0d248af8e9640b2456c19122a9229e46288b89067231441947a5917a1e92451c8bd1145200645e88008fc322f43f0489b9196425a3cfc8cb0f3d21a646588a690a7232c434485190a6214241fc853107d226644d88989117226c44548a1916622823d7c8d30f5d227e469889e908f211c45848a5908e229244bc847112d220e423888290f3211c43c485b908e216a44ac895115d200e44a8802912722b44494881915a22023d1c8cd0f45215e46688568fff23343ff473391761cca3d7c8b50e65006e3d7801a8f531ea400d47a58f4a006a3d1c7a300351e7e3cf801aa27701b489d50b5823201ac85a506f8c2241ba844c7632111417e1f8905e8aff02742bf477d8e961df2811c74b204540963a59024a03b043480e4507813e141a05cc099017119ee3a6867a86e71d441b943758ea20dd27fcc0751ff109f603a827c859702741654ffd813a3ff23bac74b0ee916ae3a785aa899701dc265417d80e605f2046c07101191a063a686808cfb1d3433e467f8e9a19fa2d8c74f0b6116b63a785ac8b531d3c2d445af8e9e16ba1b8c75106e10dde3a8837686df1d441b747778e961dda3bdc74b0ef51de63a58778a223063488850358ea240d27f6c0751fd9459618e90eca2c701cc0f3819102f942960f38073031242928b0c6610075457e3ce878a8f7b1ef445e881f06461bdc194515d80e6079c0c7817ca18311443c54813a182204a40bc09303b60f4408c830504360aec40b88950ff60682885c1db00da0dec885515b8c6642562c985fc901304342bc4413860a01b40ed841310124252420c7810f12115220ac30503b60f4484a84151013202445e884090df211c43747f391961fca406c09101e60b6402480a28f57006c3d5880ca2b300dc2555157813607c48a5515580ea)) (q (ReplayFast.packedGroup 6 0x1bdc8da86fb14b9285601f8a078a7248aa3dac37f0f6a1dba4efd1b5140d274619982ee939b092c17847b58f6a23224b6c75112d9263e04f809d0df6263a4d5c57d0a51265604f809b2129262601f807d221a22ca289c9ab005e036c0be81631312144a4c7d1b51329262610190691312267c4e685cd040a27424c4d06913121734102898e933f1d641a2840520d9144e01780db02fa06444d580dd0a261e0c20083fb07fe109404f8099003e0274989899f13be25242028fbb1e060b548c88f868a2700bc06d817d1356037404f80990136080c8529163084a07543c08613262628544cf89df080a3c0c2898fcc937b1bfc37649aba14a00bc06d817d20d226ac8b1820513624c543c189bca62b026404d81d50f0226f62e689bd26271d8c3bc53118ec61e643bc530f80be02e2986c1770b1616a42e285c70aa647b2985c77f261308b41178748a60f025417b87d8a60b14e422e9303897244e427a5301821e15ea97fc06d042e1e7a8f6c46323d94bf629e92fb88ba1a4425c52f98d2212da97bc30503c6433a97ac2170471188e31b8622a5e7040417180b8a5df1d6c3c852ed82164bae0f480eca5cf042c972c1eb01d94b8e2a38578a5bb0c2c16f92db84420b2a79acf0f008e3cd2958c05701194abe96d92dd25c64abc0f48427079a4ac41ff8403085a03740718319062a0fac0dd81af06ea0944120824b04a600ec97292e725d64bb49778d1125e31b0c68c52efa1fa232442892ef0de610dc67052ef886e3362976cda30de636b2975c75725d24bac976876f11922144379843719bd4bb65ce86fb1b4d4bae3ab876f08522324380885125d610dc66d52eb8df610dc5a552e98d821afc68952e7a5ce4bac3ad92e90f222374428843719694bae6d886f7173d4ba63808da50df62e6a973cda10df62e5a972c7670cba1ac2468c8d1117d4abe96e92db079a4ac40f483ff0426109c973863f085a0374071831507d606ec0d78375255e094412092e509d14b9e0f4842725ce03ac21652e7a5ae0ffc0f492e1257e03741f581bb035e0dd48b182510482170c972c4bd00754b5e03992d6a4d7164c93552398c1a162c91c52e383d244f2970d2bf01da026c1f552df8a1e142c75e52dda5b60f3495881e907fe109c14d8375037649841f552db83d2084c306874b0f2e109c1fa878aa43b487425852d9830a3ab2957c29906ea4aba96bc0770b854b5608680ff1d854b4e2999227096d4b4601f850f01494b3e2ef84eea5970b449654819908e2062966c06102c14b2e05187cd220d4b26355827ca58f1e5c3c552c583b204640d0400d8a7a0c0c07a850f014a1f14408885309e213cc00680192466067c15d52c3a23a158a960c7c70149466e027919aa57f027418a80eca57b16842eb47df8b421f7c03e52bb8226046475752b9861e10b23efc7df02754ade0948ff6a56b1e8c3dd50c9a1921eea853c06b214d4ace032803aa5630d2421352af879a1d8c3cb82a50ee94ab632e87690e914aae19b83f9015e0bba409c2f70646204c88352a985ee086416782b6a54f150434384b8a54b1c841944a718a9a29c2951c34707fe0dc2950c1ef07c20c54212529f87c215fa94ec10101714a6e82b884ca53307343c55297882e0d3c1f252958aae404a949c89911b54a461e39024a51f053c1b8524d84960dba920c157077e0dc2537c7990f1529ae30485a894af164c2fc49f18caa124433c487d93e221f4537924114ae1b5c53586550cf2124492652858b521d0c33c5261862a10b292cc58d0b51492e081857aa48b1e641e4877894e311ac26544ad816e0bca251c4a3004a12b2524c103017128f602f852108ca1292514c7450cfd282e301858d0b5526d61a483ea90fb29ac43e86f314ad21f643e8a71136a230445f88871fea4964524924b248a282c5148a3d0b264982514c093012e48dc2f38a290b024a12946c58d0b5d4a2e20383d6a4eb09641ba5259936a2304443887d24b249d2944c3bf06ed4a1e30280b703660752930c6050eaa195427f85f724c21ba292cca710126025c92c85e5147a180c2d7849513e14a1624d85aea5071dac2e552818ed60e8293fc58b0b5949b624a85b0a48f1e6c32349b5936a491a930c6ff0c2a1e3a927c33f08120dfa4ebc58b0b5526d64f88a710922476c35d90fc92db0fdc3c5493b87ee0dc2484c49b0cfd21f6097926d1492493c51e890912da21f44da89d711bf20ec82b90f890fb183446f808f0126024404a83f510fa28a43a7878b14d61bd437b86f3141624ec9308a5690fb29c43aa8093012e48dc2c1888920ae230c43e83630ede168c11986bb0cd611dc3408a56a4fb1dac0bb83a0921305740a78a290ba2242293dc2c52089493e2c9926d1492180431385f7249e29aa93cc6550dd1275e5388093012a0f5c203820b13ad49de20183e6a4db49b493ac5cd145149ce30284ff0bed49c6303926aa4df1dac0bb85c4a4db05442e98908a4d706cc2fc5269892a19e2933c6590075499630885a88bcb18642f252598126025c2c0858d24b1498e18a842aa4c3195405b8783058a1bbc1788ed109fa096c12381af0075497e32c8657007549763a6878aa4b70fcc3c552598bce28f292bd0ff086d495610481fd01d9494e0ae8374a4a305442d5524f8dea13fc505524d8dea282a925c093012e18043048a3d246e) (q (ReplayFast.packedGroup 6 0x42426f808c8beb04ac2fa8ff6a79b0144336847ca797153c2f98632a1d3048c8744a2987fa28a29e4c66109fa1ba29e3c02508ca453c1a39322a427046c1c29212a78b087c13e53c3858a0baa9e0c6fd0ac5405617d80fb0e5240529dfc517009603d429984592652217c866885710ea11ec2e78560a77b016426e808ca6eb192c35f93750edd4c963489324a7771f24400823aa773183c2d753b78e721cd42e553b586f24a829d9c0e301a60f1419d53b180e601dc2e180e501c2282c31953af83c205aa9d6c51d200e4eae50584a4a5eb0b6410b82f9205a4eac21887c91002439c97a826506b60de41e653ab85b2028a9d4c32108714e9e0ef936ca74b181429453a3812a086c3d153a18ed60e9a9cfc61113ad4e76023813aa73704ec3f087f6a7331d0c2d7539780ee01d43b386b4a72b0b6405353938ca619e2227c621112e1fc2224c44f08914e4610b8264a71f1c04349538d8e021024977538b931e15f29c4c7470e82172a9c3c0f705f2226c85387b9000a01f29c2c61525ad4e0e10d88cea1a30bfc868530d8ed64c329c0c9c9064228aa9bfca7506422772468c8d121f94df63ff881ca6f71d6486c9062a6f306cc1a783e6a6ef230483f9062a6eb1ebc45f537390c6433481c90cf001e05aa9b8c6530cf54dbe3a1873d0b8d3ffe3a88ffea6db0c1489846b7a0fe0d8a359c6b70e7a1aca9b5c60f13ad4da600984b8a6cf1d543c7536589fe1ba2996c21726594d8e203908489df117427750a983b242a29a1c3b9268548a600c800724514d8628484aaa6bf215c3dd535d8de627aa9adc9eb0de627ca9acc7b926af2174258522da45a02929aac765076a1dda131c07b0f72098c44d51a9867e46a29a9d11b064d4d2607280e100ee01cc9a48632a6a301dc039934f8b16171a9a5d34b25ad4d3636e877aa6970394070807700e618cc3b193498b26171a9a3c26d0fda05c29a2c3fb04254d0e07180e100ea01cc1ce876507461ddc1a7842aa6831024838933f886a4cf642888dca67708cc18f82aa9fff0ffc7ff53398c0e1e2a514c25914520dba99bc90b0de6240299ac07700ea4cce32986b4a6630394069857ca65f1efc43184b1001201f2996c2f9119d1e863d08266a6570d3c1f983e6a65311642585327842e4c961838266a64749940b053218ac2461e8c38874a63f014c07e808ca63b40c4265531b8aaa132a965c65b0de14a5e388865b0d5d47e629087f988ca141a2f8c5f11fed06861e882d10ff20684002801523f11fe63fd87f9222a1f2c15a8007014548ce1fa8ffe834f177c0d3512183c60c2489051f985ee4b2a8e2c1d9023205c28acc06b03c21f628a7c59508e61d22871c5f30b91430617f826ca087077c0b844f78c0a13dc90b4fcd908e1c2a7ddc4a100c219fa7dcc64725ae15ca7dbc3ef252d3ed61f7878a9f67162c7cac76b0e913e0e36190fc9f031e6c82147798eca0ee43bc4f7d8ed617127bdc3ad25453dde0f492be9ee713fc29548e58ca623927aec655057e1baa7adc76b0b813d5e3c084f90a513d461a6814b06e93d3e30c85e09e8f100405b82ee9e83121c24c803a9e7f00848ac4f01881210da77ec09f013a471277bc7610eef1e643bb4eef9dde1032779c099013a09641784eef81320274199824b05d93ba612583769da712542734ecba3f201fa751c09f013a1cf437748e58d9a19e2206c8e5081a3f344a44a5187ee0dba206c40d262126ae06f80d1013e02644d54939813e02748da80990066007c49c49df8c2614a24e8c6fd13bd23967dd88e4926b130c2734911813e02748da48e591ca2442496c2530cf52446496820b0b9a24d2472c91111ca082c2e989349223244404c809b07f605440ea49118c1e23ae4758926881b0f1c488840d13a20f1452886111d462392528c3c511ca2944751c5d1125929463a783fb218124e629585290ada12a2475c09f013a1be48da8938881b0f1c488840d11d526c63b3914e91d70f14475498f8c12275a475c8eb0416174c4d8440d8a26026404e809b077a11342208ed3131e3cfc1de844d08823b4c06e809f0132023c04e803114a23a8c2068eef05b23b2c1bd8ee89ddf3d1c1bd8f94881b0a3c13e828d08193a8e04c809d1f660b64779440d8d06076c206840f1d463be47658eef1df63a3c03588cd01ee3bdc3558efd0e3e3c02751c68305b201247a38ea31f6e01ac0788a071f6a1aac7dc923324193c0629e8e9f8e1e22543ec4a51877a11342208ed30862037404f8099013a00c47808f7b14a23d0476f8f7f1eee076c206828f04fa0a3403580f31f021a0c74f88cd1efa1aac7c1871f2466438a780c2cd013e007c04e80311e9d3b4e166809f0132007c04e80311da60f447808f4f1ee53b4e166809f003e02740188ed31ea23d3e8da825e9e7f3b4479f8f5b1eba0dec16c8f5705023d3a98bc40f08513c0616a82cf1e013e16460907f21e93b4e04c809b05aa0b3c7694f739dc60b447c249df813e027437d89de94a33dec7a0837b1ee528c604f809b0c064c5a488c3fb013200bc00f809b078a0ef448884510416294451881d502c21d3c3c54a318c22173c5184f518132027404d8ecf1e9e0b447a853198132027417753178b1a17f298ac3fb2457026404e82f0939b0ff44e6506d87964c4a4e8c3f9013202744e84fcd8dee29e27ddc09f013a) (ReplayFast.packedGroup 6 0x18c493055658482094401d55638ed209e432e84bf0d69229e19f875d114d558626184e0aa431daca9052ad8b2a4ab2aafc08b09cd557607d872105fa424aaadc0cf11261882aacc33f2aaf04dc1b0519f80c2467a77bc3c71ded555630891f4aaa706742f1555187864d32aa7c3cb0ef55536a0790672969552e21b9549a5360d82aa3c48f29d1551626085c28adf159c2b7517580ee45d2a83c1b32a0d07160e2878aaa871b7445755418b8a171ca9fc5530c65515e2c183750cfe04bca2b553d821a084c074857aaa77165425e8474aa730f049475537877e4a3a33ec2530cf954d62ca8748aa67427442f5531aa3654be02f81d4aa5b0ee43bd526187d649841f3552b88064bbaa94c13706c5549e46388a10d2954763b3951caa4b130c274552384e61ad2a90c3b7210d529e26194a6aa3f1da4a8ec4c30d69546e0ea80ff01714e860bb93a0aa33008c01c84a4aa2f09543405515891619faa88d511157d30fe3ac8757187d544e3ae8790aa23173c686550f9aba174c56e550d84c2505619f875906f940468529010980f1d5c6034bcb979650545e440278136009ca82550ba9fe0f9262fc7550eb21d5c62f55098c220544100930f03a9541e1fa94f903d20f9aa82c3e707d20274a7f5503813602741f4550181a2036c10954ff86aa0d5c01d54fd813602640ea54fb8cb208c2a7cc1d501fe084aa7bc6db0cf153d63a683550cb21d22a74c61129d153ce3b4827929e3194c36786b0a0f316043989078a67f4cfc3c854ef8e9a48caa76d47308124cfa83cd0790b5d3bde3698ef6a9d71b4c81152598c064962a74c1510b61539e14486b2a9cb183c059849d0a59538e1a78fb2a9c31d141f254df80c6129aa6ec659048619eaa6dc2c105e153663b38748a7af1da49eb54d78c06163493bc06500c216ba842d085033a49daa6ac74b069e1d943a447b38f661dbaa69c42d07c9534620491a8a99f0c7c21c54cd80ca12a2a58c2792961532e2e68c4ca9931d8c3a454c78e6a1cdc35754c58eca0ed41cf489f913e22faa61c33f0ebe1eba933c6810cf6127c93354c1880641f2a5fc769074552f62c98f5aa9771d9c26185c0a0eb1d5c83a54b98dfe51caa5bc237296b0cfc1af54038c0e0fd4a0154b387de0d3c20b83e6a9631da49fa54af867e52a2a56c31f05d552ae13c86b4a95308cc1af50758d7e1dba2d1d0750b45529e3b386aea94b45a446e54a388ca509aa50c7550eb636829f9d3f30b85527e2a2857ca93b1d8435c549ba1f20d8419f8c12a9331d9c35c543987f250e2a4bc09f1fe616a42d58465029200eaa4ac71b0869524e3618bd0a9233424a47c5d315715236074842ca9171cac3c9505ba0b6179aa44c3b10739521e18a948583de10aaa41c19d07b1520601b802502c151fe01a8ff6a8fb1cc42f3456f8ade03b2a3dc401016e507a963c74b258d51e62ca803aa8ef05dc2e154758e620d7aa39c75d08121e42a38c1f901d951be097819d03a9419683291b0a0b3101c87e9059236151b687c908121f911ce23984650cf151ae36094698f1e50aea1588d6a8cf165c01d54658b9a342aa31c7430e7a1702a30d0670f21517e24888e4a8bb51641bf545b821a15f2a2cc1630b85515e23b85a2a7271b2c9c9541f8666507a3c7c75b0e021e3aa2ac7630b81514e2c18f4ea8a300ec1ab944f8b2e1d22a26c61911a1512e8319449a53610e2a23c0fb2245511621c90ff0edd510e82b8888a8830cdc1794a6f8e9629baa1fc0e7042550f61ec906521e950ee2038c9ca8730ccc1795437892219faa1ac6cf0cf550ce032852ca863124c296542f893e50b612d867ea857230c87e52ef8e024bbaa14c1e501d9509e127867ea84b093c34054238b9a3452a10c24f0cf5507e12782f2a83b259c379896ea8371b5435954198db61a02a0bc33505e5440e8818790a82b17345e9532181f24c820d0c2fb03414676128919ca15b076c856521d809e48729c7c75b271d4cbe07c932ea54b03ec95252f780da4bda311c5350c454b4e07c92d2917b078445e52158a824852885c305221540ae04c902aa417042c905539d822a4e729cac04927294e8e03693a2834f07740d34f738c0a3dca7d9c74f1f65504e0f08170a5f3150497c52f18d7e4bc28d7c0f5235d4bb618792eca50f0fd494351e781ea479a15ac3010569504629c88c48c4b078c31254058c0e50129e5c1f127954a3e1ff928ea763263c9d8512d8c2644b249cc60b127149061fb9240a5930c6c964540f881241c2935c60724d522ce07888b2a7e30d249f845f183e217c2779c3fd1de550363cb93129ef7053c7bd43c987924c427fec3131ff9502e02e825ea8134ffc4d954078d221e82a02c1b30bf5500e0d994018bf21d1c1f553ff812602541ec53fd8aae4fee18b80eca7f31b043b753f78d961dd29fac34f073d4a4636e9290a7e73d6c85253f187e20f9290ec5a102791f563ea800300264872914d22904d14fbe3a286b4a7db03dc3d053eba13e01f29f4c74707454abe22092aea7cf0d241f883e6a7cb116425a47a1a4521e829f1c55727c307dc31950c1843643029efc6bd0d86346a974cd1525d2344245dc03f117517c609585f0a05701c407e902aa7bb1fb40b753db842e0c1413253d98b1a17e29ebc74922ce4f5632f803aa7a710bc21683ef07d54f4634d931aa79f)))) (q (q (ReplayFast.packedGroup 6 0x1d8c07280e113ee470c96b8a110c66496424a8a4b8df2297a504ca470ece03940708a4b13de470c96b8a090c66496424a86f914a9292e39f8a471496294c52790838c1e16a2527ca471496293c8414a53949e294c841c9e30dea27ca529c49b26b5293e3b580e501c2470c96b93b10c6604bc92c8495149e0cfc5298a03210641d2529c6f90dea2962527c9810df22642525c0e501c24b5c319925912b325548e1849512b21be44b34a4793d2291c52582030b9a23d2525c9e90ba6291e3b189e9145e080c2e7890e93d34d2c52789e9148e292c3608a530e024e1499a565580ee01cc2e349e993d21b54b29c65b272d0e8e03a80730e8a1cf41d152ff86821eba906c04325fe4832b28d2b500fd593e1a2840506f948f61f9923cabff490c16294e08f57085c3d593daa83f0fe4a0f532f8a664cba952c2fd2549569e05b95a6ab6b0ffcada55918c0e5642928c61124a1558e36a9562a05707dc81553c387e64f0a9cac0f3272957c630095fea857181ca1553c787e257c2238c471278d4bd607892f484c701b413150b980d642e294cc3fb2531463e17f918ea6e701ac9b953f78ec24fdab26c691212e4c92b25c80b0f7e01f40038266a153024c854564980ae41caa24d44921f10cde19b832f01d9591e2009574ac8b0154046524d87fa4932b21c67929ba3d02b20c3fd0f1558fe03184a4ac7b0d341b8563b821a43b292bd2570edd58e618892e6aa935524aef492d8ca624b2b1bc08b02ee066ab1ac61920e151060559440ac67026404f852aac63026c04f85fcac5f05e4b16c5c72bc21712b15c179074558a629d85df09dd589eae395d0ac4b05dc93796238e8e4a02b10c73f0e8204b2b0fc7412a81587624d8678804f0fd404d809d01b603748e88026ac0f53fc01d8141035e165cb03561b81fa02e2b0cc657091a19e20d0c0f30341584e3039612ac2f1d1439e83a08d531aa43a4561583ee10aab09d5a50bfa485c0f880ecac231da435a560f83d2498ab06c0d7287d582e0f28ff699d3018c0b04c6598ca33a2b04c03b035e541223ac59508e9581e0b9812cabb30d3cadd55358ed654d212ec25d2bb15186203946121e958164f385cd13d1580e2e98d24ac0306fcaffc62714ad57f6246858f0b5d513e3b3944eabf7026c04e83eaa8ff51fc1654c73813e31caafcc1f707cd2c56204840716293e56ae38f94975b10145d6542b836250aa7cac5931f2957de8ad85faabeb0c2c18886ea9f7f100c2144f039f7e3c0c16c8f86abe7019433c51af809646baaf8c34906e157be0f6812302f931d61a4953698e7119401d484598ea1734639470d8e1a211c42255ed822605aaaf5c4710a0d500632a9400abd320ac1af55e7829e066aaecc3ff2bb157961ff87450e7a4dbc94783710b8207d40a3817cabc705ec1d155e18aa6132a654c75d249d3196654840518c9577e2038436abbb0d1c1d255db868e3e52893d4b5224e493a614c1ad0bf1309e6138c290b9a30baaecc2492b9a5762611c7692b8e1d2260bcc17184557660a38370981b101c60655d7808201f298ec4632639575666484071919574e1d181270e9157463b5944eab9f051c01d4b5596aa17345a955cd86960d3401d55c786a2571aa51c07501c6528aae5c0e9099557262c995a4a803500437555c786a600ea2bbc5490aed33deae38ab30ba633daae3c5d10b9a2ada9c3c06d270d31c60f594f8984731c42078c22ab8b05f42e15511aa2233f2ae1c15d06ed57065198a7f0b9a294aadfc76b0b2e0d4c3a455bd8c223fcc01d81490b55348e30a93349a1f348c6878cfeab771dac84355b9816e277aadbc177073956d60a78376ab673d6cad8c76b0e8e0e7a881c40722060f5a657ccb5195a17346574d0f8b9a343a3eac06f0fa956be635840f1839305e2048407182d56b66228c8f1fde332a941c17b250556ae41988d6823f047c0908748ab5303640748212a8e30804a3855a78c2614aaad2c6070bed419687a840720c93e167c290fca80319543778551049e5002ad1c1250b8d53be20392eea94701cc070842b073950ae2cd85f8980f1dbc87e8c06a803100433d82eb0d9e404a5d1cba3081e2eba366c4010caa0b1437586cd285606cc303940107d20c740fb91d0a857528c1628401016e093c1785335a8564d9a366c655058a1bac3778551013e1d34acf94ef0e825684ad194a30e9a568416286550dde1bac2a8959f29de1d0404f8401016e184ca178f4709fa0bc4a7f9013266a1b3433b857d0a59528e16286550dde1bac2a894a30a0d473620c91ccab47567c20081b30c0e50041f49349239156863068f80a9df027c200904507ca06ac0d9841901da00b428394ef088a3d1aacfc40101560cdc177559d803a00b403880770956138aacdc4ed205156060179580ab331d9c35855978b8e47842e055958eaa1d6463155938d7e1b0c6015591836617f2ac7c2d91175563606b80d50859562e13883a2ab130abc95882a8ab0f55941b75585881210d2ac1c3f5258d560600f816129f955fe5cd8237181155f61dc940caaf74cf43c8557988125294a39557787ea55d630692c6aae71bec4a245718ae215a407655718c2216aa5ebc6f917ad55be3b3874927ab19749ea55238cbe548aab6c1b307cd55ae2c19085918222fc4438ff5210a178aab4c6f31aa5559e1fa81b324d6) (q (ReplayFast.packedGroup 6 0x80c0bf804101021efc44085d90b3e04cc1c047338e6e0c6c18986ea87031d7c0459717025e1a1409c86bd0d761d2c1c0819b02c61ccc71a830d056236c46728233224d1cce35d82610d120abc1888e6c8703022c097868502721af43258381067e1d7c0459717025e1a1409c86bd0c9605fc3c3874b0f5e22dc41388310e665a5c81c87bf010236f41868313050237046df82eb1b760b3c5cd47338d760984344837b03221cca219c74b0ea210ca399c74b0ea2385c219c311295e5bfa1c0c33f0ebe1ccc19f875f0d761d2c13087af19ca209c42494b5267610ca09cc74d0e961d3c3a88d6317fe167c09981392e561d2c3a68c571b521c041c04685876e58da1c0c75b0e961d34530875117fe05fc19f972d0f22235446b88b71066193c342865107015cb63a6874b0812080c66e572b8e9a1d2c6d257298d7e1b04b92874d0b9a08146c657258e9a1d3cb9297278d821b0c6af57258e9a1d3cb91cd610d7e359ab8fc7350e7213042e0854909d15c76097971cae2f5c5c26096552e3d5c5e04596550d7604bc39a87390b8213a42a49716ae371cec3c3971aacab1cd439c9654ae4301dc2e3571f825e5c5ab8ec7850f0e53f2b8dd5fb0a255c663798c08ae2f1e143c394fd28e15c5609b8afaae271d2c3a88af9026e3012b88c74d15720814684570f809e59a2b86c4c90b855c2e32d86ea9e9b3e9c7a6837b1fa148ee1e3923aae130baca6093f0a95b10147f78435056652b2b83c4ed243d48063a7840124015c161609044a343008c8d0570381ee01eab80c60f093616a2b13d627007558e62ab9638a80b13fca0256ff85520aac04583ccabf307c4afc56fd8b2657aab7dcb4f16924bbc5a556f985f640b2b7bc039006200ac01183f52a15446e88d807aadeb162cb79c76b02ee171a9b3c61926cd5a36308968cac37014cb0d56f18b1649bab77c98f0c125bb603185a8add7103c1a283d28a2b002407c807f0f8621e429b8515228944ce16c80f30032002440390e70ffe207c89956e9823a04842fc51ef875647bab73c09d062e58ea135c30504d5430e345830521855b963b395230cba00eaa03c541280d5b8e078807e906f3fbc2028836adc309e415456df8c1e16c299ed33d1e015b760868646ac9b150410b84592c994eee02482d927764e52b6dc11902d55b6698482caadaf153c3fc56d585a20bdc191511ba2360c8ab69c5450af15b4622e853909715b3e37b86f316ad5b1e01096c687ab0d141ea56cd961e43e459c56cb812a024c76856c98cea5a82409c219059e204ab63c037094d205e75d8ead1d5e3acc40b8eb4ad8b00e401b835922cd5b0e10b8266ad8314742bc56bf90b61f3a9a6c76507724d32b5ec10503ce084ab5dc6530d9619eab5cc1e729f15ade02a8160ad6b041410956b39b16357c2e68da0ad631a24993880f114a1b1291ad2350972004cb57c019119d5ab637b870aad571afc34b47a9a63e0a9a1c0c3812d2e01ac3d456a989fe48bab53c3ef0bf217f42a78465239a5412b4dc0f726a601fa8a8c31b27892d9e10583cc925b01948a8825e924f24b45b589270ece5a6a493cb51125a2dac5b486c116ce1aec26186c316ca194c3a68923124e590cad1c5972b461d22b52c5310ac556ae9b395ab07015a86032825e925b5a844968b0507960ee41e38a8916362cfc19f8b6d0812552c0978137273e2d82b51c797115d5a8635d877b8ec61dea496c6bb125a2dac1e191f116ca2da435e902316cd47c61e182532d420dbc3c191f10cf55a863a2867aad3f573401d814306e15a761f88374925b24b4b4dcb670d822da2496c6bb125a2d943618b688cbb197426386b4ad330574951569786fa0e040ef816aad27153c2834a8f8e8e1d042e24a8bad262a3c2e68a8aad2b2ddc5c485cf15295a4e2e985d116e1224631081a30fea2242b48c7010d824c5ab47c31f055d5a367f985a891b3228446c568187ee5a02b45c333278550d632a9434ad1314142fb56878d8243f2b42c5970b8d5a0e1d4907aad030ea48f7567f80ca31ca925c51f249559f63cb87749fd714ec29a85431fd54fb617c93ecacf745242a385c0a17b079404d810d2179481e0e89206a28b03ec8a250ab83d242aa88fc069223d59e607d83270ac621e441256778a164f32b3ac1e12bd959ce29f9328ace314cc994413d8fd2427409e566f813a0c4c076566d8a72117425851e58a224792117c2cb045e1ba23efc0410fbd59ae0ec816a887b111c21e878aacd311642d0847aaccf1b6c91f56658db61954a10565b8caa1baab2bd65b10954f6630193d8ab830feca74c74f2401506e16680a29497238437b890a9413123cb2b49dd8f7e01f24e4c07700ea506a4acc65b248523b641a849514962842473d34b13d227742e985cd1412239c4e4906911d9239e4f489dd0ba617343b592d70c2a5704b33966512be239c4ac94e8accf261483488e8accb01d4038840926825534468831f04661aec15555c1ab8241a448949dd941227743a080e501c229fc96b86150c661dacab3899d1376598ea07933d2bbd27769a589dcacc31b6c4c8c9910de62662a83c6072a0d597e1fa83e6acbb13b4374565b90724962b2cca2b0de62882b2bc8f3092a1be4480525986820f524c0c9990abe2602529c6db2839291e5238a74949f1bcc52f4a478abe2842504ca471412) (ReplayFast.packedGroup 6 0x43f23c7c74d0e9e1e3c95acd6f0de6359250fd71b0412384a3c7c74f0e961d341bf80c9070204d409881390f0a1d3439a877f0e9e1ce487e88bf1fea4ad46af8d611446287c3c791710c2a194432785c10c8e1e7c410885508fd4ad609c874f01925c741c086fb256a4dd63798d66a64f0b147db52b5a1fa231c45087550e6e1d3c325917116ea4c9c25784c1256a1a4a993c7370e6a1ce42e086150c564cd495ac6ff0dd60afc92a5171917e3fd446388a10e6a1ce49c7878f095e18542e050978de62f9273ac7350e7218c40bd85c49c73192c3ab876f26ea23041ae889d0ce10e0636a83809c271e143bf971701d9382e3a88def8de62a723ebc6f315b10dfe6b186f31ad90326101837f019202143eb97130e9e1d3425484650332115c3a58def0dbe0a7414882a30d06388c71a8e511cc6399410b82f90a72425c1334def82720dfc0cc8e6a8faf0dfc09c96691cee0a94730437f819204e43a6874f22e20dfc6f792b502fe45c406487d706fe37bc04087b9216221743a6874b0e9e1b7c147829b05421a0c705966b0d0639d471c8e250d36384cb6152b5acd639da709c30705f23972705d3e5096e12d471c80cd0032099a6f7c7350e7237bc0c8901d0b8937be6f787350e7206442e34def8e9e1d3425185092caa1f5c3c297130046007c02f80650a5229c41db817f02721cd439c81910b8a384c04087b90f761f0c3f390b10f8e21e46f78e0b1c5a57b434d82a1019638bc8a28e209bdf4ad4143869f259237bc72d52b58e6e1cd495a82ab2c721ac295ac6830d360a846f78e33264e39726f7d395229a37ba709c68300d23a147098e2b1bd61a7c34d82a1022602440788e3f1d0e396403e8217060e4c9c89992b486ff45c406487d702fe04e4b34874d0e961d3c7358e610dbe128c34193eb1cc64b4c0408e670f7214741bf53eb8d065c4c34d869f00be01947368e351bc2388c99380f127d559a60649668acd7168490e5171819245c46e396698b421d343a7921d99f61bcc67c5171acd236ec064874d0e9604e46e886df0d061d3c25185091b860a3c1508dbd1b820be410b8267100e203c3e38867272a36cc02f921d22e23722b34c13926bf3744916c29b1b8548763a6874f27ca12d46e3845709511f5e09c874d0e961d3c01e80070082011c027804d1ba2371c6d98dbb0dbe45c451e8285052e1a0c6e48dcb1b7a370429c82f90fae12da8b5d13f010134de8b58d370dea36328b5c6f90de634e2737c6350af5386642e88549c2359a49af8080987f14842554821899a134c73b40c9811605fc09787350e720814b9880c90b8e06447318dc3008202043dc885d2cda3994410854f249630fc2714e0d81ea59b4287922c90431e1c3c28820987f1ee442e966d025e30fc73287850e9a1e1c3a784650ff212ac2f9952e987f1e143c3837f0a4220869e581d486ff2174b368e6481935cc409786852caa022c0bf81390aa616ec0cd837f0b42208402080810f721f043f38823187e39dc70a84cd022657b4b358db91d0a032405e8e1b1ce2026c950919925da393c7458e5b0e4245aa61fc04101021ee43f38811099e0a6c1508e111c4a394c089966b1b72386473792a125523922410cdd1099e371a1bfc82100821d343a7875106fe2f943798be086ff022c09797310b76066c3a784c30d0a05fc41080810f7e22042ec8c3f02721dbc45f882f0f7642743dc87e71c1a044c0b68db906fd38363a6874f1c2a133c269829b054238447098e0b1c1a19bc3938d609b73077caf6437f867e0dfc089813a9043022c09797310b76066c342817f027237446db84cf09a60a3c14d82a10226371c6e68dbd1b76370407d88210fc640e4440921d242259ac0b685d91b8a405c6dc972b2542204c6df482181f6085c17c874d0e9e1d44405882104ca0dec6e291991ba61c846b08be5046e0c9ab99c74d0e9e35643798d54ae63022c0bf81390e6a1ce42e085c503225cc47358dc31cd2134c02080811cce1efc31b88810bad5cc62d08e6b099e3982b97c0f921895cb62879320ae571d6492b5729ae36595439a87392cf603b255fcd09284633e209cc139157d5c4e3a6874f22d92afe55f874b0e9a5c4668a86f31a3d2afeb898abf02fe1734b8886c3040a342a55fc74d157e5c4cb92c5d1157a1b0c55c57138e9a1d3c70bccf90d8633ea55fc74b0e9e2afc67e81371c2d2afe3a58abe9c2f1d2c3a88bd282731aec3a6874b0ea204e41c094af2e4a385cb8957258e9a1d2c3a7933aae371cd439c81eb03ce1712b8bc62b1f7152be3a697250ba252bc57796978d822bc26abcd570ba62b5a70bce1717fe1af460456378b9a174457454afae4a1b0c35f8c8c95d717342e88aeaa677358c6b691278d7a35a270bc74d0e965c4c09b8afb0d7a2bca646c5d115ed0e06b2a874d0e6e1cd43a7873909861abc35a85c70b8209e418d81f50aae05f4b8d8021006e03b404484e909ce15bc25541398d761cdc39a97170272130c13b86b482731d2c09c83811b561d2c3a684338de636821c0c74d0e961d3cb9285cd07020814b5943818d8608146c94139825e1a143a5972902721af4630812f0d0a04e435e874b0ea23024097808b04061d7cb8b86850272192c35d873b0f0e1d2c3a7833f0e660e046de86891ba60c5c18e843307ca371441387af0b3e33242028c8c8703))) (q (ReplayFast.packedGroup 6 0x2174bb88ec90aa259b476057a1820a4b54746979f80865e62bcec44d1d715e6607c807eaf2b066475c5015aaf60414038853300de5e64009845d1d825e74bca85512f3e1a2c759831b01da075c0f581e91d8a3aec31b90152f355e7e29984b6af335e64bcecec9242a5e6abccc53309625e56abd810500e214cc43290cd213221d4bce97991d6e5e54bcb579da19a21d429985571d8a18dcbcb979b9d6e5e6614f8eb8af2f03ec3948564af2b18dc76281eb01da0bd418b831b1d6a3acc10d868b04cd5e4e1678326af230e2c75c481986060adc40c870aaf1f0e1c75c5383812a4e0abc0d7892f015e363488541219a439cbc5c4b9264b0064992578981f65e1e1839406af0b0b3c4584fcd8e3e1a2417c978300223f34133578385f201b43ec9749912a1c2a765c6891d965d22bc0ce8d2eff0a6475c4fcd9f9a203a874d0e91d713b2e00180111d955df604b85310fa15dee0ef85bb1d5944c675692d922615de62a7809f24aa4f2abbbd1bd1d76076c7578209279547068e08266aeeb5db475c56ad8c6e159290ac72105fa03ec90a83270d0e14ccbba88a92d595dd639082fd01f64854193868711461bec362521585fa485440d57719d6e0bf407d94071d665dc4bb9c2811d715dc675b97711d8e0bf407d8eb1008601fc3dc921590d24852bb8c2fd01f6501c759976f851e3ae2bb6d1630322048c75781db1d764abe220958d255d5dae9928ebeaed30a9475c48ab861214dc26585bb0d063b143c681e30e1e188c44988aaaecf55ec38e871f1d863adc18788b4aecb1a4422c8541097144a62dd8ec50afa150c3c681e322514b1646f925887bb0f74200857ea22f471488b92c4aec7133c9e8551199ee5442bb0c5d10ba63552a1dccd30b9a330a609d43b19b92d3e661840719112ca658b8b290df62cee62c8cdf080a327a594c6fb164f2c9c60f840f18d92c9e204840718252c5e58a8b171652103c5a74b15962a2c9c2028b3aaebf16cc2dc822a98cb305c63256ab8c965aaabaecb9f171617345bc504587e64112badc6f916d55a565a08b450b9a2d32545ca8b2d295d662df8748aeaf571c940575582f63df2614c60718515d4e30985249e7b5d4c79e85111d855d4e28b850b1d81461e07c91872d495d4622c92a6ae9f0194255498981e2262261fc05f0e9a1d3c61f574d90e65d2e43584f0987f119461f56a58a165a92ba4c3070fa15d1e07c8565223a01f273fc0c91c0138ee71d86890d1639fa71dce430d0e38eaba2c0c91b6944068808562ae87429c9b99741802e12c2822d04503de0f92b9fc2332785527632d949cabef18ccafb80ecae7b0424b22573b8b422aca606c4091819323e6228c8f080a332a949c58b29b140869499020ae6f0574b9b571d81ba0344b8e573984f20abab9bc3ff0c2253f2b9ac14f29f9289612994348f13027c04e809b07d20fb43c487470bf9273604c809d1399241648285d114495cce307849b2c654cf699e940eabef037c06d809f013657dab98c3ef2bf53bbe4da8eeeae3b0ab4157824b06754b2e04f809d25955c663a087450d5d29e653c86f31222298aaa4c3412a9154b63b2952c935726ac2489632ae2f027404d834f20895c5606e80d106754fbe3a093eeae270b3c75b56d39d6219b475e56c3813e0274377566b8f0222bab34c09d013657561f783e8936b027404d83f1136955ee04e809f01be03748e386eca95700e401b8358a8d3092cada542d828a05cc0cd53998c1e126c9cc8908a7d70fcc171830f07d607bc076538f894250b2927c659048e24228b8c3fd04960baa899c4072af6577a86cc4072cae577a865c74b0e9e1d4460497151ad938e608292b09c171ae436f4ceb8e6e1cd426194aa97cf1afc57b4be3ab262fec3608bfc979313042e347d7888246622cfc0f901ee39621c0d1370d610876089816c8273085c10e835e826b1d6486c94b4826306cca5940c982721e143a687350efe1ce406481310b4204d409b87d70b9a2f241c08ab915ce17044108646870304c409c80c90b42167c09a81370fae38e41c04bc9826204e40648135026e1f5c30a8bc9026e167c2d08be317ce0e063798af707022af25f3c74d15720e045774be39c721d34a348af0979304c40648135026e1d3457a86f315f92d9e0408adda27e59b23ebc74b0e9a2bcc3c7c6f315f50dfe28f81032da504d63a6874b0ea204d4b8c8bfe826b1d443a685d11c162a6a098c0c902721d343a5874f0ea204c45f38be117920e045f48be522e22f8a098c1310e9a1d2c3a781350ba60dfa09ac0c90e9a1d3c3eb8ad482635954b9980c90f1e04c409a4ad7858a0bba09ac74f156504c60648139025e1cec3c3874b0e9e060c0c38131026a33ac6b88add263e370c6db8ad7076206f41c483e72baa371256ec7850f0e1d2c3a8820b03aa2d9c1bc8adc99d704d409881870306032409c812f0e9e33fc3aa90fd117e20bc675820b16ce493c6564ceb8e9e1d3467c86fb16a602dc37c8cea96cf1e143c381d516ce432c6e88db71b660a3c14d82a121d202446de8dbb1b82371403683050f5644cc9ed50cb853e0a64152828d1cb638b46f690cb1c812d9e7358dc31bc20a8c14e82911ca2388c8658e3495bb0f34af78e0e95af1d2c3a88b671b851e3e06481390e9a1d2c3a7878f15aa2b6c56c838115ae2b748b8c64b22e2) (q (ReplayFast.packedGroup 6 0x3abc0ed86ad1d6601b404987fd0f4e430c06790cf112643343118ebf0d225abc25c462382463abc0ed8037005200bc88585bb1d8a1e3431286230bba177c7618ec123ee15bc2e450c3824a048c2a185411d8a414475f47a78ece049c0928dd50cb61d22356d791024e049401a8dd504fa1e9c75f86a58d4a1ab43a447a79baa049c092803504fa1a8c764868302463abc3fe978f0f4e1504be88ec30a8a15247608ec508ba177c98147a7a1861e9c746578f9baa049c092803504fa1a8c7648029005e442c076978f1d1a0a240848ec2af1f00bc014910b01da03bc0938125006a09f40918eaf0ffa1e9aae8c2851d611e9e6ea86a31d92150434180932eea1e9a3fec02f05ea00a488597d71d9200d43fe978f04fa1c4407686832ba23afc06684b71d72219c14087c32f423ac2bc7c7fd2f263adc17d978eaba31ff46ea95d11d825facbeb8ec8afd700d496486e12b7d5f5ebeb87fcaba31ff4bf5978f06a6375418483011d923ad437195d0afd713b43fe82f5006a09f4964921eafaf0bf4bca52af82e21aa681d966c8d471a8c35447fd9d660c1475d82f91d6e00bc3fe802925d91ff675982f91d6e0c1475d82f521560c1c76485511d82155475f845d0aae3b1417f8eb5060a3aec0668111079e0f8475785df034e1ff443784f4a23b05fc96c8eb907124aba874c1e32eda0e2475d48978c6e14d4be88879112e1584bcb85091d8e172426785dd1d7a43a431048cb94e23a3431b85352fa2447475b97d71d8e133c75e90c521d21ee43e1888f10f2188446585dd0a121722bebd7d10106153429a97d10f8621e42b2871d20263b2288ec54d1d1a18dc29a97d12fae3af48f68ec701064474bcb57d794e23a3403486370a6a5f4402290c52fe25d1c8728ebb21d21c84bd897d6a1d301dc31b97d103c207740f18ead1d5e3aec04d90e9218a1f0c43c97eb0a9a4bb475b84c32fe143a60bf90e8afe3153402286370a6a5d1c390917f1d915d2603486370a6a5f4444d887111965fac28485c90bba556a423c689060e099c4078879108e5d22bd4c06b00da5ea475657ef8a6e150429e8ec31d7e3b0404f88b489671a0c35584b31d7d5fb629b8309219d5faebe8855b1d823cf42988560a1db0c4487657e98dfe12bcb3b86b2a9cf0a8ca735373a6e612c2135c37b27ba09aabead09921815f4607c97d8ae9b5d342b057c9812a025cbef8eb4a217442cbec5769aed23a32885d7d51d66079c0f281e91d5a3abc75d837b2f925f448859039000e5f9e3df8080afcb428404157e38dca3ad2bf0c3071d955f7e3728ec0afbb4b6474657d5af365f24bea57db81ee5f6640b8e8cafab5f540f38eacafaf3ad43728ec8afab07ac76297d50fce079495d93aeafab1ee4bea979aaeff0bf4bbf57d5af2a5f4e07b8082afa3079c0f28ead216a3ababc7d78f1d755f3e3f897cd90ce12dabe5c89310c55f260f392d8af37430c74657959d6e5e4e1438eb8aeff1c7c194517780ee55ec07692bf05ea0c641878eb51d663adc10d917704ce203c42391b6ae930c1c29785530a8e15343878ec51d863b0407c977d0c3a15928b5c68722d612dab89c0f9223d48a63459228ada7042c8a956a58a62116c278537d85163ada983c4d71d8d0a2614482911d6e48547634817902e430e1468eb8a02b1ca4b524817ae923accbb48ec72af60414038979b1d7a205c761854b202a3afc22c93071d6a3ddc18b8ebb2292454c7628ead0a7e0dec86153079d665da476390151d7e1a2cbcd8ebd21a2203c43393e4a02b205c76184d52e25205ebcd97491d665da4763957b020a01c480a8ebf0aaa4c1c75a937d01da454c0f481e5102d4df6ba48eb32ed23b1c1888eb701f61ca4bbf821b05fe3af475896d300a20b3cbc9937d04755c4e7599749260e3ad410d97691d8e5e6c08297952562023475896d3004a00f498d868321a2201c3ff8eb904760a7cb895749ae925e6ebca80592ed23b1c082808d2012134476190151d7d5d26bb48ec71d663b24bcd977f2e915e6ebb48ec70e3e5e6aba4ceb12da65ac2b3bc2a11d714d1e22d9676a60f15540828071013a3ddc18b8ebb01da454c18281eb03ca3ab4762837b2576504c3f7909927225ee28bbd57b0d161a2475f91771d9122ae76487210a6e03ec34182f501d6130c4558ead00d6077c1368eb306263ad4ba4930684db077c035837b268e433c85d90e7002a09b29a3c00f00224d1a823c72101f60bd418c83151d663ad4bc08eb121a2411cbc948ab898e22aaa23c721288d5f1e75683971d755f16be281051d195f16077804300fe1ee4408810b25523adabe1d1bd1d915f066ea85330a6a3afcbaf8ec4a2df05f4756511b85ee0b3c88d916f220d48660f081dd1d5a3abc90c97a3af463a32bdfc3191baa00d409497bf0e9257443b3827caf7f00d418c86a32f1e09f27fcc85d2f1e3fe47f68ebf0d0612dabdec5bb1d8947768ee8eb8af773ae41408eb0af735dfc75857b7802e00640b587ed04cd5ed64318865207242640b5801504cd5ece038810701d95ec604a8301219d5ebe0c88eb8af5b099484fd09f01054ace8b392b2af573ae41c58eacaf530e5c75957a5842e0be407d85570aa23b14bd28ec0af4f4334b3657a5812e14cc037966d10ca433484c90cf04ca07840ee83791d5a486475757a39d6e03ec021807f0f72) (ReplayFast.packedGroup 6 0xe2421786a10d4e1ff46518683019e3ab40b6837b1d763cf41bc8037004200a4017803522163754a288424885f1ff4bed8ca307121a0c0678ead02da0dec75d8f3d1d923f3476383890d3a1a640b68379006e0084014802f006a442c6ea9451085d3cf618783151d6e3ad4bed938299475f6406792d9194603040414ca38196033c75681110f721ab63f3816a87a3033c7568029005e442c79e4389819e3ab408880370712132c6518ec309aa3a3496c86ad019603040b590a107a11ab601b83890996328c76184d51d1a133475e8045019e4b6475681110d5a3b140f0816b20725f9a356cca31d860e240b680cf1d5a00a4017910b0d5a3adc79ed1cb021e3aec89b837b1d651ab601b83890996328c76184d51d1a134c76380cf1d5a00a4017910b2fb61ab40ef8ebb25aa47248bb8ec8994700dc1c484cb019e3ab43fe8029005e156cbe88ca31d8a205c74692d920a2032c0ef81d91d763abc9768eb7215e133c75e90c50f8621e486185630a12438c79e50c38e425f0a860c0452fa2461c2b18ec10a12438a857ce8d2fa23b1c04187290f821f0c411887927820c9a828c0cf102e3a3496c97d11d5a0444681d7e502d5328ebe880cf1d5a078429a97d90d5b033c75687fd0222328c0b586ad214d328e06792d8962b0f8475a48c58ffa3fb475a8095223d0e260678ead0ffa044429785530a9a151c7628ec11d86078404b97d10f4e429a0b6c0cf1d5a1ff4088816d0a5e154c2a685471d8a3b0476181e1012e5f4485d416d819e05b481c87bf102e3a344628eb307123adc96c89ddafb6020a1e8c4cd25b2431475e4389805e442c6ea8389061a22d4bf783d11d85231640b8e8d02da40e43df87ef21321ff443788c51d6e03041c448c58ffa204e409807e90df4884409c00704c905b640b8e8d019e3ab408892d902d91e9e40b97dc8713033c756806b0ffa044401b87a706220c34187830b1d923acc75d8eb503be02541c490cf2fa23b0c40984d31d8e1a24860909909aa1fbc74692d92421204e265868320861fb63f690c08f4f00a4017910b021603b2356d039000627721f6d7931d650f462988ec92fd63b021c4c7eb02e10bb696c8082834f09f41bc91c4824f0dec13240cf8ffa04446ea8123024a049c7578093019e0e243568ec906220c7418b831b1d6e3aec75a8eb32fb60f4403682ed1d7e16ec76287a71d82069c29d90ae85db033c3568ec906363acc43783171d6a086c3fe83111d6e099c3458ec7063a3aec89d8eb906f2048c75783d12fb604941f6829b1d620bb41678b15102521be06786ad1d920c6c75981231d5e0c7475d83171d6a0f4410d87fd2eb11ab606786ad1d6e0c2c1868eb51d6621bc40388c50d064342462c86f100e033c3568eb7061a3acc1858eb504365dac06786ad1d6e0c34759806d0712048c75780930ffa21bc86187d32fa23b0c1878ebb06163ad41e8812507da03ac01b84cb20a2134c7628ec70f1a1a24651486f82463abc06786ad1d6e0c3c75d830b1d6a0f441868eb304361ff4b5746ad8d5a3acc40b8e8d00d2048c75780cf06323aec1898eb52fb6044486190ac8d5b5f6c1c480cf01d6048c7578093006e1ab4762854310de3a346818ebf118a1a0c344930709952316bed88c49a075f6c34888c5a65a5ee2437c38900da048c75780930ffa433c86687d9213221bc75f86912f1521be1c481231d5e024c3fe80cf01d61f463e8911f2fc21a0c0228ec723da3af2356d0c32fb60e2403681231d5e024c3fe90cf0b765e3475f4389819e035c0918eaf0ffa00a401780bd03ba076c7628ebb2392205c18c8ec91d1a3acc2dd94071d7d033e0918eaf10de3afc06781dd2f79033e017802922160e2407692d5019e3b24b698eb70e4214dc07786ad1d66048c75780932f0621bc75f80cf1d920e243568eb302463abc04981250ffa00dc341868909963b1c82891ed09a6135c7628ebd1d865d24746486f819e3b24017802922160e2407686ad1d661ff407785ff902e501c74640cf87121c546ea910b0246049409380cf1d7617fc7608683240621bc75f45ff8dc21b942ff874890df00bc014910b071203b407786ad1d661ff429c88170f423a322ffc39b27a50e261c480cf1d761ab475981231d5e049cbe886231d863b242a385490a8a3afc76285ff1d821a442ef88171d1a03dc75b97e91a0605cc2b5920a8713033c75d886f1d720e24bb6486f8a5e1ab4759806d02463abc04987fd0fb2433c3ed9099219a21bc4628ec925f6153475f8691264a14bc25c52fb82463abc04987fd0a5e1ab4759806d0fb621bc46280cf1d763b04764852f01261ff403687db10de433c87290cd24f24c0c2ef8ec50aa64bec75f578f88ba12e2981c52f006e008427a84f308ba116c2848ebf1d7a129c2688e8d23ef447404148c58a5e15542ab85511d7e3b144628ec0819f1ab4759806d02463abc04987fd03b6033c31191f70a5e15542ab85510fb63afc7628ec110de23162ef88c4a3ef033c0918eaf0d5a3acc09381251baa47dc341978f26063ad2bc7c7fd04360f448689759900e5abe86982baa6071b8ca6c51f78e2a033a3d3c6e12eb1188e014802f221603bcbe880ed0a963b0a067c1231d5e1ab47598029005e442c76480cf01de5f440768ec30a8e15242a28ebf1d8a3b042ef92fd2f961892067cec90246))))) (q (q (q (ReplayFast.packedGroup 6 0xe3e76386231d6e3ae408697db0a961a8c1c78eb50f7220443ed86a11d650e3e40b8e8d021a152c0678dd5010601fc96c803d008a010c8b18ebd1d620e3c1c284d90cee4e2c8df47db819e442c858913b06f2458c756837b1d760c74220918e8d47205c746810d0a96442c04e83172dce454c03b8ebf25b2020c89f966d2fbd1a8688580752cde0a1475a92a91d61189623197628c4759dc76345ffaf5e55ecbed8eb72fa23b0c885807904d622d475f80ef00e643b4764868722965b4c35d80cf02fa17fcad4876b0b8215cc3a186af157502fe96c8ead2af65f6c75b97d11d86442c03c826b116a3afc06080bd017e188c762914b00ea3acc34597b72f6a12e2311d2d91d5a55ecbed8eb72fa23b0c885807904d622d475f80c10c46109425b80750d163aca311c86310ce40e43e193af000a02022ffd7db2f3a3ada135d7db1d6e0c44186830b1d923acc75a868921a2203c433826b25f23afa135ce8d2fb63adc1868eb306223b24344830b1d6a4344405889310860c3c75d826b2f5e1056067910b02fa16ec1bc8ec50f1a44843128415079e17741c4426b9d5a4b64bed8eb7061a3acc1878ebb06223b2434480bd04d5109688580ef2fa23b0cabd97db1d6e43b476488b501da3afc2a292a708ba3b021e8c0691fda4f1475a8eb1012a0c040219090851320441e882891d690f4629e937d044e025c18f97db07a20a147f683972f523ab444d81d91d5e0f7694f83dd05e50f4642e86830d3e5e3c75f428985124df21c4cff71d5d0a2695495d084ef043c876416d8d561c52067c16d1d7e0e2475780cf0a7e14e42998ec51d823b0c2f9900c819f0f442ff8ec92f9209dc762842505123acc0b68ebf019e3ab403587fd005200bc40b96391d1a3adc89a862310ca219c84c87c310de0594041462382da3afc1448eb3005e00a42ff8ec904ee3b14b1c8eb7102e3a349f68683019e3ab43fe806b07a21094be491352216155c076966d2eee3b022ffc3d104ee3b140b68ebf05123acc21287fd0bfd0f461448eb302da3afc0678ead0ffa188c1e886a11d921a441368ebb061e0c5475b8eb5208e4344761880f10ce4bf4bb28ec1200e3af21e8c0eb05123acc13b8ec502da3afc0678ead022202f4be897db1d863adc1e88311061605c47648eb50fde1a44bea46a185123acc0678ead0ffa044418e83171d763ad40ef837b2285188e1448eb304ee3b141c48eaf019e3ab43fe81110be63b0404b86230d423b2418e8ebb03be44ba350c3891d5e09dc76285f31d8217741448eb302da3afc34893048c4703ac13b8ec5019e3ab408880bd2fa25f6c7618eb707a205c43f4886b0c451a66bb48ec68c470e24757816d1d7e17742f994111d810a2640b8e8d05120c3475b97db019e3ab418c8ebb03be0c4c75a80950ffa1a62144c2771d8a0e24757812b0252033c75687fd022200d46ea842505123b2435197c904fa0de485d81df2f7e3aea144c62305123a340b68ebf2f265dc2144c16d05123afa311c2771d8a00a401791491d851096014802f221603bcbe880ed0a923b0a13bc4251d6609dcbed979484ef0e2475786a104ee0de401a84251d660c6413e90f31d6a025434180cf1d5a07840b68ebf00d61ff4be687da84ef109475986a10632033c75681e102da3afc1c48eaf025604a43fe8111006a3754a0987f110ce09dc85d8095012e004c75a8ec109721a0c13e86e707321d2213bc16d1d7e5f6c31182771d6e22f476446a1884a3acc0b68ebf005200bc88586a10fda03bcbe897db1d863adc876830d1d9209dc45ec68705163b1a3f6cebb0fda05b475f8111019e3ab435094130fe2219c3f584251d6607841c48eaf025201ac3fe803521765ec40098eb509720c4c341928104f91fb6350816d1d7e04440678ead28261fc443384251d6607843fe82871d6e12c4bed801321751a862128eb3019e3ab40f0816d1d7e1ff41bc97931d6e3ae4bed828d05023a34758804300fe1f0c462911f10ce1a0c9b444258d423adc0b68ebf084a3b2434887ed019e3ab48858ca3117a09dc1bc837b23ba3aea3f6c0cf1d5a0444185830f1d6a3aec1bd87ed2825328e1c481af1d5d22f60b68ebf084a3b2434880cf1d5a07843fe9234884b1a8475b80cf1d5a07841c48eaf0ffa044488583110c465f2485d837906f63aec22181af08491a8635097d8912b1a4491a46a1afb6033c75681e102da3afc3fe92350d223b24be480cf1d5a1ff40f0869982224b64853442fa37a3b121c4c0cf033a58840b6968484ef05b475f80cf1d5a0444014802f221603bcbe880ed1d8615242a28ec5117a3b020b6c0cf1d5a01ac3fe8dd502da0e243418ca3085e3acc355869f1d923b1c34c8eaf0126076413b87d9104622543508ebb2f263adc38f977f0d4f102438746a1819e3ab40358ca31baa0e242178eb30d323abc0ec87fd012609dc3ec88950d3e3b1c3558ec90d06442cbb3870a84ef0e242178eb304ee00a4017910b01de5f4407685471d851a66094812b0d4910be40b8e8d07121a0c0b68379019e3ab41bd842f1d763ae405e81d902ca3abc22092a11d6a427c868443f8f72020a217c037005e00a401080cf1d5a05b41bd8ebb0ffa0e243418ca31e7a0de48858eb9085e3adc21f842529fe22d476197d127063ad49508597025910be0678ead02da3ae41bd8ebb0882) (ReplayFast.packedGroup 6 0x234c1c2964b112644a21c2c0cf221605fc0be83851d7117fe1768ebf0a8e10bc03b88171d1a02fc1448eb322164afc8bb8eb51d8e134c53886830bfe434475e90b1008a1a663dc9220885f0bb475f8077017e0a2475982f9102e3a34bed910b0a5e10bc3ed92d91d764afc75a86991d861a843d08ec9201e14f475e8ec1008a29c403e84d30f723b1c85887d98d12434234cc6991d8a02fc1448eb305f25f6c40b8e8d085e1f6c75d82ed1d7e01dc29b85311d923b0404f91c88f43442c1768ebf00ee1a8429780bf05123acc17c97db102e3a3421787db1d764afcb8546a18d323b1405f82891d660be4bed88171d1a10bc3ed8ebb05da3afc03b957b23911a6605f82891d660be4bed88171d1a10bc3ed8ebb05da3afc03b910b0a6a150c29d8ec31d923b0418e90be885f0bb475f8077102e3a3405f82891d66033c8858dd52f5e05f41bc85b70b763b1429a85430a763b0c7648ec12af611ac85f83171d6a44ec85887b92442488c01e8ebd2b8e4f5c80742ed885e032c176442f85123acc2178ec3071e02fc17c88171d1a5f6c3d0416586f2033c885817f02ca45ba27ac5450bfd0e3e348838e85db0bb403986990a7213d47604699885e3b0c05f82891d660be4bed9235112a0e3e345838f1d9113d62178ec3221642fc2178ec3017e0a2475982f9102e3a34bed94071d920e3c18b868b1d6a434440790b110ce1ee425a800924410bb605f82891d660be4bed82ed1d92150444a42ed885e3b0c05f82891d660be440b8e8d2fb60e3c34588cd1d821b9475a90d121621ee4176442f895e02fc1448eb305f2205c74697db22165e2434c85331d921e8434184f51d6a027418b80ed00e63ab421786a1101510be0ef842f1d7513d61448eb3102e3a3405f82f90a665f6c3d086832f123b24257869904361f6475d831d108610bc75691eb0136027c7578ec108ba225c40a886d0576067c27a442f83c210ba421c2891d66025429988171d1a02fc17c97db101701a489a47d985123acc10d80950a66205c74680bf05f25f6c03491350a66205c74680bf05123acc17c87d904ca203c85887b9244200248fe47d983be3ab41bc977487a3010c03f87b910224aa2144c28906263ad418d8ec9017e5f6cbb78ec70e3e5dcc86b8eb0851301d488583d11d8642fc76087d905123afa3ecc3d11d8601d488585470fb10a261e88ec300ea442c1448ec50a921f66abd80ec851314e404b83d11d8601d405f97db102e3a343ec8ec7071e3b2417e8289223e010cae84289902e3a34067910b115a078c0f08ebb1d5a0a240be87b9100705fc04147d9817e205c746910b2af603b42a58ec90d0e0bf446686238c463ae21e8c075017e0c7c40b8e8d22165dbc763957b01da200c1e88ebf242a3b243ec85570aa209f47628ec106f222b4bd592af2cda001443387c32f31200e763880309923afa401c0bf242a1c447644623a1d2078475640bf817e3ada2ffc4d92d8102fe05f8622884b214c27843ed90061f0205fc3ed017e55ec88586890d163b2475f826b862245d205fc8171d1a09ac039807500ee02fc7598ebf1d720a4c7588217008601fc3dc885d2162099c06684b6882b5e643e188792d5909ae1f689dd1d9255ec40b8e8d22160c1c212886101da3ad4135830f21a23aec40590b11086224c3dc84151d7e15043d04415902e3a34041817f082a4b62212c3072af6205c746910b01d614bc21287a11d7e22d42a9854d1d863b14760871d2efa211c0ee81e304363abc75d8eb507c24b7410b8eb0884b205c74680cf221602fc21285ff10ca05fc84c91bb02f92776abd88171d1a442c13b83111d8603b4be8852f0aaa15442ab8ebf1d823b14892809710ca433484c8a0700863ac413f8eb3102e3a3488592f724523aec1bc8813888610b23fec55106225eca34ccebf1d661ff475889dd1d925e2490a86988ffb0be403797d10a5e5e0476485510aae3b04762809708ba1ff486790cd09611ff6067910b03c23ab440b8e8d2cda219443390990f86020c409817f0ff9277618f97a52f451f6618f8ec90aa23b042ab8ec5012e01bcbe8852f043e089c7588eb505ee27743ec911525512776456921887a33adc39497db07a2087c1138eb121ae3ad21e8c54d1d82154c76285551d925f6c067827d115a0f44bcd48ad83c2078cbe343d180d2025c17e852f288e447c96f803d08c640c20d3d7930aa601d4034910b1baa3adc2dd975f1d5a4b644ee87b921ca1f9c45681a71d5e026c1e880ec915b5f4418c831306363aec75a8ec903be0254bf643d19576033c8858eb71d7205bc0bf92d9071605f20b7c0cf02de22b4756416f8f7220446518ebb0fce077c1e8837902dd0f4607780d707a209f4be092d49947035c1408eb101de442c1c3827d1fda085488d8eb495775eec462c043117b03bc03f489785f25f6c067910b21ca439c041886f02fe4b643fec37902f91fb623197db2f2e159476387212ec63b2228acec70d363b2203ccebd008a156c03c90c3230e3b040b384eb14e1059e3e188790f721f9c17c97db00ee153453891ed1d7a225c76285bb1d5a4b643ed8ebb2186059c28a816b2ef24aea28ac0cb03b243047574167808a1ee485887bb05f25f6c0348315063a3ad47648095227614dc44d851502ce4e8a3edcead03be44c2351c6550cfd1a8637280971d81)) (q (ReplayFast.packedGroup 6 0x4ed4132428980f203bc03d8eb7051210c43de82ec851301ec75b8015017e3ab403c80d7102e3a34885816f051207640f08eaf1d8a4b5417687b90f8642c443c83831d7e5e24764919906f210ac89d8b14870701e405f8ead25aa078476281d91d5e005406980d1102e3a340678dd50b660e0c75e90c10e521c8428a90c287070194231803b0b7240ba176c07901de205c0418e8c851301ec75b80bf1d5a205c9c38e8c82df02fc756807901de205c74680950126030c75a8eaf276a428a03dc10b00f1005603c838300f203bc40b8e8d00d202fc7568ebb03be01ec86790e70fd605bc759837b024e0054821416f82de02fc7568ebb03be205c746806900f203bc03d889b0f720a2475e82ed007a010c7588385843e01e406b80d301a2205c74680cf04fa1a0c01d8c7308c63b044668ebe85db02fc7568ebb03be205c746806900f203bc03d889b0f720e3203dcebb017e3ab403c80d3019e025404b80111d6a3b0403d8eb1044259fc75e82890f7242c409397731d650a2603c88171d1a102c96a407b817e3aec03c80ef102e3a3403d87db1d6501ee03c8ebb02de4b5440b8e8d012a3ad405f8ead1fda061434188171d1a004c00780bf1d5a077c03c80ef00f60e143dc87c110ba21a44118eb909660a3c7648ec70e3e1a9c952416f9d7605bc759828905da3af406780951d6a089c04b8ec100f2034cb3f8eb1001e0de405f8ead03be03bc40b8e8d25b20e121c6c8171d1a0e2645e8078870b05a4850807a85db01e4176838382163ada176c289012e3b0404a8eb5001e02fc75681df00f24b541bc80bf1d5a01e407780d91baa0bb43f3816902fe3ae41c1838d070a1f043e1882310f20a3c76387292f2e0ca42b183270c6a10c428482cd1ffa541c37395eb0e910e1640b840b1d190bb640b8e8d0f72102a144c0bf1d5a077c03c80ef102e3a34034889b0f720bb4144840b1d790bb696a8078851302fc75681df102e3a3403c80ef01a603440678dd51d720e0c1c6819f1d62010c88f419f843e4aca0b7c0bf1d5a3aec0ef807901de205c746936d02cf1e9c05fc079021605bc75f85bb1d8a205c7468eb7017e3acc03c80ef112e21d40cf8ec30a6a18dc2b085650fda5e5c96f87211d7a3b1c7608ec908161a6c0b3419f821a01e20b7ceb7017e3acc17c816f0f722174858819f071e099c00c84b4833f05bc3dc885d1d6e02fc75982f92162033c761853309620064132837922c63ae20b7c8171d1a01e407780cf221605bc401817c82df205c7468eb7017e3acc03c80ef01a603440678dd506f21dac0b78ec50b6a231403f80831d6201141c2902f25663af20b7c2f9102e3a3403c853f25aa5e64437800923fa203a05fc0cf221602fcbc8817c817f3adc03c80ef01ae034c06888171d1a033c6ea8177017e3afc2db85bf0b7608ac762827d2592131c34f8ec900763b1c2a1803d0e3e105496a40bf82fe01e407788171d1a10fc0bf8eb700f203bc40b8e8d10ba3ae4140966d1d623b0403d816f0d0612dc2a08ec92f8a5f8a03cc2ed1d7e13cc03c85530c463b1203cc2ed1d7e01dc40b8e8d017e0a2475997db22160e2475d92bf1d6a01e434190d121621ee48fb407987123aec279819f1d8610bc1768ebf00ee205c74680bf05123accbed910b0bfe3ab40ec81e11d5e3b1404d91c925b23b248bb80831d8e47b403c45ff87123aec0cf8ec3085e0bb475f82891d6602fcbed88171d1a16ec762911d0c6e232c44b8ec110ea15843f692de871313cc17683891d7d13ce0cf8ec3085e0bb475f8077017e0a2475982f9102e3a34bed80cf221617fc75a84f31d7a0114205911f0f72025c00890b11d8209942a68379257e3aec1bd8eb922c63ab2279c5ff1d6a02740cf8ec3085e0bb475f8077017e0a2475982f9102e3a34bed8069221613cc86780971d82153495f80ed1d760c5c76488ab05da3afc04b8ec10a9a0a2475991ed10fa1a2476345ff885e02fc1448eb305f2205c74697db00d2025486784f3902e3a3405f8289112e3aca205c0452f31067e21782ed1d7e01dc05f82891d660be440b8e8d2fb601a48858547033e55ec07683171d6a025420590cf270643943419223201e3af2205c19f05da3afc03b8547221655ec076831d1d760e260f1977b1d89067e1768ebf0a8e01dc40b8e8d017e0a2475997db2216102c38786a1257e3ad40cf8683201e3af4022838910da4394873807d02ca44ea1c4c40b05da3afc2a3819f0d06132c22b85ff1d821c3c2178dd509e214248d2863f1d8a077475781bf0c79067e2ff8ec105da3afc2a3910b00ee102c38786a1257e3ad41448eb3043610bc05f82f9019e434440390d310d60aec1e785790a1213cc2ee819f07111c3e05f82891d660be4bed85ff1d82025c40b8e8d085e3b241768ebf0a8e1f42350cebb03c64074762440b8bfe3b0404b8ec905da3afc2a3842f017e0a2475982f9102e3a34bed910b09a6225c3e88ec7103e22a438f868922ee5dfc387840b1d7517fe764842f05da3afc05f82891d660be440b8e8d2fb617fc75d86a114e2134c76387db1d9616ec0f18ec48d430bb475f868309860a241768ebf017e3b242ff8ebb085e3acc17c88171d1a5f6c1368ead0b763b140f186a11d963b1a350c5ff1d760bb475f842f017e5f6c1448eb305f209b475685b708d6151c40b8e8d1baa) (q (ReplayFast.packedGroup 6 0xc047cb5275865a0cd4afb526991ce4d42929cfed04fa0c6cb2d4b3b8e82171a593cb271675492e37c8da6a477101c92c4155881e41c20a2c14502aa00ea093c305024d48d63a7929299d71b54675522981e65b52913c3f9247548663ab96aaa3d307ac8f451458a6e451290ac3fb2881484e30696008343076c0d044ef8a7213ba908c50b2d49201e0878806a4070f2ca7547fd813e1ff28fec3c128d147de32a94f6844b0894b6451f1807e5b8a8f5c18f2d7942ae18790aa8cbb1d9c32e51dd8a8a492a8e2c1832ce9009e0198026a37f0244b6551bb8b165bba0dcc1ed037146b636c91f0a32b18242d844718ed611c28c7c0712c91461e1fa9608a2ef164cb09517586a6574a8b7c5372ab9452e3089496a28703dc5034027803e009a89ac7512bb5113e22795eca2631ba4377855527f544be26691a4a0e7018483951298796503288ec1d92db5065e0cb973ca237018401d92cd04be1234b46510b80be119429084a6a1ef1514b60444583de4afa21dc43b088a1e2a39fc73f27d13a7e0f1878d1d3d43b60ad814927a91496305856d092214927e6cfcd2111071e0e393a486fb20cc1be50e98dfe4cd2871c15521b7125c2d650d78db2553a13dc27b0461232e36d88caa1a31c0421450c589221b6ca124ec38db63b0a861c9090e865c02860c279291142ee26187670b161702808d01114d542e6b6e85790c8d201e2a5857c900b201c87387c7103e4e5437a8804a15f0e940be50a7ac26140c07690a38c6230a2850c6ef0dd2427e18b8714a023404432350998ca65362848c10b0425421ea5591fea0d7171c08d959691b31c0497788d90d29419e1648230a0a3185493750478db24d52821c2a7205b0c6413e4ff98db248fa7e6c58b13ae16a403184a7006e11a423185c10b8e07d40c6817d24263eca7a5d06b06f922de1a288b69e87164c9394f3d809611ecb5f80a49e670e0c3a196a88d632144aef426384c61ac2790cf751f0e0dec7a14ecb8f361e2a64fc6f3193d3b263798c9c9d8f1bcc6d44ec58dea2842761c4910d013b0635f875721b53afe031948109513af601a80392a32499c2544ebb86da4b3275cc79b1f693ade202840f196d3ad62a285069d6704543ef4eb18a764b3a757d7990a664d62756c06100ba0752754d2272cd93a6613895ba9d2b0484a3c4e8d876e09d420e95b69bab0edc0bb876b04f2225c7fd95b7083e0844aa048978ece09e484395b702ee57643a3873b0e8a17142e391a30aa607dc26380ed18460c3c0428897054d355e37782f1194715448fc46298c5230a258ac08b0daa0ac255dc03905960c5c9e449dd878256d2469c2c507e60bc2432c15910c923361d883a09197590ca6e925f1e82545a462d4b520ce51ca45ec3fd2b9a0dd245ac49d277122b61fb928891571e0429643ad868e0eb493e48a98de6361a44bc06100ae066a44ac3fd24e9224e1fe824b23dd0ea61fb83472d020ea487b845490cb095c00a484797362e242af8b6a908758dc6ab4817813e153c972480f8ada407a405c309205906067a58f3303023aa2401cd310df235ea3f6c6f50de634ba3edc6f31afd1f5e57d87d18dea2b3a3decae10f4f1bcc57247a18dea412a387c1f11fed1a9e3538f21030e3a62353c18503063a52350cac3158e1734567462385fa40b22ffc79926aa531414584548bdb024417b82d12125067e03a819e8b73162cb80451587fa0d340a3927489e71d44b2044b3891e5b7a217c73d24d1105637f965a87bb0ffc9294399823246521c7cd910de6366a1c6c6fb17150e2616286ee870b00ec33182c9070713fc37742ed848a536a144c4890b59099e1fa94e884c71d1439e839e834f093ca1a416f8a6a078c44d4169863a4baa0b3c0712b7905961fb9682819f4ba497893df1a3d02fe38a85510ddd01ee04c83f50166582203cc4f9243d0016002807902163adc17d8ebb05ee3ad417e8ec905f23acc066807b1ff21ee203dc07902163adc00282f91d665e84bdd4005817e01e407788171d1a001406792d50a6a14dc03d8ec51d923acc3ed8eb90fae3aea067c00506f2033c75980cb017e3ab403c80ef102e3a3496c90a2819f01e496a807b80f63afc40b8e8d0a6a14dc7628ec90d56069a03dc0790a664b5200ac3492d3900160b3800505da1ee442e8811017e3ab40ec8eaf002a0594759807b1d6e05a41c8839902de3afc0678eb125523ad411383dc819f01e496a80d301a2033c6ea819f2ce23af20b7c07925aa02fc75681e11d8a205c7468dd5034e16cc352416980f2001417687b9102202fc75681d91d5e00540b28eb300f63adc07780d7102e3a34885816f1d6a05a4bdd416f840e4a820b4c2192235001600a81651d6605a403d8eb7017e3ab403c80ef102e3a340349091007a0014022804321723af47588379070905a605f8ead00f203bc06b88171d1a033c8858dd5012a025c04980c30006003c75a8ec11d5e01f41f087b91fee1f9c2f68169087a46b20b2c0151d72110440b8e8d22160a24758821700f203bc06b801507121ee4858826506f20594408807b1d6e446c75a8267017e3ab40b792a104c60764757416585123ac410b83890f7242c41328eb9002a01e407788171d1a01a40b2889b08820e0a1c4c2891d62205c746804307110a2605f88171d1a4b641444383812a024c0088eb51d5e) (ReplayFast.packedGroup 6 0x1be42568a1092f323b40a783cb063e01d453a937f128a5bfc1278a4e91cf239c03b80732692170a4bac49123ed244e36a84e691db2534476882d138601dc03985c30c2a4d0453f48f5817a01f2479c3c1029d20b69c2882c91db0f2c0a7482d829e2684416807700e64dbc874899728d62662416c3cb1339055e0ab9268905324a437d8a208747092c153414f93ce01dc03883a3029e20a441684e30ada242c37a88f2905b0e8c0a789e711da282447a4829874623b40a788f527620574934414f840a579c4f4891311da279c03b807500e601c42e192410c2a04bc0a7895f11ce171c39f89850eb20cfc8318829105a1aec44c84e90ab618e2489c8ed2bb6579c51748edabb6244c47689750746276448749138746270c03a8073129a25e4201839d11d21024489497980ee01cc96b936f0c2a244c87488d112f2241a4a6c5cd040a27a2476c3a32bb6270c476812f00ee01d40399241121e4b5c9b78615122643a4483897911a2100c204894c92f31b04485494d873a23a2476c9c32bb60e8c1ad807700ea01cc96b861511da243c10289e911ce171c39f899d20c620b483f8899109618e421c872714e923b696b861500ee01cc9b7835b0b3a17344f4820500ee01d4014801d02c2244c7988f2b21d2241c348868b26690e8e0398071005200740bf89bf07461674b0043a3937e05fc4f395db13860384069807300e20e8c4ba8a2f14fe1a9c109812f039606ecaa489bb11da4e9493048ed80ea01cc39f88ed14d50e8e4df960301c603841d18379085a01cc03886a70376072c4e1807700ea4d3c3a09261133e0614753837b1d410e8e070807300e21a9c0dd81cb025e270c4df8077074625344d0954912f249843a38b3a87470e8ca7194a2ac0705fc039807100520074b00c1610d4d26fe07080d302fe084c30683ff0ea244ac96b499f80e6267c7a48409137d512e0ae83ff0b5a1d1c1b849e780ee512c4f396f513ce576cb0089f693cf576ca2589f711de279c03980770ed64d3aaf3c1512481512eaed89f712fe270c0398071289623bc353812f2c0605744aa906320fe212caf38436ac0723bc4f3c5d113cd512e4bf95db13ee01cc038819b289658061029604a89704bcaed89f70eb2270c03a807102ae255419f882928961aecb4755e7881227e2a4ec07700ea1bfc380949d13dd576e3bd86d926b6549e36e877a93b301cc03895e693a7192ca9349c580ea01cc7a649c393b2270c03b80710de6274c36d84e709222712ae9c49523ed52669b2874324e5271637a89c4a1d301dc03a939729321aec87455738e8e51e4aaec2c907d554be031952ea0bf0b1493d83e90e8a0d3c0fb913d24850f8e3a483e32db13506ab98a5e971f2e3c37e8d40877f055c1df905f248301c4039819aa0bf055c45692410e8e16b41df905f069a55743a7967f1dd21d143a087472ba1382e1428e0aaba31ba437783172db155761a59240a50b1b5c24a87750f024a1286bc76321ad53d63a694f528a1553e3a7811f0b4a41caa14c09b2851545e3bf87850c8d3bfea8b8f0b01f63bfaa8bc0f301ea3f12a83cd7d0c32363aa7bc40105e54dceba1801326e53b6604880971db153a62f7854f2bd5536ebe7816aa9b3036c4da842aa98b150425b54ab87e60f92a52c76b0b8e4dbc3a39492a92f3fcc2d75493aa6a589a0a2c1450b59522e2d0804f08fd51e62cd9478a8cf26c42ca9466a8f3166401d546998c233942028ca4a88f170c2c98632a88314dc3908564a84f042c221833aa84b07ac32352d58caa4b548505413871215449215411863e5cfaa03c655284d0bfe6598d1f1a422f4482c8c788437086c17f82b6a7fb198c16186ea9a07061468153fb8e3a2bc45f38afaa7db3fb43754ad787e62b5a774c3fd1dd1405607d9014a7bb077c1bd93dd024d4d4e04e93fca2ab024c8aa400185f203dc000969aa5b303dc9a99222a3ab1d3c8ea5027a5b2409a9f4c05909550e5e1cb902ca7bf164c2e253d797221bcc5cd53d39b5e36c435e8da89b3b35c42e78d9ca78b109ca7f9260a7832e5c5cd86bd17211bc606f85030bf617f48e487430de14ee681d911ca76b17242705139812a0bdc867410f821e15f2277c4ef227259b29d2c7410e8e5c829d1c2c52cb54a8e1d592a2a7171d1c2c785912aca0f729c3d4a525dd4e0e9c18d430dfa2e429c1c6fb2eb54df62a887f884630b0c11852f9833a4be29b6c75b0c321e4a7a5cf4b086d4da63798cdc907b20f42f253598de6330a2d4c58b0b525bd498296f0a6ab1bcc40153518de632ca996c177076e4a02992c6f319154c1e7fd89b0a60b118caf04c7b981a31ea981d5c70076198c7d952fd8de6331a97dc40721fd4be6b2b8436a5ef154428352f1a916178a316c62d2ea93c8e74b81851e4543fe21b90ff21f94bae159970aa5d31d143a192e582f204b296fcc830df2326a18cc76b06314b7637c8cbca5b357849b752d58e26487a407c0b50926203a18cc5c72c460c6439f46a581ba571c35252cf8126177c29d955aa16708fc126803a8d4b1dac859975686b30374215422b84561a9413c8358a577162c5354ba18812101c5d04bad975a2eea957c40507a92f4ea498bd2a54b1bcc5ed52a18ba2580a94fcd990b9e35b2949c6f315e52d3e5a78d64a513195436c942095932b243798acca4fb1b9c3a44301860a)))) (q (q (ReplayFast.packedGroup 6 0xc7c7a344498b921ba220acc770de631e2209c3bf19e21bcc67743bf8dea0e8e37c8d12870b0fcc82f42b5858a53841c4418183020f84b5441b78aae456a0c0c4ff07061bb432d91bc82af0074a3c96890075039600e84a72d5206dc1c240e380ee1d22069ca3100ef00748b04075803a561a039c0ab15ad01c61598414805b1224841402b80920b5410c80a30f9a0ad2014c01d02b2573a00ec93f2696034c10583a32caa00a40ab80e500ee01c400e86db09224c04274401d81a60e8c0148181005a00742558613089500a606983a3089a055c1d1807700e200a41df802b052e139a015c0d307f60e8c199843101c601d4039802b06ee40d47ba82cb1ef2110c0dd8f871e42104c7a943bf81a600a411983fb06ee1d441d18453253100a600e8829030200a40b083a301a60ccc03980710d4e292a0c0c61123ea18443a780d3074611240ab848f01a60604105926883030e8c06983fb01ca01dc03a807300e205740b283771276082c14b93ef088627a498088e70302260452383a3052e01d403983bf1e99239e414890f11ce271447448e79052034c48583bd00ea01c435d86c3055a094c48048e188b211ea414c20301a50efe1298829077e267c414c6bf0d8629a21dfc25314b10e8e1d1893f11cd0e8e1df83a301a60fdc3a8863c8747238406983bd077e0e8c99884d928950e8e03880d3077a01d41538253074635044f4807101a60ef403a82a704a6245a1dfc93f077d1ec612c82f2877f1ec4477815701a601dc03889e909d21b6c41483bf0ba64cda414c6db01a60ef41d189e90b9a20a248bc5cd2cb12386069807500e20ef415747b182ae1ec403b807114a613a23d8c8ef02ae1ec4069807500e601c447083b129120abc1538403082e1aec36d86d50466245c52c8a6521a2295248bc6f3136e29a41a08ec091c3238403a80712cc20aac127899091c3034c47083b1122e1bdc4cc48e180ea01c400e802b055e0a9c36d825e8f6323bc0ab807700e213a436d807100ee138c3ac891f118241fc19f8923091e23843d884ac91c30cfc069807500e20074015825f054e0f144a294b712521744470492380e201dc27486d50eb2247c460907f2b3a18444aa892314b2253452a49558e9e034c7c088e6924752dc37c8922928b2884aab8900923f01dc038876f0d7613a2477c99d02ae01dc03a80710db613941558491049e284437e894482af24fc4fb891f02ae27a42e988ee927f082c069491f81a6082cb0289f682af055c9d843dd82ba0f743a385ac920f05741ee87470b550e8e069807500e20ccc1d148f38c064a32476c3f526f11a668588698905b14cc25840e184960f72069c0d301c220b4476935d01a60384476882d0daa2682476c9f30daa29a2416c6cf0db627ba070d65301c1053e129966681c3034c534807700e227bc273882d120e038451385d10b9e29b4b5189e881c327bc24a896681a723cc0a7882d01c2034cb518212829f23b40a7899c91e723b40a7899d0dba4d6c476c14f11da1b6c36c89f691db053c07280d300ee01c447684e709d212442bd88f31d8a23b4038807709d2139c24880d301ca5a8c2bd48f3ad4629d2476c14f1386038c07089f7268627e44bf842d081227cc4fc868301ca038c03b8075293a1c542d1cfe91f5e1a2c7f3414f8eae168c47986c10ede2324428893f13d6053c91f824f12aa247a0a7c14f0eae1b043b788c910a20a844aa891f053612b4476493f927e1b6c2d1894d11e525569d489c2929b29949c2946a927f168c479807700e2139c37b893f129a25544b3c48f12f125562e88a20929b168c479807700e2139c24886f7129a1bd4491494d80ee01cc9b79420927f20b4480966511c123ce416807700e2242c4f98a590db6139c24a85d11455168e0a7807700e241d446088c91072214437988f30b4625341d589f31332139c150829b13861bec49f93c307fa52b44db45a38df241d4460887b20fe255423b89f312de168c506848f1455168e09b85a292ab27cc03b807109c628342b688e6929b1afc32590751182227437984770ce21bec11988c910a2230441c814f13860eac4cc893f07fa52b44db82c52e1123ce485882d829e0edc0a7882d11e60f2c4fb48f3905a27cc9ae88f3105a25544f9897f129a259c4f78653272d259e360813512bf08cc91f494d905a25fc4e189f30eb21aec367876f13de22fc7fa938d13f123b637a89e2905b261411988ed105a053c1e083cb132e25345108a2f12be28ac3618134929b20b44768985132e053c14d83cb078208cc03b807109ce123c4a689c90dfe270ca0e88c514f61bcc532494d933a26ec4a686f30d8204d44b349bb94d226863798a54932f053c1e0829b0466093c4cb807700e23b4a4cbc9c312be265ca688a32933f1b0452a499d949e29d24c2c14f079623b44c28a75145e0544308926d149d26164c288ed105a270c07280d300ee01c43ac89a1133a551c102857b133e13a24cec759145626743b786c30d8228840d38a26933b26744e149a1829e4ecc4e18985105a1d6403a80710556267e35d9444933b23244288438930b23b44c29069132f4e044944985863e12b403a807105561b6c4a689798de625e24a6ca590df22832476c94d11d925e637a8a02895b100425648ed829e0f2c47688f312f20c7c0a7937f128a1b6c14d840114be) (q (ReplayFast.packedGroup 6 0x55ec3a7858b131e46ec65a8a54a2371aec32d8e94a17f189ca5e4b3b8ed605dc477957b167542f68ff84e68297052c01d42638ed20c3c1888262a02343d494d910492171aec4858d8d1a121b046c582791d2a40443a28d552a421744573490b921642f42e98af0a17b242c2e690691ac14046308957b0d764042485c6c1121642fc36090690b9a357a7dfc1491ef1242e88d90bd04f23efcadb876d228e242c55f51478d76022c85597389f7f3efc36083b7228e42fa3d0cd5f23861e828a3cfbf22370edc85ec76d2af61aec2e6911b0ba62b543089011a0223a527dfc6c11f7e42f485fc5d315dd42f6360876d20d25aca7dfcfbf069e55ec2e685d315aa18447d99011996a275a7dfc2792bb13ade20b83b129613a5613c951e97271bdc5c949c393865a025c2c6f716e529b66c686f7170926461f995fe8d4f08ac35383ef132255ec067841310520ccc80849bd8b2a29b24c8c8291d2a30b48ab8eb7118241fc353822b082626447df8bd093230b1495583ef06924fc482284030832264421484f913793a563798e94a0e304bc2d64e959d2a1a9c1158829019e27b41f783330826404616293c312b2196c37792ab049a1c4427e89e3144d3a5611586a71d2a20a45e68eb7118241fc6158fbf867e0d7c119968a9d2b455c75b822b105222fc7fa8d13058a3a549f8952b1a213a5616289590dfe3efc9f8490f8c26243a491c7250e2e53b2353ce951246455c85f86a704552f4e16283e88d4f41c406786c317a61a9c37d8b5b082602dc8085071a6a2102487f4e958456009c74a822b069241c4a9c9146a0e308ac4919157217e4d4487e88bf1fea009ca3986ff10523ebe1a4886524f606bc4944923a2ae42fc1158cb112463ebc5e65017863e5612808c95911a61bfc11988c49f5f344c37b8b571f5e104c39280b729a208cc4694faf88121d64214871b0f65248e11580271d2a33e468986f712462d5a60cc58b0c1240444c748ef8c4e4f7a115c22b2e2110562078ff521be41c430a83d5033a4f62115c8ef082a08ac7d7820b18313ebe105890b9a1241a4a47422b882a033c8c388ef121608ac60cd06920bd08aeabd86bb0455242e20a80cf2af61aec8c388ef045641a488d422ba0d218443a783cd0b161d9c4eb91bb25765b140a4906b196a3e1c1158fae882b23bc308918712160fec20a8c19217a452c20786f317a2405ca3686fb033a04bc5ad81d5016e104a8ced2eb2361306610582032235242e606890b18321bccb958cb2a30f23bc8bbd7371d29401619987a928713f5680280b71fa923beb88921d11de1744379917691df174455c820511dd45dea328205157945861de91fd1dd2092c19981590562485404651579a2e452e3798d20a293080ca885147ae4a385a75bc76f21fa1d646184c2f8642561260ccc31185e43fc60c4c678e221c4c0764c0d981a30646068eb718cd31ee38892970a9a487a606cc7b080a30346185131ad8e3de288dd4911a2943b6196833501d943a606b831b011a0aaa85fcc2b217b1bcc6164fdd83560cda7ebc0471c193f563088a0b0b5616448594f059fae3f54287850b1e093f567ea85171e113f5e7858fdd0a223f5a859d60b03a940163088a0b0b5616c42c8858f2c164012853c15d278d41cea5a82331fe5417e3618abd0ba6342a802d52f094d3fcea6784ac8f9b10043e6490b98ee3454658890b18553ebe1568faf05513fa69de82a69fcf0ab415480591f5f041c0464f95abde5ae274ac61102ba3a542d54a478672291a00ec01d2ae53e1e00e954e9ef30074a4b4f77803a4d4a7a9c01d28513d3600e94a49e830074a3c4f31803a524a0a2c01d02893c8600e94669da70074a7a4ec5803a4c0a75ec01d20e53a5600e938a9c2700748594dd5803a49d2378c01d0de11a9600e86a49a8300749e24cef803a44c265ac01d21d931ce00e90a6888b00742224c23803a446a45ec01d11792cee00e8dd4902f007440b4a7f803a3af253dc01d1d2929d600e93d494db0074ab74897803a225a03dc01d00f529ae00e90be94d300749594a65803a59fa13bc01d04ed05a600e816894bf00749f54a59803a384a52ac01d1845294e00e925e949f0074afb4a1f803a287a525c01d28a1291e00e914694670074b464a2f803a5b92515c01d2dcd289e00e950a866f007419b4a21803a58ea508c01d2d4d283600e90bc94130074b3d4a03803a5a7a4fcc01d2c71232e00e88ca93ef00748c349f3803a581a4f7c01d28e127ae00e917693d3007463949e7803a3e5212ec01d04b9278e00e91cc93b30074ade49c9803a57322b8c01d0ae1271600e95c68adf00742b749c3803a55924dfc01d29fd26ee00e9504936f007493349a1803a452a4cfc01d1e81267600e8f7690c300744304999803a4b9a4cbc01d257d264600e92e0930b00749764981803a48c24bfc01d24a925e600e914892df00748ce4967803a47224aac01d2395253600e9156849300741244945803a4012076c01d01d915ce00e85728077007401d493f803a3fca49dc6f519e524a603b9242924747f448fc5d11571245e37b8b5c92031bcc480490f803a02dc89695a7217a07521dfc3bf19e1242e202972a92030efc67748efa8463422474c3fb0c2629ba414c82911cf1bcc37d8b5a90535b3c68947cd816e0bc2353ccb30d8632d2226c4350566) (ReplayFast.packedGroup 6 0x45eaa52c037095138e671c94a4916b5cdc0ae88b49a1b347c679855f1a19542e308861309454f9e0dd93e6aa0b24fc2d65503a5b61bba0a5cf51013e11940a554ff8e825742206c9b50819052e4e4814aa9eb183c29554ed813e13f433e54d993c65362a70c1851e893f6ea7086890d163f6aa70cf9f0d0e3ea2821c7991dee410aa6cc57f0ddd534e05f86eaa99f140437454cb862e0b2aa5ed4b1202602fc3309030a9631bac376809f00ed529681f837687db3dd477582d51f2d08f61f6823c821f151c0875043a086115245ac4891169052e0a58370a1bb03ac86e54a3821a15eaa4ec6dd0ef9182630496a30b16275c3b191f5099e41aaa32d46519f523be3b5817711dd525e303925ca927294ca48c9c51f652e666d686f71731523e250815b11e5227e44f876ea8f3532c61e5471881e4bba927d3990936493c12d8f78a8d71db43ce54678b06530a8afc4010e9a181c8af542993ee50a401d545181f201f245ec245117951163e0882306552ba68ff9434916b22d41b84acb95d2157c5655441898e565aa14c1af03d23502a13d12d13d256e23d4c1a7049e0bac7f687a90db60aa2a11c7570f65507622c8eaea7e312849464bb397662fe2975c74118a212f44e452279fda0a9a542caad0df62a123d4c2eb05e63fb43d44a0981d628228f2c0f123c922d63a388b486e71b6c1b947898f124baa884c6532211098e18682629f5f26d47d7415f8e82057a74ac6d51d291abe3b386aea3d303eca204a7f806229fa124d737049104862d28120856b0fcc15a442f8dae10ba76cc30f284d355e3cc9226936f04348f446578cae26da402c0931db10a262c782888f570be440245ff9aae1baa1dac3b50bfd01b603687aa942358c450853ef80d25942238c03708e14bd601f92f49f9b1d8c7e645ed81e617b28b5c54122d5059e02c816694bf026452f4a0981be28228f2c04b23c922460ee8890a7d71d0caf24c738b2631ca759c0451d5129fe0118a7e90df061c759430585f221ba136c30504d94f7e08697288fbf061c3ef53d996aa2d72513d503144d097612e92e0a5371b3c94d53c587e64f12554ccad0ba22aa29eac6f318b14f1682294d2a767018c25553b18ece130c2c59596a74b1d248b385a52c7d4e5e5948fd080cf02cc033538b8eda4e1657386fb15154c0e1ff95c2a5cf0374a6c4f5184a2018c1bb4b3b806e131c9734a03898e314245ac34b029622d44e4407580ea0fc4215467d8782272433e43dd90c20f92070c0e107ba3d441a58497167511fe304930282e7551c0b9847f0b9a5c8a33eca03006a01d21b9c2530cfa0f041b9814311954e066d386bf1b5919f63a2834b069a267c33e529d85ce4a725f3ccdb0d7e3382456cbe715e1054e128815311592c561e0833304962c52790cc4f0b9a310223fcd8d0d7e364a00dc01b10b611fa62dc20f18aa1afc62d41738ece130cabd86bb2abe548c2418493007605cc790537f97ea3d262e68be49d4f3d240c28ea6a6f30be4b4d535d83de44f29adc66d2d614d4e2618a2ea6a306bc01d534fa7ce4fc49a5c1ab058e03b29a4c85129594d0e3ac875718a54cde7f682ea836b06d499b85fb0e8e57e299bc1b50bf94cc642186bf15cd365e6b285d115e935ae6b585cd1b2d2b9ebb08ae6a6071d9c261858b20d6275a976d2e104a2090496b52eb87ea26fcab652e78b2a565a628c747069a565a622cc510b9a3112970c3ff23f60ddc0ac89c8a5af0ffc01489c906e14afe0fb81f30b853a7e2a18e9e920f0f1458a46a78eda1a9a124c61102ba57f448385ab0b220922959c6fd15254a6e329961c93bb094c4ee52978eaa1e42946c48d13b149d6200925ca4db0c441545269815e14a2933c8430d822baa1c3c2b1070e0aaa92fc597228d495635d91daa4831bf46784b138dee2c4a918c6fd17b5446e65e86fd16954156306879b20a9359e88d91fe841f48741074c8d991a359a575caeb1ab2174c56c521d8ed61d34abd86bb0caa48fc8ed9173284253748ff8a6514d2119c1a795d0a3ff0954121803aa39b165c0bc85c68243048467451cb81ae03ac2bd51c981160edc158518780524a8a8b9c74d0caa56fa8abc6fd1a592ece5d984071781452eabd86bb133e294c33c4145892a05128a3c76b2c5d446e23186788cb307bc8b941458d765864abd86790e8619640a249b7891619e2340c681091626da884c657204d428e92488ec95cf2b9c2e68ad4a0c312144ec505f8c021e2a826c58b23ea275c80793f294ab164c851422f845e1bb23d0c74f0e91108e210842301d9057e3a383950b95052e0af814a8d5f1d0c2d986ae8cbb5bb42d5420f8eda1e8432e80cf209a1afc361876d14aa1afc361820f1919413632e87a10eda033c35f86c30eda413452acd6723862952826c6c30d7e17346c94b3b890a00ea32ec7a1209a2cec361827922362af42e8865d19f5413682687a12236080c82f504d8f4255ec88d905f112f0edc44b4a558df24132485c557062203b2107c6bb02ee0edc0458211041e07fc4858275073a576488482ae921755ec35d857301da130483047a192161db452a80cf0f4255ec306820515e217446b091f513ae46ec24281491d89385e2e88af0957305e47a647a194aa1b04485876d019e081457785d10f412956485820522362ae413c865d0ba2385a32ec6bb0cba))) (q (ReplayFast.packedGroup 6 0x49340e293c916c9071620989b5069249349e3903504a6050c3a88807191e11b41f3934f038a070c2a59148900f53ac20993c70692050c3a8879d038a11b41a48751136a14069768661206a0944120944e838b07141f3446da2fe0c74a4644138286104c97684bf0c2623aa209c46d2792104a237cd5f1aca1c046b0441388da104c45a846f0dd113ce34486871f55104e23686610dd213cc3bd84f308ca12ec36e841289e7119425d8501045613cc27084e7021215ea279c465097608ac0a1879d0a02201c1258ee909e6074c17982a32602138a403c46509762d92236c143100e22d42368613097e4bb42318eee88db11b497688eb939a23aa25fd7352a0111b6403846d08de22d42aa94eb214112ee12986a288db12ec8fe8751100e22d4237846d29fe4a3a25dc80708de277425f84ba93bb201c231944b2a2122d604f846b25d9201e69c89dd1a8646b47778f51116a201c97684a91d465542403c039006e11a42418a6f0496509c40384ac9ddf184cb1995a71d8f4bb43308abb95764baa6a1c14313ba1e747ff4d3993ba027c27e92ec991f035c06c871493bb323c8fe89dd16c9323e69c8c8f249934e6647908d23f5323e3a08c5086fb1d743c8837d11ad31d67638db098230b1c97544bb88d612ec8504b158de61be46a44af9ae4635b2564cc8f2b5e101c2048c1093a3027406e903091d727444754a6f8dde532c3744a298d4627a4ae84a0394de45e4549425d84ba4f4a4e4c6f315d5270e35e8afa9087210c57c49bda14e1bd43798d4292df2b2437a86f915e119f630592c6898b1be43798c36881b1d0450143f7820e0bca1ded06b08d6131426390a082cb0d244e48abb02c90eb607380d5067505963a292eb1391050e0a1821102c9050e0b28c7502850dce69c85cd1a5109769c086c10d86368a0a9cc670d65050e0b283f7077a097483d814323de09041a3889302a6052c3a883ad1d1a15fc98193d684bb09740b2814b1dde0dcc1de83f706ee3ba40a9867d21d653b45b2425d881a0da40b2815307ee3bbc33e803702961d444de84bd049605940a983f71dde19f433080390296022c87594ed08ca0974271440d8296059404583f7077a10341998b15266e0a9a206ceef209e1d043a3816502a60fdc33e86610072052c04587512ba253b4235846509ce138c36a825da39638e20b2c20b07ee0ef44b783711452092c0b2840d04a209724b7c96f1386105c9f353d7a0624ed6b618f309387052c514824104a225bc0a389c3083a4c0c125857f206215fc20e94d2a607196c74a49c392de1dac0a38a2906d2094412583bd073e0a141418ffd04ea09e44e180df0e2a52c285ecaeb0de62b9a818c661296240c438a49c38482052c3a889c314d242f2975c4fd0ddd4b868e18b64a5af121425e84e695db174457650eb8cc243aa94fc1c90a554a666c78af30b9e358a4b7c14712de29540be8a29049610341208029029612f494c83bd27d6170c3178505214143ae37486ef062e540a4b7ca2904a23bbc0a3807712de052c25e90a503f6170c81990eb299d4a663a88a2904a209041b48eef2a55485e75a93b49b3b367457f5161a53e2bea8a4cf5716c943762819216a14f352437c8da488f311e46b6508d84a62d92821c6c30d822e3e57785d11abd2d965c786f70dea1bcc5b24b8f971e1be437d8b689de74f5c765c6f714a31bec6d24a2982960ef452896811dde28a404392ea9c730b2ca694a2982960ef4528968106960fdc1bb8a2905620a9c36a8fed04fa056418d834d296128a60a583bd14a25a04777903506964b84198833314521b5425f971909ce13a4241854b260129be37b86fb15e128a616583a98e8a534a1b7cc5f0edd0976975814a84b34ac4046805506ed052e1de820302960fdc71c415d8d4e5c420a5c3f70ea2052c3068eca8297052c3b583bd2d321d440b28f7b2a221e641d481cd0879052e10583bd07ee052c0ae82590a2a28a477989452b6a47ec970846304af1d04acb415d9dde052c8fe815d02950916970824504ae4b5a0aec3bd07ee4bb4125924d0666458401c80370b2a1d04821414b881a0ef40a5825d00720fdc4a2820302ba0dbc1299253054d0dbe1de814b081a0fdc10181fb2a72081c198908d01da1d04547855318a1057601b87672881052e20683bd07ee052ca9b837106de051c0ae815914de01dca88815907ee1d443b187490376088c53d4a6f877a29bc812822a94df0fdc1de814b06e205640a3840d09f6073453744fb8ea21b7c4de92ec8297080c1de814b26060d2c1a4834d0e821d1c853840d077a0fdc976904306d245240fd82072a7213eca858a6e89f71e6422a874521ba13ec23594d889f700943a287410e8e11d42e593cb0c66181c27d951aa293565c26386dea087410c15395970d3e1b7a0a5c34b06921d143a08747077a0fdc3a8944b02965742853c40d2532429c8a483bd2a6e0a5c981d0252a2145262069299214e1d041de82970eee4522853c3bd07ee18440ae944b214e0dc47a888b5094e11941988339069a4a744f590b2a5330ef41fb93032b6a0ddca8887990ea24a6292fc03724bd555e77e952aaa3f5784265951f0b89553e85285c689df14442775539a14a58f40be552b8cb6513ea2789bd00754c6e538931b24f154863fc90a0827b044c09e95eca46b196c91a551f81d2) (q (ReplayFast.packedGroup 6 0x94c91f86bb01c200540a78cb314da43fa070c03307860384033814f144a12ec129923f05420f041248655100e0ffc48b87b10a2a28f493c90a101d2155cae240e182860054033814f144a12ec32a88070066094c91f82a10d760f0462f876f118220e443d80e102ca0ffc124834b0f6214548b884ad147a02c415984a524f24284ad684670aae56941a6825711290d361b394571a0d0d2e91f86bb18be1dbc464885104620c84606843484632a5c2e88b7882cb03840a1803300ce289462f8253247e1aec3b788bf1fea230441c80150542053c25d83ff04921bdc0b287b1095a28f493c86ff08521bd41b84165962e0594038842882cb2c5c9778b371fde2c8a070c14300ce053c65b81430066019c5128c5f04a648fc35d876f117e3fd400a814f0976195440382a1078203841ff824906ea1d1c3a0834d02ca1ec451e9279214203a42ab817d0b9503860a1803300ce289462f8253247e1aec3b788bf1fea005415084bb029e018c124814701c2546425681658dee2c5cb7d40e193d249e437f8c0d0851005603384bb04a600cc1e18231002a03840b28b9b11d6122c37e8d4882cb038403380330782059457e82490ba235ba0b2c14300ce12ec0a78253002a0fc432a834902ca03845128c5f247e1aec3b78cb3117e3fd4118834b11d6122c23292790dfe1bf4a398c368697018c59294730dfe49e40a389e881c31bdc0a180330786019c51284bb0462094c00a83f10caa0d240b283c1029e48fc35d80e116b9092e37b8b9681c3018c48880e1028e00ec245815d8dee1bd45b640e198be1dbc45f8ff500c60d241f8891101c2057421486f728e6100c1f386f5023a2c6c245803a82bb317c070876f11922144031834907e21bfc93c89e9023a0f9c201949481c3018c1a483f112220384214840307ce047401d848d1551038638086f71691019e033815d0696092c1fe89cd01c10d2e03392e102b9021e37d8cda80cf0d2c033814300660f0c043824b06ca0dac63a8c6507fa1d6c2198da519ca31846b68ca50c962c541ea846f909610da1eac839116e5bac1ea8583056606747998d8488674bbc46a88dd107221449b48ec9295a1bcc62b436b886636aa1b2c08707fa092c01983c30696019c0a18c5f06ca09743b788c1119220e4428836b194e339ca568c6286d70dac64f876f119221444608839295a4f521b5c6f319bd0d960338c5f010e0ff4125834b028600cc1e183c106d60f0c1e08143191a11bc1b2876f119221444ee4a6d880e102460a49ddabbe0f0464585d1154d11be5f38c2118de331c66d876f262e103c1a2864b117e1bfc46887af25ba18542c1949919a10dae1b586c10e0210a43798b2686d711bc62f876f1182232441c885106d61bcc62994ad19310dae3798cd8810f00cc1e18ef300660f0c1a5806702860f041b580871726369a237c3650d862e3a1b5c36b18be1dbc45f8ff5165210a423789d18de61bec54985d116e911be4e8846f25de385a475c34907e226d4019814306da05640a3802900ee05921a5c033078608c41f889b502ba050c3a8834b11d527465c686f71b3d0d2e118834907e226d40ae814300660f0c3a8836d02b2051c03b8165069600a22fec6f915a10dae8218365915a174457c434b8bfa1e749198b6484630d240a1824b058a4f0c19693c482cb419c164826f03dd021e37d86f31739019e019815d04620ffc033824b06ea0f041b540678ea2019c120803306ca3bf4128952a80cf2744118815d0cb62d941ff8375069a0d2c3098abb29fa059401d808700cd27463a8814300660f0c0ae823107fe26d4475c015048209445b292332852144c3ce436b8e82130c62841ef87ca10b41f281ef07d508c61b5803306ce0db4118875102b2555a1b5cb65028e0564019836b02ba0f0c0a187510c261e2c77e879d0a2600a413988b58daa4d4a0aec03307860572403ca71230a1ba20b2c34d06961d141ff94fd14de13fc0b242318cb609cc1184501a1da0aaa0b2c3ff02ca017c859403387fe00ca27dca6d077b1bec3798b8686ef198c12c437186e2103c2048c6886e3303c2038c1a86d3527c295425993a201da0e2d51b116a42ca019c033206a094c0e28259069249344da85fd25d909660199035038a094ca06815c80670714aba850106d247ec129924d038a17f41b491fb04a20dc40a380330286094c926842704b213ec067939686d31d14b6192ed004a1d043a381c50c1a201c1b495b506ee1d1c3a087452d860ef4976436986d2092c0b2c34d21660594a8d88b5817203547fb45fd96ca144e24184fd0ada5d4a280d57b25d9103657d86f7152909663a88259136a0d242804259838a48e4a0681430ea2096492691fb251e0dc4512824104a2103428992ed01a2037419d85fd098622d4ac445fd8ece553c3a186b512720a0c25589350455144e019952a881b09641b891fb04a209045128767038a1b54206809d013e037406f85130d364b2a289d40d2a9e1d0c8e38e0a881b1d44a954259838a08143b385fd0696050c20692ed0a26034426182592e3a22d696492ca900f1834b18920f0c4e4bb423585c08bfb071410285fd081a4b2c97645fd838a1a6c102834d0e8e1d9cacb45138e8e4bb428985c68b3306cc30385990a0a17f2236c46f15f21b0c893441381d652320e2c413206a094c4da834925da) (ReplayFast.packedGroup 6 0x21600e81770ed648fc1db86a30caa1d34042834f2bb24e94148819a86e30074560837089331bdc37a8b3e86e308143518911003a005445e8371139a12648b9899e8933183493a86550d46201c8298ce90c8222da1b8c655122218343a6917319d207f4104930f06e2121c24c89e72a4242cc075862b0f063ee21b8c8072a3242fc1b848bd840a1b34b338a6d117922de20086551222183485f8f5b21661d1c45b4085aa32414c1db834b1c7203acafa90a1054e02144f44acf8dfe5972560c9110d4612868b984a095531bdc5af4a898dfa2d6a4f9c27120cd22de3a6867f00be3cc2422c58b091a451c250c4a1091a524a417c6110042056c85947a98d9e5b8213dc35104f51e262c5876b02ee550236dc01d0caa1b6c351848d09422444a4841c587f6071236dc5ff0caa1a8c00e876d2cce50d41d888072a2205dcb7985c30b26588ca7493e324f118a637e86f5173917fe3a6905482bb100419982030f5100760ae801d0d46125461686f518490ffe097898e82bb00740ae923f0db61db46134345962a0ffa0aec6550d46007400a887b0e9a4154314878902ba0d1420085ff05661bd460d8ba5181e416461c4789803a1b34b338b15185918a63a69055122200543b683450802500415f8205079a1ea419a8c72868b007458a815d98821744038c2051541007600e86a300e2244432a840102ba13ec45b42678f3a480200ec76d002a01c4366815d0caa1a8c20085ff0566007443d82672cce2f2c19f87590ede230441c8c0d07a62112133c07102ba1a8cb3381a704062b3a0aec071003a05743b6915e82bb01c4488833680e3057400e875910f61db43ce876f068a1844133807126ee105609789d6868b21ec3ac876d0ede23244289667195e51946878c2f27b105761fd86a30caa48fc0ae83452cce50d4560952115120dc407580d901d253eca8c947f2b82542422993bd0c510d160ae801d0d4619544889667286a548407594d305924fc456889f282bb21ec00a83fb0d461d3499c8345286a2b043c486070eb21dbc5769377025e54c40ce84150eb21dbc0ae88c1107243c423c44158eb21dbc20a88be8f1350d4b3386550d46414ca8c8e3901d60cc496a89e900b218a622882a6868b1d341fd86070d4606cc2cc952f087a1e2200ec01d0e9a18343ac801510f61a8c32a86cd1f021dbc45f882f0c52599ca1a9521100e30341a2833f0c56517245bd38f25190d166068bb1068a18aca2c462990f61d6400e860d0ede2324428874d08023e044e686a3122200543b696670c5208141e687a91552405c44a4629a91e4a3200ec74d20aa1954351923f003a00543b686292cce50d4560952106e203ac06c9519067641a41e68fe88c531db4351801d07ea2cb4b3390530d46599c32a9435100e1d3482a860d11d622da00ec0150e9a415448886a3003a1d6443d876d0ede230483f807120c604bc5058b2880e321ec3ac876f117e3fd44608839002a50d459a862900e22c4a59acc0b00e22ee2596c6a30942123448889bf13b21954833943515812ca63a689110d46007482a86552cce50d456090532a3238e407595f525aa27a402c82a7040a0f32038d31700e25baa591c01515d918a65dd8bb7271a2eba00ed0550c1a0fd40d985992a5e26ec00e86291a812c5e8348abc866f295490a8607080243746398337057e0baa4f9c76d27b22a2c24c848713e52bb65769231161d2c5637b86f516352bb637a86f716092b4637b9464959f414c32a8807116d2b0632a8fed24a609bca6948b78caa5484074817d116e170c2ab927895770fcc16285fe952f1d9c525441588f20ffc20a8d4b0dfa2e72544d52106e203ac11694d294db1bdc512c6f516a127762e68aec939b0b0ca0049b58d36172493c48eb8f1608143ce48bd957a174467d48b7aa425b5c07495c4912b33fc2e88ac091271e6c82f47efa3261fba43dc6bb247d180630085f8889f0784227447988f22cb437a8b388f6b1bcc65e44fb858617fa124cef309f605943da85cd04911ed677984fb02ca17345b9421ba276435410d47b18b76138a35ccead2a35145645e803a897f017494e44bb897634a437e8b7489771bdc37a8b6088f31bf437b8c82886734ec69585cf159d0d163ac83450f690ffe59286fd186d0ff637c8d2887e31be43798c8287ab01d45b586f517350f0e37a8b62878315b475a43bd893e19fa1d5c0d101190dd6316857286e338e4075952086cf304c6d4434b84e209d471c425988f23522129cd630b9e363a128c6eb0dda198428340758dfa1bdc6a4401580ea224c00a4241807629ec08d85c482b349ec0e188d280eb01d412980150756050a0a3c1470dea4aca0a3cacd0dee2a220a1c34723f5021e03b8abb007501d600a80872d3200541a3808702861d440a3876904f252fc1cf81f30cb61d248ba92ad0b6e1ae438992e700e9051e00a8347010e1d440a389b5206a090412893b50cc24bb20a3c015010e2d941a391fb04824a8c0ac8147069624e412c8abb230d0d9663386ea869b155c850434b87fe050c30984bf1d8d095e62a86c118a5092637b8d6082cb1bcc1de86fb0b9a2dd20a7c14f0de61bec59c414f966a1bdc64d40e18ba6364a043c3ab0029019e03386f7010d019e5a586f3168d00ce32d94a6802b019c01983c3029e038468f80e100ce053c690814300ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c42e853f2e824eba174c2e90d713eaead48c8f287e1c52791c2bf05e13a6e791818703063a6a70cce1903a93e0601094a49ea3453c2834f4f8a961c52799c60f0b613c8676180849ddf093c8024ee9a7320212764c0350042097a763cf9f0a7e3e92751c20f08513a7e36c952c9d33153c31949398f3242222d4c1a70ed6507ca3d8789127205dc5c985a90caa45cca03880700be12944f4859502e6172a49cc24f283e069c3a6900504e209d40fd9215016231cc92f893914a60e547984e1983ca424269cc76b1a71359e256862a91b31d6c46c4b118a96428224cc499223528ce1a98a32939b2c4437b8c088f532aa46904789a3ee599c8b9848723fd180e32a94d28b5316a430187888ed31b3c32994f304f258442aa8769139a291a3b4c2790ca61da43a686cf22ea58446b387a89c2f19549b24cef8a9a33ba250c4a12aa9382e3b286cb27264dc4329874b04f24ccc8ba8dd588c647fa680cd170c3234026b1c1371ac13526afa94bc9a87070c177436986d215d24e6c41f02f60e72039c34f247a49ec2108661139a0cd403946618cc206bc03b8e130162234a69cc3532c5534ae22e8eae9a4f45d401d43b5869e105c1f783b49a4706f41774cb7996e13ea673c61102b654bc2d64cdf86663bca65bc15b21b505e60bc8ec48b6300b44ec849d02b616c2253d1ab094e16b264fcc090d7a301260dc34f24791cfe9a6925f2a5a10045c981770e96327c65b87470b2a1cfc798828b1c26306a65bc177193e49bcb798a7102e5327e33090269937323c8ef4c6fa4e613fc0b94c3180c2097a607c4f9045d29ee27c8422829b05dc3b586850282053401d8a7b097a171a5c9c3511d312d2e1a789f295a352c4377855102d1238670c88e082af0b0c0ab4a338b2e4b9249cc76b24be55042ca803a8d5f05dc26189b128ee164cb1193e30d5d1e26b7881eb0f111a96058882e86b309e40bb95b72bb23fec3168359112d0c6635284bd063120d620b93f489f7418451944c58c2602cca19416582ca20d420084fb106a05943328ad1127256e427c81fd098920d664d91c31069274632d8c67294d272630980b3286120d64e8820502c913ee3a7802d0c7a44b4adc94e5013e13fc4ec823f0cc613ea262c97f21da1312385c25f0442464227bc3090e1502b681486e90dde02b47bb434d835e0faa0b9c34d0dd10596332801502ca1a9c3618173196d12ce27e803a82e7199400a81650d4e1b0c0b9416582ca277427b95010cca2724353802d0c26123c41a84b31696056c3e682c3127d27260b289c8969708fc1268fbf1c25265688691f089ef327c4e8816582fe14243328165016e2e4c27b81512a8e2d2a27bc40113ba1db43098c3118de13fc4ca84f714aa572484a879d1baa06c460784ad1a1e22b47094c318eaa30c2637c9dd0ede230445f88c920fe2144379937f1e4252d4839866719a231bc663858325fd2e4e1668ad711a60a4c14b8295172505968348164836f0fd46468743036d2e4e75589891e1d277600a80e082af181ca158156915b13f424186612a750fee4ee950e81c3082c1fd86bf0d8619943538203172603844564cb7a3862baa657c4f90a965d4a653c54b0dd1131615f8f4687f713141fd8c9fa386326e33286a6988b57bc2e243fb8cca13141fd8c4498631d6461843fb87f6184c10195811443081c0fd80b7066650e47a382bf01da13e4ad395b90ace28849e494cc94db29b456b4c99a7921bac164803a991b13fcac841b78c2613fc9b29405036606d40db4c4584160592568c56d0d4d1a863b692a10d41131659490fd11820fec622833310721994262899f026a08cc9e18ad105d5309e61389f6991757bc0be83572cbd31163328b64965f1bec5974c31988a470c6184c7582d226743754c6988ee19c2631cfe50d223eb205ac3f3058a4f0c4698b63013202d44df8a270826297a628c6f317d930e64698baf016a26fa617c2c503dd309e1648a26984352d45814c1b816a0bca608c60b12723e0439d87371821305637986fb161d241e1e2808b06660fe41758907244d304e37f8958959f4d9c5678f4e830313fc1c482b50e860602608c2c5247a504c95589e2981f417439c873726ca49cc37f8d2295a30acc5684713858a256438981ee97cf1d3c2c592d7285a1d9c81790e300752f663dd8080921f0d544874bbb8d0a2afa5dbc34f175f48f4a6093c2974b1bdc5844b9397262baa12bc20f04ad2e4e2c589b12762049491a4b8f933e2e3a084c08b02112e3e5fe86f517b12b465688b28821304242bc416d863605b2487c66320cd197e200890e84f7197c13d4b8d8cc230425b1c66125d500b62c7802c885f10bc9424b61802a5bfa5aed4fd13dd2d2e2008fd496930c448744b47802a462a59bc1dd259d05b62aa816c966b0c2474f48bda17641320abc8bd02ad06060c09404965b03ac96a46f181b21bc20b3c48502cd297e0808a5e96531be43798d4a962b17446934b138712504c2834ad1898a1bccb7592de94db0b1415a95d5132215447ee49cd858a490c8228c6729a5267e37c92a4917b026c04f85fa916f192ca3346db87f64ce2315d43501090dc63b581790b2e5502042d667010a2b0400e40858eda0dc4a88876d247e1a8c32a86db06e21e7400e808508021b34a009275292e0afca90908b076e56dc14581d129ed) (ReplayFast.packedGroup 6 0xec404280392a6a38e41c88eee826304542ef8890804704c452384c1066602140e0819f0666021401194631c710706098833918e602141058371148e0ccc1d88077033e3d6c39c8747276a09c485583a482630ccc098419fa52a153c1174131883e05ec1d880852912585c860834a810b082c20a834f2e623adc7db82c7059252cc20b83b503560214098921d019e15bc456807b13bd04c60428613296606bc20a83b107de0d3cb988eb71f6e0b1c1648417076a10c409884550efe081c0de876b1ea614a42958f4f0ace29a493c86df098904c60428613076215641d14085a96606bc098841507620fbc1a797311d6e3edc1639327082e0ed41018207037606f40e083a31ea61dac042819f243a275c54586fb2531067e21882830ab211543bf8291033e3c1413f84c119e50a4677f8421052216ac7e784a11e1516ae6868847098216ac7708f091e0e0014748804d1d5116ae2d882d9009216aa2d8cf8b1f123f5c79344219fc23c3c7e484211f2115661458e6b08950a0e7a7900d0a8e156213fc27f050a0a0c7ef8f0f1e6a3f247ec8eab01e63aa2042cfb7058e105475b9327010a3d3c93c8b648ab3518c3744085841e0ec41d194b3037a105c21880851f9e3c2c7f08285051612867c696f91f8902161a7973104064c9c7db83b5082e0b2475b83b1082a52cc0d781bb037a0e8c16382071ea64a0410785590dc63ecc2508085270915662d88559098216dcab88cf68b6316ec2da9571094216c41458fdf1e1e3cd47068fd88b6310c477f86e900ee00f426282910b5616c47e98f932df23c422d8c72115d516ae7528fc11d523f0a262cfd11fc63c3c7e4880b1f21128600a86a11e0a5a8433b8fdf0a1e3c3a229c62916da1bdc6a5442185b2211a20ac42129660d3c20a879b27963edc37286e707624c9c20b83b508a6080c0de8fb31b3a2a2c78184a10f1a3e3c7e382d91e1912867c98fcb05b23c42229c453082910867db82c9296606bc5328131082a1e6c3bf86e707620d3c16383b504060e8c5068fb3276a54d414284c5242e544220acfb707de1b941d882c72966105c22a8a0d0672205c1f783b1082e1154a5983cf06f207041d18fb5051639b47348e671cbe39ac38e83c98612150c890878d0e190efe0b985f687471dac41a42ff85fe1aec1d18d1f041e1a9c91f82330e9a30b41df905519663484204801517a20cfcaf443bf9a160e8c68f94650746347c2e98b1685ff34841d18d1f077e32cc0a583c905fe1a9a1e4c41519e20efc659814b17a20e8c68f90fd118241fc1e4823321ea31e43668a88882b0efc659814b17a20e8c68f90fd118241fc1e4823321ea31e43a686131d72342c460907f21ea31e41d18d1f0caa06dc6829475159d0f261df8cb302962f441d18d1f0c560f2463c946d025e4e6467d85d104062af21e4c3bf196619543a683a31a3e18ac3098eb9121251921dfc3a31a3e27d41df83c9080610242038c2d18f20d3c1fa83e52cbe06bc20a862b09420b2421044a1893e1a8a210ca532a2a27da20ac403080e31e41fa8409185a0d3c1f2822113ea09543a686551e610f261d190ff1a3d0efe1d18d1f0d4e005417f43a387460f2455e85ab19660efc39f860f0942344c4fa8415084231e4119823716b61f3416085b08e7f33ec3bb8d0b0792173c55e45ab91d20efa1e4c73f185a0f246598d2120da480c2d5933c8e7f128468989f50776346444b86f911ce1cfc6784d198eca4912210cd210eee342c21084372bd2212439683411fea31e43c986150c3241723bbc4a10eed24e636995e08eef591c41443bf89420efa210c4a1105234843bb8c2d081210823bbc4030eee31e42508d131836239a3bbcd21080e41dc65944a18942435c55e45ab8c2a34843c087971a16186468287630b26170453885f689430e8c8278d0b0b5627d42508d568b5734646908c2d0eee16ac2048cb30f3257022d5c33f127242242c58cb30f0216ac097954a8eef30b46908d1919f604dc3b1905319661b643bb505da4d63412829c33f0812552a827cd190db21df220acd210682101caa5813719f6184420a4d578b9e33ea68ccd1925122d6a68ccd1907962af268ccd1919f6173c68586d92d4534662dc92408cbf162c3b195552ae21234a8f906a8843100c6ab8cb2882b1054aa443a3802a2f4217fcd211a261d54107876f11820bfc68c84210df233c217fc20f1a42344c5e886fb16b627d432d83a319e202dc17f82331f0a31e460d9413130a2b5a210cd130c9634845e886fb16b6083c44e82ff04663e1476086b70ce231e419e812f08ee48f4210865e85ff02dc3b687cd11a60acca1c82fe9acf0ccc1278d66a09b1afc97d50458da659f21d5c01f0755410eb6b90070c8d096e3b790fd0eae3472123c25b048e00ea6cec3fb1b39279e4f3817ca06b1d24817812914c9409e03780970a72433a80bc2f9272132368b38ebc8c77088400a825e836b49ec3a28388815b0fd430384ff191a50140da87390e8618ec0564b2da36a2cb496d500589221954a2f90a1195e49e27ffc3f30caa4e8c162942f16c6289c4df831d185d3fee32a838326ca13fc15f8f4f2b713fa6261876720d53f962da85bd205d2b3e46088bf110e3fd45674fdd81e644e27eac2850d45281e0208a069f7f154caf0904129e13eb607d909322460b34284961a8d73)) (q (ReplayFast.packedGroup 6 0x3f61cd87410e8e034402c80fd0b8e118c4df89c5211d03f607e8eeb00b20e6c3a08747021a3e8c0688393024a16ecacb8f9f03163cac0238e0d1f4211944df908e841b03fc75081078736036406a80d713023bac8ec87b90fce041c7a2911d1eb20f7c1039484820f0e6c1c9812523c20834ac640ff87361d143a08747021a3e8c06c80d701a238d47cd80ff1dd604144cc8ea11f320bec42381db03be3d647a285bb1f3e225c8ec87b910ba20b4b3684571f420ed481a8509020d225e0c3887183763caa423cea1007e0244077911e873722b40828ea1020204347d1839b1f3a211ca7093bf0b763e7a423c39b1f3a211c06880d90202035c4cc8f99020a3a840868fa323b226243dc87c305a2214c43c8f97229a3ea437292111f410e6e42380d101b2040406b89991f320414750810d1f4621c48ec89890f860b3416c82d110f23dd47cb914d00ca18ec7d486770dca0e6c2988fa090e3211c06880d90202035c4cc81051d4204347d18e3529c2061c795811b0b7a16d48b38ebd020d211e08685191f4521067d4872105fd041e7cc8f75020e44349ca47d38dee158a370c8411f2d070629b81c0820304347d18fa50c6e04021cdc10d1f4603bc7d391f10e524b0a080cfa502023e7c07f8eeb020a0e6c4238fa087370414750803f073604347d185352642042c7cc81051d420244037810d1f4614d407780d901aa034471a85090a2e1b943708f9d1f2e11943fc82f710e22054869911521ca1f4c8ac91d9020e07747a2817f00ca3d6409189e690e30b4417b806f056e4aa410a8f7514ca239c7ee81dd03c23d640918f4490831b947d047699f421174287974c87373ea41cd88e88ebf4334a62439b812201bc0868fa30a6a03bc06c80d51c6a0bf48f4887510e621c487287c7113605bc8aa8105020e07847cd8f591d42211c7a2803f23b23e8409180a502fe142428b817d1f3a0e6cb7e902f14c9041e750979f1ee904067d28841112e3e840838eeb02021da2083cfa51082225c7d0875f1d42041c3b4cf9905fa0bdc3b48fa88ebf04347d1853511d21d7c43a88e7a1ca47c244bc10d1f4614d444b887521ca239a474c10b1f31239e07f8eeb23e204147504897821a3e8c07785610a1e142c7758f9d02023e6417e889690832104456c0ff1dd51d7e0868fa323d25e5c7d4875f1f4d21060868fa31f4a14d40778091115a3d1403581e1108122b60868fa31f4a14d407780d901ae034408296d31d423e6401f807f26421f0c28b88791f3a47a444bd7971f5218947d348479d4200fc0868fa30a6a5cb2420c89b2ab621c42ee85610a12143c2e48fa0906b18ec7cb480b8dea0bfa3bbc98905a21da63728f968ebf1a6c64745fb9c0e1e2a0e3c4ff26ca31bc0b990a10e7217ec2a581c70f15166e2cd923e8e7f1d7c2048701267d166e27f8b2c89ef02dc7b9859b09fe4d949fe86ed0e861d1439b873d057e5aa427b8a6905e51c360ea82b3290511360d982c508991a8600a8be08d0312b418f94488caf10141d44629849e18aa2cdc1b10b365aa230dc1eb2121055e20082f305d602c40ab4603846621ea2d8c32129a116ae32b91ff0d0115664e283a489ef184cadc894d0bed1286200861309421d343c5947b25121e72250c9110c261d34200878b016e18f4a008f57057e25fa226c385280510661a7932c8497092c6508dab0dee2e5c37986cd1b410fe620080ab282d0ea61d4812f21f2209c83f90df109611348d843a98c2602dc20092f903a9092e6d7824b09410dae30d88188497092c87a907f10960daa125c3a90496338c1fc8b97064236aa1fccdab075208cc18f85aa8753092c6718407086a40444258233107246c415982d7172e1f342ac436b8496577c671432f880e02dcaef884b20fe20e487c946f24b1092e20c836b1942092c1fc83a9057a0cbc69183e88753092c1b58ca108320ea2262c56f1392509a1d4d23d058a0ea220cc36b1942092c20c84c509ee36822d4c56f2b7113de162860286d736bc68d836b09ee574c6b444f786d6092c27b8d831b563fec2d444f789ee3174207836b0b623654b1a88d51072221cb759453056613b48da45b18bfe0daa2d5c4ad0b531bd46a3424b849636aa2accd470dea36aa27bc08706d513163798daa894300546024473985e48f418e8fae82f3162c0bc8f7c88433bf4633441f840a4c7a20ec31b082f3fb4a694415ace6218c44085da876b17ccb49412d8e861d14096426f97ea1af45f8422984de08a40f7439597f61bcc60143918dee2a021b8cc9f17fd0a463ab89d320e90a0e60580150de6300213fc665041e1afc4ee959318b6338419f875909ee3d2a117c76d041e27741e641c5812a475a0e0c71d0ac5067e63080e118a9021e043891104160ec42d4408792221e24823865512221d341058085033e1dac8b981c123fe165404395d0833f195448883b1010a3a345c987691c71021e48888cb208e082c0e091ff08e60a1448883b10ed21d340cf839d076224443b486550e9a46e404341c195825442043d1730caa24443a6876b076200540428039004a1654a9a81c1072a08bc77780871452574414b8c230a0a21040e2422f8caa1d3423994212ba10706012803912221d340e08f4d08c6476a0e0c91124be1dac1d881c10072067c7a6839d08c63f520e0c03b138a562a0cfc41d0caa) (q (ReplayFast.packedGroup 6 0x3e7c29980990ab6275caf8806b1f4e13840f48863219a220443a97971f320a5409f81370ba22fbc1ce8fa929ce3f6c38e8daa873b27e43fe8fa5061f177c7d0413f8c6a04fc2ea41e99f3e59b425b8fa119463f6a09fcfa701320364107887b02fa054c79f846d016e326c7d4406b80de03649de829d1f3a3dd422c804f0b4259c442f8857213a1e8ca458235027d015e006809902fe015c98f805309a2135c7ce81c91e56060c2d08f45037a074493f8f59022a01ac8f5877d0c6a3d647d3855b01b238d4ab085bf098216dc2dd84bd14ae454c7d285351122177c7d09217225a27c42368b4724da3ea2035c00d01b205fc02b931f09ae072479581831e8a06f47ac809309a249fc0f38f9d0b423e9c04c820b098216ec8a98a471f4a0bd47cc853503ba18dc3948a1b1f59015e00683df03923caa00cc985055d0036006801929c23a8200cc30f03d23e6c0f58fa503ca3d640068f4500d6015c00c8f9d1dd603d4048817f01b24ef402c8295011a3e9c7ba84d11f3e0f8c02480f51c1a00ac370430f801a3d1402b80191f3a3bac0bf80d9073a53840c18ea11e564ef481f8fa709a2110c7cd830f1025110e7cf957b061201ac07a809103be110c7d289f91f523f6c3af97ec88873e7c07a80910c6e0f8c3fe876887c73ea47ed871d16690e761ce83791e8a42ac1e781831e5606ec88b8f588203061c795400d83ce00647ce817f01b200340be917b00423cac08081871d42134404641019dd6079c0bf800d22f63cac023805702fa00bc18480f51f3e01bc0808e0d1f4104060f3817f22f63cac02395ef1eb205f4088803507c63e6c0ed90ad1f2e0c2c645810087c7079c0be802f0886104c4c2400d80ae00647ce8eeb02fe1dac69c800d1e56011c1f18fa72af6083c2448985241650342488f9f08d2548c706824b1f4215447ed4491a81a3e9c2aa84c11f521c7468f448987c655ec77580191f3a015c0068f2b008e34e40f3817f215e0d4423484630ab201641ef44699f4e55ec06c8f9f1c1a3e844f480591d424b4c7ed8467862215448a943e380323e740068f2b02fe03649de83df830e3a82006c05700323e74775817f01b238d41ef93bd03820e6c04d809d013e3d647cb8fa11d4200fc07a92d1001a1f247d490cd0c4a59b47cf41c19d4200fc23281c087bf00647ce80631a72015c775817f1c6a3e9cabd820f073600e4233846908ca44d47d08ce90a1e1dec27d848919e50e6e0318d390ed6079c01d8559061e110c00a81bb02424c248e842cb9c6a11c40e0c4631f4238347cf4167813e018c71a80e280af3e6400c8f9d02fe036402b93bd2b120aa40e08f4500323e740c18f2b09a23e7c299806f01b205fc9de8fa70e5255ec00a8eeb1c6a06ec7ac81d90bda3e5c110816729020b2c9f48509117203f2165c1cd03960054090867509221e2c1658aeb0726458407481eb1852408ca9042cb8c824fca0e0c0191f3a015c06c817f277a56242688f9f0a663e647d387292af60aa402c80151dd638d40f380a71e56011c0e086750486508424a914b024603f42878fa105960e4e109902505bb2bac8b042cb89221834a8d87832426410a0e0ce3502fe00647ce801500ae03649de9589055255ec0538eeb00323e747cc80d902fe015c9de8fa70e5256242688f9f0a663cac02380fd0a120aa47068fa108ca4e7cba740fd81ea440405240a789a2016408d816102424fcc7f2816680af00647ce80151dd603d40bf8e351d420a9c157803f2f32019433b87bb0f8e53840c38f2b214a04843b5941b168d00667758517009611dc2ad801900ae029c07e809f1f42149c22d847b002a1674017801f02fe25740b081371e5503f6750851701ea0c2420587bb0f861f1c43c87d31165029e00c8ea11dd6216c07e405780323a847cc8eeb11ce145c3e4886d10ea22cc8a282d11f523e5c37296a51f4100667758019004a015c02a8f751e56029c7d3866d0a2e012c0e088590b4212020e0c7c9235d029e28b81c105463e649ca87cf10f245147d493d1014d0066775817f01b2023400c81c189ae029e9df8f9e80333bac28b804b01ea3e9c16582951eea19b400c8fa90e3a070443a8859114612042e886c880333e9c1658eeb052a3dd433685170096029c4008859279a4d1c00c8fa104761b941f640a78a2e012c07a87c905ba029a184c5370a6a3ea44fc8fa485973e9c775851708ee03d47cc872906123d641c982cb0ac50e4e2ad85330a6214d47cf8fa11f4a11ac1da86130a590c26394957b0a2e03d406c82cb202a45142b18fa11f5214bc29a81691f4a3e6c40b831703423e5a165c8730f8e46ba00dc29525e63dd47cb80510cda086400d420d81263e9c7cc82a90e523eb42b182fb05ee21cc7cd8f970fea0884172918d0afd041e28b8f3c8203024416586e5059a3ea40518309216d03fe00a816081fb1f0c8f840d9820204347d180d91f3a03f40828ea12e5e1ee442e87e72ce23e7c2dd8f45020e44747cd8f591b7221c207ec10501b23e740868fa31d4203f47cf8045283903f62dd94e081b304347d180fd019a032c29b85331f523e7c31285bb1e8a04147d3839b0e8a1d043a3810d1f4603bc06c80d501ae034471a8ea1130226647758f99007e1ca4681969b02320b341688f5907c63e5a07ec0ff073603f4750820d29c2061c1c990a51e55) (ReplayFast.packedGroup 6 0x5047d1853301f2002443387c302a1002628480d31f3e006c006966d09623e840048a3d00fa478c7754141801a148c28e8eeb00ae3e82087c0d31f3e006c006963f08ca09fc7d040d38036018c23184a522da184c4d5801b00c645b423180d91c6a034c0878675023e41040748cee821f03640a096450036018c8b6810f0ce60ab2087c06322da38d408f867b0d3a201a069c01b00c645b423184a5007640fc6ea8a7f0c4a3ea47ba821508c614243328ea10086034c5748fbf021e29c47d28fa31fd618dc99040d39d423dd4284800d1f325c0c9dd87c31dd621e4291914d1f45006e0698ea100363d1400681bb1eb2447481c87bf02a3476413140d381a640fa00dc01b1f46034c0b38f9f0b763e9431b800d02a22ada0b3c0d300363e8c2ce800d0b160f0408d81d30c6e3e9481f81c9031242942de8ea11dd623c41c9803f00ae056c7ce82cb1f4227140b343c180363e8c0698f45075640fc75043ab801a4cbc1d1d039073b4474180430fa1520c060dd8f5883a7006c7d180d30b3a003455b85d7031622049978ea081a70c0400d8fa30b3a003406c8e350b16470c1878f9f24a2056c0a49555277a1214750932f207222042eb86371f4a07240f581bb1dd63d6402b911d1f423d1404f81d301a6279a1c9d6710096145c470430f899e5552180c1510036555424a830109d25494260877b1f4e3e8c00682af20264fec7d4430182921dec00d91c32aaa12540318fa72af63e8c00684d1145e06845658af683a7141cb4980e91d8a45ec2e141a183425a5c57941a18d7e270a00dc01b0aea06841808fa11f3a116c2ce800d23ea074c775804b0a2211ec42a885b10ba1f0cb3691d91f3e1354750430180360ba606c82e88343006c06c81a105d315142bd41a18342136c750801b01b244bc7cf8fa1001a09fe02b826383923baa0d0c01b0ae9040688e8f5880af2b748ec402ba1523d1200dc1512386183c006801b0a3a3e8480e85a50bee3e940dd8f590bbe2ad200dd45b0a8a4a7a006c0d902fe00347d181011d4253840c381e71e5642943b5801b0056084c83b95110b162824a2d402b801a3e8c0808ea1030e3cac0e580568037040475081871e5606ec0158f9902023a84a7081e7001a3e8c0d0856b01b2098c4cb8f9705ee18fc7d28635030e3cac852801b1dd603c4034817f1c6a3d64af88b371f4211c41e04263801a3e8c0d0863f1f4a15b431a802b1f32040475094e1030e3cac852801b1dd603c40348f9b2b6256cc17d8262834303640bf800d1f46006c77581011d4253840f381871e5600ac7cc90a50ed6046c10981bb08623d6413f8f9b2b6257740d08a091f2e528c51591c31f524b343118f7484ff040475081871e5603640bf94e103ce07341098e35087900ae0808ea129c2079c0068fa302fe0364015863f0c8615b42b588bd10c209fc4c28ed9002a1004ac0427f801a3e8c31f8fa50c6a040475094e1030e3cac852801b1dd603c40348f9b2b6256cc1808263912e18042e48f59166e3e82015c1011d4253840c38f2b214a1dac08d81e700363bac078800d1f4605fc06c920b03763e6cad895dd1eb2282443094a31f2e470c01592cd1ee904060068fa3020218fc0bf90091f3a03640fe820b04fe3cac8ca81831e8a0ba41d5808d004200940be940d061e402c2a3897f0726098cac44393801a3e8c0bf90091f3a040431f820b04fe3cac8ca82e901b24ac47ba81831e8a07f4046802102fa503418785470b42191400d8eeb1c6a0a8c4048f9920060b645a9430f8b4256cc2018cff195a33f410790fe85d300347d1817f20123e7413f8f2b020218fc7d2801b1dd613547cf967310be215c28d970e84ff00347d181010c7e3e94321817f20123e74b9e81bb09aa15b400a8f591f3e0774b39955510be5adca4087f502225ba475a830f034504060068fa302fe40247ce801b1dd60404795973d09be135400a8fa71f3e55ec22c81bb1eb25554b5b811102363d140ec827f0bba50ac0d189b712f21fdc3fd8431066243344118f99096a48a47ed83171f2d09fe0068fa30b8615248194101801a3e8c0bf90091f3a036409781831e8a079c93f81010f02184c13f8fa1239629aa13fc01b1dd605fc28892a1262610ca080c00d1f4605fc804812f03063d1493f80d903ce4d148f58f9d00363bac0ea81232bde0e8c83b90b32a2217742c984d51eb63e7c9e584ef1f41006e0068fa302fe0724795801b0a12147c2918fa11f3a116c0808ea1263e13547cf85392e1e4d5c42a41018392040200dc1c91e56006c1ef420d897e0ab200dc20d037a3d6404981c91e5604540068fa302fe036498f80532012137c26a8f9d24fe3e9c7cf85a1030601bc22c8f450036079c7cc857b0726152c38f8fa8841b073c0068fa300af38d431e400d801a0724795805707bd04fe2a88fa080af00340e48f2b00ae04fc0c18f4480af00340e880571c6a083422581e99f4e10c400a8f9f0a6601bc7cc80fb0e5207a47d48fdb0d665dfc40d8825114a21a4362827f0d8d08360bf800d03923cac0de8f59022a024c02b806b1f3d07a67cc81bd1eb2024c0e781d103921aec39481e9088e3e6c0ed82fb1f5907a61548f9901f63cac7ac81151c6a1154174902b0a123e940ee820c827f00340bf931f23d6527431a81e7002a072479581bd1eb2045404981d100ae)))) (q (q (ReplayFast.packedGroup 6 0x26c0888107014203647ba816700b209ac00b82cd07da0b647cc830b06760aa4045817d116a008a00bc26b02ce0024795813f02263d1400b81071f4603d402380a30f9243340bc82a9831e3f9a0bcc4d102f109ae0b380091e5604fc0898f45020e03640c793bc82cf059c131cea1001a22ea0b3c1671d420024795813f02263d1408a8f5903da005c7d180f5008e028400680d907da218403e87b90f7621743e392d11f4215340bcc82d1f3d04fe7d180091e56011c006813f02f23a820e0c62b0bb504fe7d181070382002402c813f09a229c417f81db26d645b436794351f4e0a543948f9883b711949d585c8827f3e8c28c8fa31f3e14cc08381c101ea00247958047001a036405280fd0f921f3c86687e110f204ec2b0859d0c6e3e9425b8817027e13747d387291fb60c447cc41c19f4603d40048f2b008e00347d0850f014a1f243f0813b020e00340048f2b008e3e8c7d0850f02863a8402c859d014238347cf846309a2277c25241079f463e7400680091e5646bc3e487e101ea16848cd8017020d064e04f80091e56011c00691d9028614242e483b50bba006c7ac41898a66145c07e41798a32050a0b3cea11eea0034ac78f98828300249cf80d90012050402f852108ca12acb32930e82834e7c51e413f947a3bac07a8f9f0a66036402c808d031e3e7c04f800d01b23d142e1936f0a9e205c17a937303be31d47cd401b80123cac08a87b90f761fcc3e381a301b207740ed8fa51f36153c4ce898500350486232805909b64eb208cc5dd200d04063ee87e7223903fe0048f2b022a14fc00688910bba401c7ce80f3ace654cc8cd40d39f3221047d140c180b212a47d38fa305fe1ca47cc8295247d029e284850f094a017c775401daaf603642b297970e3a3e641358fa880130024131401b9f2e40dc7cc4009803a3a8401f801b1f3a018c004800d040a06ec0e58f59014e3d1408d90a52be203047d181c1028614242878fa1013e1724b6b817927e605844a293b28183081407880690c6a003431f90071f4a3e8402b8b370bbe3e7c17a88fb0a8e25fa053c11903b200343568ea1001a1ee48ec401d80363e74004800d01b238d400e80c11f4608140dd903f277a3d642688fa71f3e55ec29980a71e8a076408c9373207a536c17a8e0d1fb604fc4bf40a7802a4ef481f818b214a029c242839b0551030600d8f9d09b640fa00ec0f51f460814804401b8142002431a800d01b2006c07a80f101e63e8c7508f9900aa08140fe863f207e4f3c14a8fa50ada15ac26a8fa71eea21847cf957b0cda0fb420a90ed041e0074548401b88ee002400d8f450376034c0608ea081a7012c004800d0286479c8f285091f463e842a2863f214a1dacb7e95f10b921702060d2bb0315006e004804b001a030443187cb003602947cf85090a223e842e485dd03763d640ec8398818300341d1401bace259cc7d1863f1f490026006801b0012034c07f8f9d02020504284851f1dd6012c0a18ea109aa062c7cf8f45018202943e487c50fd61ae488e8fa527963d62060c00901a600340a085090202147c77580ff1f3a012c0a18ea109aa3e7c00d818b1e8a030409093288287476407891e28283034c174810184c6006c080818b01fe3a847ce8fa1001a4792080cf451f42034c004800d020213547cf966d02430e8c43141019f423a8407f8f9d001a479413140ff81a6002400684db099a3a847cf80ff1e8a04847d080572cda3bac431903903860402090cea11f3e050417440ff8036046c03180fe81a7006c0b38f9d00c6034c08d80ff831203fa069d57b1e8a3e8c0b38f9d00120b2c7cf80d309ba0eac75040d39e8a0b2c0048fa302ce3e740a182ad01a63e940f5801b001a03647d384e90326084c00a9291039206ec0908eeb1eb226c407a90a910860bd47ed83018aae03b2165c0091f46059c7ce814305960ab600685370a6614c42ae83091f523e7c7d08f9909a23a843bb82628287034c7d281671f3a3e8c004801b001a38d40a18f45055a14cc2988f9f1f42133c268809f06120aba0a1c06302360624852816111fe1dac1a381430b6a3232156c2cb1f3e0ab40ec83008597034c7d281eb02ce3e747d18009001a036426885531d4255ec07c80ed05ea0c3a156cfa3001a40f40e987b910fe176c15694511d410ab60b38f9d0012006c26e81931f4e005410781211fd2499a0e9c85d0fce12c400b816a81a7036400d80d31e8a046c0b38f9d00c638d40e68189214a079c0b08347074a10f410940d39f460ab475080d303a50ab60b1861502ce3e7400484d10b85074e00681d284ff133c7d340d3801a034a0e9c0f9087d059e180827f1f4a3e8c0b38f450c6e11dc004801b001a44740e987f120723e7c44187bf0bb65cbc750819309ae3e9cab091db2661059e00d818b02cd09fe23b8fa30012006c006827f1e8a07240dd8eeb1eb246bc912911c82cf059c750427f8f62062e08d8055031603fa0e9d3b92ce1059e00681c923ce3baa087c66f1ee9002600d810f00122afc0a8c6f305fd002600d8009021e0bfc37b940727b1043e08780091f3a003406c901b1f4640fc750972f0f7221743f396711f3e16ec1ce8f44821f1db498987811f4a002406c810f0c6e3e8c0e48368821f003455b85db031221fc7a280d38fce0e72004c0d31f3e003481f8ea1021e) (q (ReplayFast.packedGroup 6 0x59b2079c8532421015e7a280171f423e7c02b8f9d0a2203cc77540ff90c6219c81c87c311ea57b2079c0091e56044c00b8fa10a7200340de8f5903b2466c0e987dc80af3d140798fa30a123e7c06c80ff1dd6015c75084db020e3e940f08100820f18fc2bb410180123cac00b8fa1001a1aa4af64057802e3e84006805681ff3d140798fa30a12005c7d08f9f0a720024795800d1c6a06f47ac81d901fe3e640808ea1008203dc03e81d30f71040626d841f0ae903fe0e781d1089618f42ba953d09b6066a079c50900123cac08980171f423e7c22e806f012e003406c850f0a163bac7ce930f037a3d640ec80f301f63e6417182e71f2e3dd481e8219234d03ce0ec80091e56044c7cf80171f4203cc3f487eb0fea409c0d182f50bbe3e940f589810aae3ea417e83031f320b8c7cb40f383b20024795800d2bd902f608a8f58807b142cb874023aaf60364394871d1f32242c7d4401b81ce3e8c75080f900d2036400c8f9b03be0abc18488612f623e5a00bc00900363bac00b8053004600f47ce852109a2076a01ec02308d615340808f59007a3e940ee80091e56045400d8eeb001a16848cd87dd0fca1fcc44181a30bba141c28f8fa30c6e175a011c03d1f4a3e7c0048f2b02023d6408a801b1dd6003407981411f39005e01e8fa502023d6400d8eeb09da036400b81071f46151428f80231f3e39bc07f403d80123cac00d8eeb007a14847ce85a1009e147c7d1850902023d6408a800d23361f943f1885b0f7e1204b978ea1017a0a743348fa6817b002400d8eeb007a14847ce8f2b02023d6408a8509001a466c02785a10fca216c0878480807b153c0048f2b02023d6408a801b1dd6003406c81191f3a00f405c961b004a3a848cd886f0a0e1f7405e85dd236500f60048f2b02323e7402781011eb20454049801b1dd6003406c82cd007a014c02e8ea11eea01a440b82f5057e3e5c10c82b7102a43943d2972f00fa11647d180231f3d00f608c8f9d007a002479581011eb2045400d8eeb001a466c3ee81d108023d6404f800901b238d43c58817057e3e5c8e98f9b12ce111c37594b125d2109a08cc01b02823baa01ec10100363bac0048f2b01b204642f785eb007a04842d08f9d0a424c3c02f8122807b04642f585ef0202006c77580091e56036401e804f1f3a1484987812394220e12090c0091e5604047ac8115001a4e6c08c85dd079e002479581011eb204540d2411981b2205c0048f2b00363bac2a791f91f3a168402793c7079e04047ac8115013e003406c82f5058e3e5c09d87dd1022474c08c82b91f36085410c82cd12ce3dd4b2d940a82330bd41e782c705763e5a083cea101f2005a080c01b008f06f4775401b813e0024795800d008e3a8407891d902023d64437801b001604647ce4101808e3a8400681011f3e47643df88810f76215c3dc885d09da041c7d280091e5617cc00590071f3a168422c932927ca1764a4585410d7e0a42080c4ed008e041c7d28ea108d6064a023c0091e56003406c8e35008e11ac0908f9d0b42002c26a900b024604fc7a281291eb204049ce41298cb6027c0f28a0d02520d94163960a825329c404f8035004204a4a95412180120482023c009008e3e74090c1210015011e7cf804701963d140048f2b0286002c09ed01d1f49032e0048f2b001a03640c7808d00b23e7493f973a808f3e7c0048f2b001a002c09084df1f3a3e9c2d080471e8a063c0658fa52ce6217c431909d11024e742ec8f59041e57ba065c18f136e409493f8adb041e27748ed8ad4808f3e7c22c80091e56168403780470122003406c811302863e940f5816726524f940658fdb2bda04f48d38f770fd21fc41a18f9710ae220c10c948b1d8217620b3c5a1008e217c42b851b08f5050e8e2903b2ce504fe0c780091e56003406c808d0b6e01642d6973b1f39048e71a80d90a9a15f4909863c820f3a8407880168047147c1bf84d309aa3a8407b820d1f31005e7d080091e563a840208069001a005c7d186370a6a01f4ba387b90f7e220409181070045048e447885d0a6a18dc7d0800d0a9a15447cf8fa90e3a53143478701105a176c381876f0c3e117c8aa905a820f005c7d186371d4214d400680091e56010403e87c310f2158428487b90fce47147a287bf1102027c03480d90ff2177450581e701da0bd48aa8f590246028c251951914ca0702051cea11f460024795800d008201f43dc87e7238a3d140f387c310f2223c42e86370a6a5d1c0518f9f09d21aec41684b70c42187c23081e311b1028e00e827e802f3a8406c8545002e15ec0048f2b00820034284851f02863baa00bc63500123cac7508041001a01f43dc87bf0fce223c44091c51e8a005c011d2bd1f39005e31a8ea1200e177430a809f00123cac020800d01b213d487b8fa7099a3e7c763916b0c423ea40f191651f35002e011800b055e002c7cc80231d42041c00b8065001a19dc45d82cd05a220d2005c02304c60b347508107002e01940048f2b027e04547ac809b02263d1400581111f4603d4023800d01b2050c8ec85090a1e43947d0846513d20ed41108fa51f2e14d42338ed91f523e6c0f181c48047005c0048f2b027e044c7a281151eb204447d1829d1f4e003414a8f990e520bfc0f6808b02fa1dec1078afa802f0024795813f02263d1408a8f5903da) (ReplayFast.packedGroup 6 0x1be0378aed00fa2ff4037862880fb267c037d1c317a1015e00a804f0de62a6c2e88be0809f1bcc573804f0416015a027c0a30de6100403e8ae70c16365c027832f00dd013e05186f300fa365c57389051822015c027880f123e33e2027c2c516c60fcc37989bf144e100c02c80b50e2608cc02740a38de61bdc50185d116e502663098401016e1c343e6407d8dea1bcc58a896e80df2a942e88c8880d71d5c44f869480b3083c87e88c910a25254751405799861744556404fa686013c09a876f18a622fc7fa92ef18b1013e360872504ae46a466c40478072009412f403d97c60dc2015c0f707a1007605882ee8037356400e801b16e21bcc9448d54803b356c00e803d0056355201ecd5b00362dc4314801b09422dc2015c1650df23492011c4071d4500766ad801d19823574107802325f6321a011c01b16e2083c50e82c51836357420190fd1d46232437f885127461bb421a8d55063e1be456b8d25015e29ea00ecd590de6021c6aa401b8dee356200cc409267d005e2aa854b09c1003601780351571002e06b831107010026004800d1f49002600d8f9d001600642668fa3002e3e84004850f1dd606f47ac803d1d4203e42ef80a2801b002400d8f9d001600642668fa3002e3e842878eeb001a00f475080f9037a3d64abd853101b207ac2a980ed0b760bd40154009801a00f4750801900123cac020800b00363e742668fa301f201f43e18879002e3e8429884cf1f4e15842b186371f4a07ac011401b80123cac01e8ea1008200345ec80091e561684006803d1d42005c7d0845b0082215c84e847b0a223bac0de80bd2335006600c8f9d0016005c7d080091e56003406c927f0b422acc00d8509040a142c8d28fa28037003400480191e563e742d0803d002e3e8400d8fa508b63a84020847b10aa216c42987c31d6247640238f58803700647ce803d00160024795800d0b7616cc0cd85ad2e75006600c801d00363e8c00b8fa10016118c006804f1f4a18dc676806b156d013e00d8fa3007a00640058463002e3e84004800d0b7616cc0cd8ab12ae2029a00cc03d1d42006c7d180f9002e3e8400580190c4a3ea429e846300123cac020800d0a1201f43e188790ac218dc7d2921f2bc1007600e801b002e40a40048635002e3e8400580190c4a3ea429e8f2b1c6a481c0de86411eb204c47d2401d803a002c0048463131e132498d84a2803b002c00c8017001247b4907898f136a128a00dc00b01b2151c2bc8e3501b2002c2a380171f4200643128fa90a7a0024795850900363d142dd8fa50afa18d431e8131037e3d6200dc0d900160074775813d007a3a8407880091e56010400681e12bda4b043f440198016036400d8fa300323d1400e8eeb00123cac089957b007a3a8400691d90f721f9c0b58db903c23e6c7d28955055d007629192e28033002c80785472af60024795803d1d42010400b8fa1012e003406c81e70b76454c7d282f50a7600647cd81e3003a09dc7cc80f72231007632d95988033002c2a3957b007a006200dcfa700123cac01e8ea10082002c00b8fa1001a14c407c807d0f8621e400d8f4503ce16ec00e86371f49006e006803d1d420024795804101f201f43dc87e721ca156cabd800b01b257b488e81e11eb23e942a9801b1ea500f600580171f42036401e8fa3009e016423184d1011a015c035d069014d015e005804f09a2118c01e800900ae263c06086250546034a02bc00b009e13442318059007a005c004806b1f4a16cc02b8a0b094a48bc30281bd0a5101ae005804f09a2036402c808d031e3d1400b8fa1007a3e8c29880091e56003431b91c5089e1fc42ef88791eb2158407a804680af002c0f5953e809f00f47d180171f4200247958f9d009e116c28585a108f603cc42a403d801613542a380091c6a00f480780592012063c02b916d22121b3ca6e957b289e40745474057a6d6263c877403d802e002c26a854701b238d401e8205234a184c29581cf218d00f6004927f1e563e742d0800b09aa0034559400b802e3e840048f2b001a3e7c29c8057001600f40c790091f3a032c93f85a12652137c42f8fa70ef6427456d919b041e04448ae403d9d4200247958041002e3e847cf800d16cd002e7cf80171f420024795800d1f4659b443387c300163a8402094508017005c7d08f9f2cda433443a88631102217c42b886b00de081431a80091e56002c77581bd1eb204540e781d101323e8c02b81e708ba14e404b800d01b21eb498f803d0bae176c0358f9d0b3a3e9cbcb820f1f32054c8ae829509e23c8401b936080df002c77581d11f46015c71a806f01f203ec7508f99089647aa037c0171f423e7cb3688670f86002c77581cf03a206f47d1805700123cac00680d92bae3a840c787ad23d601bc284850b01723e7419993bd03d101be02b800d00123cac00b8fa11f3e59b443387c32bae3a840c7800b1dd6433443a885f10d606f47ac81151f46079c29c80972c52158c7d2802300d63e9a02bcf9f002e3e8422e853900ae01bcba587e880df005c7d08f9f1e8a015c080845d0a7212e407f80091e56044c0378097001a036410e93af223a36e41bc8fa51eb23e6c04d89671fb63e9c14e8f75009a13c443687a5043243cc7cb4101802e3e8422e85392e96217a07fcf451f3e005c7d080091e560034750804101fe))) (q (ReplayFast.packedGroup 6 0x1e044eb906b09820c2c11f930905d6404c9fe430ba0d25554242849702fa007c30489d9006300c4017830083e300e40f0c66306150276018809d01ba28c40f081f086170b0c0f84309807626fcb82415f829200ea00fc58b002a0bd41a8835302be007c184809f13d200ec23596f526450c2617a874506a20d4c0af801f0ed6162c37486ef013a0afc01d83090b4e118c7ad85c70aae05ec4bf87450dd2155c0dd915a86130c2417a87450dde027400f835106a600ecb788475098e05ca184c01f05ea0d4c00a815f0b164c8a181c09f096507c637592f70ddd057e0af801f85ea0d3c00f8401016220bca6b83f91e4631ca0afc98f05ea0d4c1a8834f0e8a10042c581f1245600ec181830913d2118c37486ef2dea0afc185861124020fe44f590b305c60c3c19782c708a2057c153432f98e24a0ca7c430f86a60d3c38792831fed0c2e98f83f701190c2617a8351080207c491595048607121493f41f185ea0d441a9874503e210042c586110b5a07544f482e50ddd07c62c5830303e25d52181c2f506a60d3c5058ff685eb0bd49cf4301aa0200ea17acfb30292056c0ec42e989a25a12173cdfb0f150b2e3b38b3a858f07ac180417d878e4c42012c2c702fa5b1c8d08024858f162cacb85c7024a0b1a012c02526390b1e2cb803700420b1c93f417d8b1649fc2e393050b89009601080252b9605f2163c7a10ce6129a15ec017213d05460a8814a857700540f342b9a1f204a2156c12f273d095e62d86c304ad0aa657c9727267506860d08af715de1b0c125429d8b1641aa137c6f3199d09ae00a83cc84c709ac131826f15490a56396827f841e1dba13bc75920ae230ca5a86030edd09be2508a830dee2a9a135caa30dea2a9a131c6f3154d097e17f86f30dea1bdc0a58ab109422a1a12dd61913b1094e20795128443275c3c09088843b183493a41dd885e55540ee865e801b0084006401d88020072106c9110f1107b620086a4836f198c5a540ad815a06da098d733026107a61db8b9283cf01bc60440798e2201e20f0c65b2061077624a884483b75d8412941d98cb60dda0c4c04b0311074eb3589d6837f1d64a688409046606fa0e0c14b038206920e8c0430d32405a0e0c1c11d3e45cc4888655069e1d343b5953523fe27cc36686a305fe292c24f862b122d070674f81c081e71b64a6e83b90eca1d3432a8911251248fc8ed80f31c160d2c59684651a4d073e119812f286a3ba20e0c2ff010e073c10780b903a20704119943504b622fc7fa86f716be2cf4a778b5883a31bdc59541cf85fe071648b82ff094224ea0e0cf85155106fe43d87b2834b052c0d1c2ff1016309425086f71631064e10790fc8297068c65881a5185607040d28c2b0296064c63b414b9a2e1d5417f81a51856083c3b788c11072068c658814b179a3e140df946c838341dc68a41a5834632c40d283790d4e34543cc874b0382342436d8d008383068c1058cb0834b0de40d18cb102962f3468b82ff034a31dc0aa88d520fe20e4a4d94b5037f04bc1198829013224020d2c1a319620de43538d150f321d2c17f92331201068e0df8d090346345c61581a505fe00545e681c50dee07045ab41c58c2a49ac68041c185fe4d04aa6831f046612b448041bf83461a9c68a81a505fe1bdc5ab83f30cfa24020d2cc771a2e101c17f882912020ea400a8bcc834700545e68d1705fe20a448081a3033631da0d1c9ed00e5066e20383a883270bfc1a781931a2e083c3aa876f117e3fd4201842925de1bfc68886f712b22d5a0c9d23d1051063e41c919c82f32b5c14b88d2827f04fc5fa41438eae4fe209fc18f02f22fdc09f89dd17e219540a1824f2cca044c5e5413f82f204fc0438bf082f305e45f98143027e069c5f8417982f209bc0c98bf72512050a0c9c6c117e905e63418bc117f2064c5fb8c07117e23247fa885102f22ea4a39940f0dfe18540cd95df0251066e0a182c5274626449218bf108261d0c0b2927104a105e65fa868303262fdc60388bf1fea05e20c9cbf5031f050c379928917e105e65fc92ef0286100c60d8bb282d7109c0b3c3f3185d050e0a18b0a82a70ee470541438dee2fd20a0c48711c904fe3798bf4827b162c65b413b88460f72094c129192e1bd437b8c7f09422cca098c60f249d04a664a86f3192d048e6d8840719c90486107803d0242092c09b81a08243083c99d41198d820bfa089c9090c55044609a80f4821f5b14a6f41078ec2411207ac0f5020e2a6207acdef153603d454e41078dea2a72080cf730b1a23cc0e196a881ff02144ee40f589420e42079d5f30cf503863a6909881b31e2c39d83e481af0af426240d389861d9cb4293b0819700545d540c18c5e49aa05ecc6712b102e6250862880df01bc5f280b90ba2081454e40b980de4dfa053cec30c55028e27f80a300de4dfc29282fe81472ff417f80b9180641d45fe80a317ea029c17f80b91806192c3ab806f17ca25cc46388bf11421be45ed81651816174454e821111de2f145f685830f5e1bec19e8b0f0802203c05e84af097a486434982610dfe4e849fe8403007623442cb90508173029c05c8bfc817b01bc5f294772de618543a38c0b21fa2344ab58407177102e636a8c0b21fa22fc98180331fea2eac07086ff28e62f12053cbfd041e05945c740a380de3d2203ec583159d) (q (ReplayFast.packedGroup 6 0x27648e86f713b5003e04e8315035220140488097012a3be418c800f1e26468c222400f812e06a4048831503623c7c09581ad063220140dc8ecd06ca3c6c00780c7018603143c689e11382285c20281710dea1fba0d8c09d035a0c6418a81a9100a06e41b280970122196478985c3012e024440281b91d9a025477c909f0176031c04b80910d061aac1368eec8257025c0d48091062a06b418c880503720d9404a8ef90c2614a4b078f1302563c7c18b8f4f0d06025c0488ecd0176031c1368eed0d56170a095c315012e02440d48319012a3be4b078f1303b212841b28f1b0f1a0dc204ec1ad06320c540d4880506ca023c07580e91fee04ac25085a92b4e02747c0412b8122025c04a8ef901d620140748ff702564adc3a594851e2606c437194c88363025c0488f1b1e3e49e43c68a670df2285a0d4c365063206b40d480eb01d2154421581e509f20dda0d4c365063206b418a81b1237e023c1c887cd1e8e43b40d4838087230ddc8df438189fa384a0d8c763063206b4372874b0362498c0f292b70bea49f20f2c365063206b418a8093012e024476d8edd1dae1e3404e89e11382290c51a8405246e268c446883f1daa4ffc1d7897683630d9418c86e5062a1004047809301224ff41c086132792583c0f28edb1dba075476b878d025e00a40d84381835a57ac2e4945506cb07ac0d68319062a3a643b1874b100a4adc2f887490c66024404b85570aa6196c78f8f1710fa486c3438eed1e3a0a3c784433787723c2218cc3150632023c16294130cc246fa18cc08f15ae0b148df81ab21d906b622681ac8363270419b8976835b06c418a8319035a100404780970122025427f84f713be28ac77c431989fe20120ecc31913b506c618a8093012202540ec81b11da2583c76b83190dea0eaa18cca7d080e26e20d8c1bb03620c620ecc39b13b506c62f9808f0122025c04a83151df20afc4f582c30c0e43740d881ad0802000c00283f916ba54f4b5a8f191d260d9478a806503b200ec0b984630d064b4c78b43658176003c3ef43198b261d8c0d881ad013a181c18a84010e96023c04895c90a0a0e0463983191e460afc7ae918f1d7a5d3c1b280048703572428281b1011e384c1fc424588020bc417782451c310c6604b8091012a108418c8ef90dc60efa18cc5030dca404c1774245a59a0db41224315837a02dc18a831907020e441cc8093012e025437a8393138d0e4620081bd015602c41c843998dea28021c8c08f24f60b143a2835715a20fa218cc093012e29344ed8a7d147e0e642f286191116236ca07899b069e49ea18ac1bd0c0e0e441d1831505fe06f41c8860707460c5453e89db015602c40478093012a11344dc928b107e237404e8a570c5e2954516861501da173c0aa890d13360eec0bb8318862b02ac05b8093012a11341cd83a5076a3d847b582e505c60c54b0a8156876b023c04980950abe279450b89a7251620fc46e92ef10fa295436889d0874b02dc1d2855f0757285c20389a6874b10043a58093012e02547b68f6105c61b9499c8f631ee21c7c7b487731edd0e8e8ee9094873b00544a9439b8dea271a1c8c0b707210e4e4d3839313fd0e660498097012a276c53e89b9147e0e4e41e928a8723280437a8a4c870b07641c4438194fa1bd450b4377837217243a587632712172c7a880e90be90dc63798a6686d31be43798a0e817b02ac05880b7089a06ac0d782c5278602f40f881d91a910d0eb23801506850d9605d800f0122025474787df1de90d0e1a1830886a74abc4a74343868655d21a8c9370dee296a1a1d12907ea0d0c1fa8093012a5a8c1a9892b135250f411b835086a718340e589d686a31bdc36c8a5a86870d0c184c30912290d0e1a18137066e0d1e48d86f713710d0e47186f712190cde46f93fe865f05f4187c30f14c21bcc53b430f94ee0c3c25086f514250c3e4a386f714ed0c2637b897086071be437d82b902ca0c0c5a842b5836a442c53288d2836b0b1415a81b526ba1bb2181c3010e9e184480089dd28d507b63a185910b1a163c0f88b1303da00ea180c1650cca34dc2e686f902ca1bcc69442b98df227740b286fb057232ec59f802f0b9a32e215cc1650df60ae4069861122ee2db458d89d7160a04bc82942b982ca1bcc1b942678d860aea12fc34908e508ae332820782ca2d920f0c6132ea614b4059830283bb26fc071415d8de6079a09ece031bf21c847044125857204fa087c46329bd034e2c59571013a10048348611005e007c3a7903f01a61e2c0878451003e00bc04e80d30456007c069802f20d2027481f815d021f3034213826b04be429475340d38b1649940a4840101a6339c8348611005e007c0878207142204944dd830922fa106c105961f2bf504962c59265091a0542087c401004e0c2423195970e82597c95f9260813b5554834861113ae007c2c5876320d6118c0a4817d20de10040698ce7005e1d3c04e87972a020c041848ebd26121f3408796bb03b9034e0dd939e813b10048ea802f24ba3f32017c01f0e9e41a4aaa8497013a4ec40698035005e0494a95409d84ce555424b84852386162cab88149013a04f40f0823f066d0c2e88982f284cf099c200898f2aaa125c24291c30292076404e813d05864ff40f086ef0aa2404c6a195f084cf099c834801f0802162c3a787632a86) (ReplayFast.packedGroup 6 0xc28486f9028a058c0ec862b03bb1bf449b41d9812e024c4439237107241fc00782330dfa24bc00a8915296a4ffc48c90a31235070e0078431000618ac51c844d002a0e020b1c163002a20e40078093012a25a43668951251625da0b1c145012e024c44392371072003c218835b27fe1bd40b18a39089a0e020b1c6cd1371051641c8a230dfa24ac00a896127fe1b344d441438df624aa019c00f08620b144c8844d0385003e0a1800303ba003c0198a5b13ba064c53e40338286000c0ee8033147e051487e8a7c828b00544b880030126025c107887b24aa266c119824f128252d437e8827141e221424d81d88287000c00781dd028609fc4ee808f0ede1aec360887d028a1a9c0b183c501161bdc49b8211148a17345118be7120d058e00189030ba61744522847f1445051600181dd02861dbc360887d034e051437b8920828b077400181430ede1b0443e874d0cb6023c46587670986568a0a1c0030eaa06c400187550eb2268c0a1800f00061d5404289c08287024c04a943d0466050c37980030eaa299a0a1c0030eae0cda04ec093012e179c4c540338006003c15d89dd011e02741f7803314b61d344498143149a21f4a1a86cf0ca6090c12a86790b9a2a5c2468a2c8287000c15d803313361d6400789dd14b61d3404e83ef03ba224c52685d30ede24342e68119028a28b2019c00303ba00cc0a1887c8067000c129809d001e0aec4ee81dd011e164c3b38033286a194c12a85991da500ce001899314ce1d6419f90fd0d76196c35389b1297600cca8e81630c2a1bfc13095aa84a7003c04e80030576277400a81dd0eda25a40f3897704a621f4a1a86cf0486095432986790e9a023c54b848b0685094e001876d2d0e079a04ec003001e0aec4ee8015013a25a44a7895112ee000c3b681e706e220fc46e947104a621f437f81a71c2e2bb204ec003001e0aec4ee801503ba02721bbc6f7123102760018093012a0ddc43e8c5f0ede1b0408c8a5b13720274053437780060ddc3aa90fd0d76196c1c183811366264c41f840f11ba1e4435386ff294d0e0e0498095034e50d42cd8233287a11e21bbc093012a299c4e0809d28690aee00a81dd001e000c0498095041e064c4bb8a7d0ede1d5c43e8eb7138250f411994350de6000c0ee819314cd077600788c1107207741bb82ba870350244b44319910e20e40498097062a0e049ff83188703221c41c89a927fe0c5215dc0030eda296c07f89b927fe0aea1bbc015118241fc043800312e2266ca5a823306cb029c17f4337a86a21f218cd23713590c5604980970629077600781dd11820c6400189dd117e3fd441c808f066e264c533875906e226cc1628365080629b405b86f514090d963c892ef06c90dc6049809507b50d9637f970b10f90d0e37a895a866f000c05c83188263269c09889a88633024c00189dd1182221c41c80970dee24dc48c8655063200543158113065f245449593ff246e246c056892e86332304443907f0126025c1198319125e48dc49586f5124a0cbc3cd894b0bca24ca197c60f12da52d448a431986321bd449243198caa385c1c18317015a4b6a18ac961246e258a0eec00f0de623040438839002a25a49ff80851365003e4ed831903ba276c001832f117e3fd44f083151836100c75192ef001d0c5619788c110720c52197c00303ba064c4f041dd873a276c0ee83198dee24720eec35b12fa000c4ed808f0632275413b883b03ba3ffc1cd4319800625f43ac89db0126025c361876f118220e444381dd089a273c91b80d313950c5600a81dc861f005448a41e58f6e44120eec95327fe26920ecd2371459070e2098250837300544b041b1802a25da095c9a70d9a281208fc093012a26e494589da813b08cca1e400380060c3a007cc1310f9000e19783430256000c00a81e5013a06c43a5808f0372003c4c6813f0ec60f2c47e811f003618442c5955513ae1974835814908c6077208fc093012e48dca219558801f003c04e81e5002a000c095811f0373262c4b18a43079623e4829812f026e4e7c50c412b8006079404e800f025624bc4c58a4329d621f451f81ad86421cfa095c003013a003c095811f8372047c0d641b98372246208fc4090126025c2f290fb2c69030e48c86fd1305004e09b9052800706c418a800307c2004c9e580c307765892061c1b1069e1d9400983150dce535400183e10356047c05d80c70186031404883b9074216dc0de96b5000a3a4478381870fa9004e04b8091066e06f4001c093012e076408f81b1069e1d940f283f50e96024c048800303aa3b5430983bb2b523d42001c1c30e9606c41a78765229e079418a82c9011e00ec02980b30b923ad41dc80130006024c74e8f651d5e3da20e1c11f036206bc519411f823e0ee4049809701223d9c0e18f08823f06c418a82c9069e1d943a5808f012602448a786e7023e00ec02d83b903763b5218ac1b107720d3c1fa83eb012202540de8ef084db04dc00d41e58362003c05681e5124a1bd44a041e58dee1bf450741d987723d9a0dcc6f7133506c60d8800f0126005404e81b91236436448a409d801e02720dcc1b103b2212c0dc93a913710766049809510721bdc94589b88373101c049809507ae20e442595de8363003c0d6c94b0dee29f20d4c51f149105c68db8689238104ae49986f71499))))) (q (q (q (ReplayFast.packedGroup 6 0x4602d89c10362025400789a31fde20ec82b8003106e00cc46087590ede20c4b2780bb0022031404790750d8652dc824408f812a000c00789a31fde20ec13b8a6680b700cc460800300b643f40478093012a003c0018755220600cc42591050e3e266a047c093012a003c0018755220600cc46088310022031c062964f106e05c487e405b80662304001800f12f643f446a94731096561438f89b88067005402d8003012e08cc080808f0066064c1a782f5146900ce04b82330186023c46993c30202003c21880a3089a02c404e800f086211340f8831f07e60b1401986ff062207bc3a283891342261c00c8a348147003c21880b4811f20e400780930146023c1a98950811f028c04b82330202030c02d883920fe000c04793ff135225ec3ac90630ede04bc43d838102ca07b4ab840a3812e08cc08080c300b620e4001819301464ffc4e040a3803e258204bd07f012e028c08980d30185044e4b094b5130d027644380030e561d6404e40a380b641fc001819304fe3fc44bb40978186003c2188097089a0404051883902260e0437c895b27fe269a089c101049e030a051c0c30942028a04bc0970126221c91b859d00b641fc0018315148652d40c9898a8203025c0498887246e1674061805b001e10c400181010226076418c8a43032602d2089c0970126221c91b80c31072003c21881c30df2256c1a189fe8203016c08940c38006040400a811f01861bdc37e81430422094c1b2411f8202084411980150006047c315813102c62452098c0030466047c053812b8dee0bfa08fc10102861be40ee4113800621ec05389fb21fa000a080c0150202016c41c80030226047c48a8941126e4ffc361907512361dbc43e87590cb6538c48c411f8dee25c411b8a5a8227040406186f70df6296a080c0030caa044c119801501861bdc37e85b9141d030e02d907f00062454a5a835f052a246202dc0150186016c18440c381a6047a048c76d02b9016e41c93ff00b60d1c048805b06b6047c41c80c30466040486183808203016c41c93ff0de626e2061c50910724ffc001835b0b3a221c83f889d0126025c1b1835f296a04bc397873112f604c410783810ce211dc08085e71359024602d883927fe000c1ad89a70dfa246c37c86290701016e08f888720fe024c04b814500b60244061823306c60d7c097873111e604ac37e85e713fd04ae049809702bd030e048805b028a000c08f888720fe18ac30890790186060409540c387ea023c47981b30b32056c0a489bf2aba00ea048c05b028a000c08f80c30c5602440c0c6fb0df22492061c35b20fe08cc11294b529c6030a048c9370dfa281202dc14500060d6c08f907f0122025402d8233296a060424e849b091e1c2c31d82bb2216083c77d829b1de1060608f907f00b608cc1b1812f05120d7c398808f0c1e05142d788f30b2247fc0c040e589f232bc374405b823e183c0a2907f01ca1274351907900b613fc0c0c8870126025c0c0405b8c1e41fc24e9079110e024c04b94f500b623cc0c0c12b0df6057e2f3892e81cb047c016808f023e000c307814510724ffc443889d0126025c04881b70e5e1cc419f81b9059224fc0af93991ef20aec23b848f041e03940c0800506ba19c47728ecf126e28e437283e10dee17a477383c91dc50606307808f03720b247bc8093012e06042908f2506ba3d520afc08f03720b240af41b9867e1cbc001808f04f60cdc19791bf023a01dc01d811303720aea19bc08f0126025c04a8f5f0dde047403b432f811e148435182bb0372057a15dc32f000509ee19f872f0c1e000c047939904f60aec2908f7903720cbe0b289928577025c04a8f7f06ba3cba13dc091012a3b7c1ae80048373000c107808f006a243c331827b1932098443e86ff00d506de0a2811f20fe023c1b0812f273206e449f81b7000605941a841b9823e41fc1b0812f2355060604782c926a1051600788c910a241fc04782c5028a2d8c61c800f04660d7c19e9249247905160078431089a003c08f88c910a241fc0a28233175e1d1c19e874506c22aec8384145a0fe1b34443835f0e620da4095c093012e179c51c411f9072051408f812b13fa06e44d4818105761b3451141b9a7fe06e215dc12b028a27f408f88c910a228640dc888720fe024c04b82bb046651f41af412b828a047c4648851110e000c04980970122025491b812b065e0cdc0518a39002a0c641628165041e02dc7a38efb05423bc2051c23306e200540514371830213fc41c907f113a000c1ad835f0702059439795a7041e31a219bc0970126221c91b8839001e10c419b4343a7fe11344d3432f812e024c44392371072003c218832f066f27fc22689a727fe00544ad432f812e024c443923703b228e415d801506290aee001800f06b60c645db816483b320e40018097012213fc0c080150702059405b84ad041e3c741508f088147000c4b486f3014504ae08f883909420054332895b27fe04aa08fc143023e08440ec82538dee283c1218255012e024c44392370caa023c51f84ff1e825644537421192561bdc516414386a2050c1a886fb03b324941878163812e024c4439237125e20e49ff80ad1235047e44388390006024c04b862b002a0cbc37b8a2d0dee29f404b8093110e48dc001862b1072003c2188a3f015a047a0a2c8c910a2) (ReplayFast.packedGroup 6 0xc3200cc74d0e9e1d2c12e82572e460c7c73685d1003206841e28cda81f3012439b95f529a60c4416f83371c824f7c74286e51d160c1c3a687571cd61dbc45f834306a2068c346874d0e9e1d4410b81b70e022ff46b094c3053e16142c38dd101f2064a0dbc74d0e9e1d446008d65053e530c6e885850b0e03e402181b686a331643808c5486873a141bc8342868f085c8f99204868739ac0d1829f2722374485880430f725e6219bc2871cd50cbe2a6854f276e39f43488e411fda0e2c73542df8e6e1cd439c817321420b7c37440498e6e57d439a87390d7e01247458715252a0b7e2aa85c080931cdcafa94d306220b7c37c86f30e9e1afc73586fb00922dd216fc6f90d7e39ac39b95f529a60cbc024c2e305be37b40248e2c865f1afc39b86ff0dd257d43c2877f0de61bec5ce8b6921fa071c27c8b7f00fa25fc5c3404980921afc14f8dd1063303c48f1807e86231cdcb6142ff8e9e0956180824f943e04aa0e0c18b0139069639a873b2bc5068e71682931cd5054e3a6874b19ba315c00c8da882a31e1c915971482970afcafa82ee82570544095814b04a9047e097811e8297052c332801506f2068c0a981c112ad052e0d183111dee05440a582ff0dee1bd459e84a11955052e17f81a50de61bd43d4814b094233d20d2c24f05fe1bcc0d2424f8622068c12782ff10521bdcb5d8233062a00545814315918a1c6ca68431182a204ac12ac1a305fe1bdc9448b58825704ac127c1a305fe1bcc944814a82570bfc37b882905fe04ac5af870116be068c33280150db22c0c0e0895f118904ae0d1817d02562cf20e7c7010eb644ca055c0ab0162306c1a7842324f6504c0d78076838b04d40e7937a8347068c0a84023801a22fc7fa88c120fe083c87a936320b2008c826823506d5068e09581a306f219940e082ff0346005458186cd17aa07140438bbc838b2ec40e2800d117e3fd401194ef0dfe53cc5e741a385fe1bdc0e2801504aa068c3ac82ff049e21ec3b788c90622091c5af4311838a005417f82550346093c43d87590ede23244288ff30c55093e119824f16062d7c09a88c50e3e534212ac2ff0dee071433281a50eb20bfc32a82550ede1aec08c9421167a2d64512865528424a6c2ff8b5484ab199400a81a5118241fc12a8233049e308212ac8bf1fea19540e281410cca069417f8911286a1a8c315848b04aa2d7c5ac92ef2d22100c1088b2a84ab02e40e2c2ff0de607140a5414184aa0502048c01501210c3e1aa955c861b0c04154c76d2d660aa436085cd1b190c261848b750df63582184c6f317090bd61358e6a85ab18341029580857700545d240c5818a04c214ac60d2001055e18f823302ad0a2636a951c83eb291c0fa88cc84ff40849b641dd83ba168a13dd5a922a5094e006836e848f10248b442258dae59f20eec4f318c503ce0f680f3198a331c0d3935881e7331c0798701199503ce0ee81f1044a332497e80f31985077666381dd25fa1b346614225999607c46638ea3080608941a786f7247a2d02112ccc703ba31ac0f8800d118220e466592fd198607c41078015177e3e14119862b002251b20f8ccc726b2331c0ee81f1251233220f8c1ed198e07c46628c1d19964bf4b488cc30d9a31aa108c3f5184d07c66639359198e069c0ee41ed998e077637b8b4082830ef4315408f982a2c3437b806e801b003400f8210801b084413f8757041e43f40068dad1a3a1bcc0618da2801b077410790fd03da00340f88894801b558c1078141011e43f40f68211048e00344078224801b08440068401245609fc3a984c3239a29d474a42478802183426194772de61ce489542258ba217f46cb400d89860844675800d1dfa384a0a0c1a70421023e2618211041e43f451b82250e9a194c047800d0282091a112c20f21fa4ad20f6c20f21fa1db468781ed07f5084613f8757041e43f45cc820f21fa196c74a87a883e30edc1ac41ed82ee4c1a0eec1dd0766082c107827f0eae43f43b68d0f1ad61b5435741dd8416083c87e83fa83b3165423596f283870e346c840038006469a0b7c00302dd06e6001971280db000c03641b780064fba0d8c003223d064e001920c8303000c8b7417180061e7a0b1c0030f49057e00188ce82bb000c849415bae16092a0a2c593098218bc2e04143807e4de2098cb7f0df635ea08fc0990f6e3fca089c6f316f5040637b8b80818f1bcc062c6f716f5030e12780a68177030c6c48d07115235fc36b89f10175030e6c386f7170602e43ed40bb9b0e1bd469a40b5816a0b5416c8e44816b387c1688e2081473aec3a78ebc813b03246fd40978d361b7a04acebb06da467a049c1a105ba4cc40ed86bd0495023ea1b862a80b70c347f681ee80671e3c0198af2801f003c57f40338fae12842064011825e0262007cafb252600440078262802310342038afb002a03d41d487d0801f2bec37b86cd1529000e00180331182003c13f875710fa064c98189fa801f003c04a8093129659944fd400f8006003c047803311821d643b7809510f608cc049805b0022235420494730dfe1c7c9d191a9061d0256049805b0006003c047803311821d643b786c110fa1b0c00888d5126e2564a5c8a66811f016c008808f13261b341bb40938dee016a047c05b006623040018f831345016e4cd800f14fa1024019846f001d)) (q (ReplayFast.packedGroup 6 0x37cc05280a18392376204bc9790c7e472c022800f012e0284088c0b70c7e1d3c3a6874b04910286284874b0e9a1b7c007800b0f0e1d441798de51b66116407b807f0f76215c23e80a10de655fa050c07d05720edc6f040978e9e1d2c3a6800b0f0e02841798248808b1d343a5804509b21b7a022c00f0016374472d8e2d01ee010c4bc863f239601fc28485230f7637b43e39394801f025c00782810e6a0a6c39b806502a21ad4077873716221ba2007c0c9008a05fc007957b0d7604ac04b800b050204340ca819109ce36d46fc8df51be2151c07b97d3274e1ee46fe90b102d2267470487d91bed03e6700868b1be9011600786bb0256139c022874d0e961d3c26180930ada26f2022c4c3295d003e09580970466002c3c2874d0f0e1dfc3a5874f0ea203e426988211ba2396c02280f7019217ec1408e4105f248843dc87c10fce208c0ca8ebb012a046c08e82cd1c2a386c1918185216a044400740f98256139c14d809681df1d343a784650a3a12aa04bc09700161d343c387511b86398403280f9050a087c73596a102a2398c07786871cda05ac61f811882d7370c0058e5101ee1cdc73286ef05ca37840a9c03f1d5103be730806502a2398c0058e5101ee1e143a687870efe1d3c3a880ef2e9e11947328a072da20b9c43394810f8605fcbe940ef8016394407b8e610a3a03bc50a8e6482a31d343a784cd22d903e604b8e6100160abc26c812a812f025c00587850e9a1e1c3bf874f0ea239446e18e6d05fa011407c82af1cd6087c38f92232d361ee4166885d281630c4ba88de105ce398c16885471c8e0c4c2d0818716ba2b6207ccdc3012e0a1400480f909a604aa07cc00b1ca203dc73697871cc5025e00580f9055e025c39a873b1ca2370c0048e6301ee011409592210daa1ee442e96731cd246f41cf8e5f02a21b94723918906f6383c852809c82a3370c0058e5101ee3acc73240f9812e1d3439b8751050a087c07c940b05ca1bbc23b84e706fd03e618d821f050a025c00580f90dca39446e18e6b1bc2391c16882f70e4a4b6208cc6e505dd03e607c827d0d06002c7288dc31cc63994022914281f311dc3c2852b0e9a1d2c13c8e6b1bc23994288904a812f002c04b82af06361aac7a740978e9a1d2c269809681df39842918de081db01140218e2480a7014c0d440eba74e37f200cc4c30255002e075800b06720a2cabd801901da07ec89b40ed8e6a31ea075c0190e6e0a24095400b8032002c02dc6d50255002e02d80192e2a0eb480c87370e6a03ac005405b81da016c07781f703e61cd439c85c481df0cb421640ed81da006439b82a1050e547409540ed8032016c1968e5f0e761e1c3a580ed1cbe1d3439d874f1dfa48f412a8b2681db1c4c632405b803233ac09540198e760064150828b00b603b407c80ef034a56ec84840ef80b603b439d80ef02d60eb421640ef8e9603bc02d8019054204646328e5e8233016c076873b247a406207cc74b0e9a006414b805b02a21b7cb8d80f9203103be3a5874d00320a5c02d815105460a2c15086df01da287c39d80ef2b76033a077c74f0d761d341818e230012370c1298043042e230483f80c92ec251e40409063047903b639b95f4819f1d3c3a690bc80b700643a5874d0dbe1e143c3874f0ea20cc4199805b040601f4ac08a1e80fb1d343a7938a80b70ccc3a6874b1de500663a6874b0032337c39b805b1cd6068c14f8dd1008657d403e90131e9e15542a88e851cfa34ac740407d8e6e006402d95f529a6068c735829f1ba2010c1438e4100fa1d2c1258e8b0dd20c1c19780cf05ea0de41a1834723ba03c46f640cf82fe39ac3c287370e6a1e1c3bf8739214202043dc80c90fce17ec0c68e150b8a44749e58e1a80b701f43a5801904960c4418f874d0e6a1cec3c38739019e0974076805b050e0a4c14f91812e3e404c07790ed02ea1714afc863127c2305c71b86891ce503be3a5824b0e9a09743ad8751007a4f0407786890e02387411b8da481df38bc11b815280b71d2c125873b0f0e03bc95c8e5f18ca016c00486890d1639b47318555202503be3a5824b0e6e039c07490131cda1a2420b800881db03bc196833500fa0c4439a873b0e720464076817b1cea5d549f09141074d04663a6874b019e01f43a7873909825bcc04940ef8e9a1d2c00c8ef280fb1d343a5807d01de033a07cc335065a2962077c3110e6e57d450f407d8f0a1e1c3bf8e6b03460a1c720821700fa05fc1db81ff2572032473885fb27ba063470a407d9cd60a7c149828706221cdc3a5873905ea04acb8f862d0a0257d480c4049819217ea00cc01906220124077874f26ea0c0c00687850e6e1dfc3798dad1b261be403e8d45038e3602024c311003201243a7874d0e6e1ce46d18d5f1b3e094c07c8d8b00fa1bd46bc8c6f1a7d03e618880ef8e6e57d412740498e6e57d43a7874d0e96033c10782ff1b3e012407780570dea1c8c38b81ff209615bc74340ef8e9a1d3c107830c80931d343a787372bea083c3a58193019d006639b95f529a60c443a6874b009203e408c8257041e09747f681b70dd238ec2a680191c860024384870705260a7c70e8dbd00860b7c0dc81b11c7e03bcb8d8a6a85bf075c20880ed148e563471b40198d821d5c3448018836f1d343a7820f0e6e57d40c9c7850efe1c5494a80e91f72) (q (ReplayFast.packedGroup 6 0x158c214924a80d7010c0058e510e6e1c8473680bf213e1b942aa8e651cc6449403582910ca208ea07bce230016394407b800b0e4e394207bd2050f8621e4021874d0e961d440f38da5046e5a6c06686f90ac502d60228019001e002c14080b51ca20a041428e6b01a209d410f800b0b3e1ca407b82cd0ea21d343a5803d04661cdc12e94d3058a0acc1728ca51bc24194a2291f081ef1d2c3a68da50f0a1d3c3a896a1281639842968258816b006439b8fed22a21baa022c0450502370a022c019008a3744068874b0e9a002c6e0800f1b9a1ca46d28a730ea200f407d8787056236ec05a957f046e0bcc1758c3f1fda372c1c3838b0a6237146db82fb03be057200cc0190232016c005800f022203dc00c86830f0e3a140a98e8b0d5639f40868e6b0502040a088c0f70032003c088811d0d3e1aac7428e8b02a7054471682811cd50546021872105fa0b6cb4d411d801e044413980f700321a0c3a6875100b639f4a63810d2d4238b402192210f722174b688e810dca05ea088c01902310436272812a82070bcc7168c3f00864884740913f224903de00c800b00b6396a02fc00b0b3e1d2c02f86c70d8a03be3a7875106020814117405f9146229440f87c306525f4c218817f04d5014671582811ccd006609586bb2a4a003e00c86bb02560144273800f00161d343a5805f1c42394c33682ab01de03446d2874b01a2092c005874d04ba05b43808e5c81df1aec49a405f80321aec007800b055604ac02880190d76139c261801901a21d2c3a686bb02560144abd800f00161d3c39c805f01de0c4c7f691c906ea024a077c74b0e9a369400587370f0e1d3c3a882eb173655fc0408e2504b2147c37740d18e6e083c20e93ec80bf1c9400c405182561334068805100be05ac077405f801e017c09584cd00a2034407b810300863aa40e48e7e820703dc2668e271d52010406ec1c91be5017e02880d1001e04ac26680dd01de017c06e804324421eec3e38ea9101a379a077c00f0016395471080431d51017e71381531bb10146068800f00160144284851d0a4638a472b81511bd10146068800f003204ac26680510e6655ec005874d0e9e03bc0818c3f00be39ec7148e570956010c91084570f7221749538e830a960442077c0d1001e014439980dd001603bc7148e571bd24814886880c81df1e143c380ee81a3014439987850f0e03446e580ef81de2834a9740d181a20474abd810d020604464bf857a821b04ac2668dc9001e36ec0058dc11b662034bd387c881a304ac2668dc908ba14e40078dbb0016370428485231b664e5421287c4816b36ec3368dc68103002c05a8ddf1bb20b3c6ee405180321aec00780d080330474007812b003204440ba818d030a13640288081021a2672040c1930f724884040419389b221740d181931c924f9472541a39c4e4f94712419390ba002c0158e5527ca394a0c2c00b1cb638b407b804303090636088812b0032003c00584d3099a396c716805101ee061603f87bb0f8e05ec716800b1cb62674081880d1bd905d6095800f02ea1334028811109a6002c72d80f700fe1eec3ff87b90fce204434180190f0a1e1c3bf80c90bf638b40058e5b08060e1c15882ab1fda40b48888e4f042a385416782f7220e061488e92c5047105d6088812b001e002c3c287870efe05d472d8e2d09ce39f407b804301923aa42fd8e8100c603ba0bac00f003204ac26c868302ea1cdc39a87390b8e03240c68397044e1baa0c6c00b054e44447008df31bfe37d4b268e0882eb1a0c8bf41118222047639b8545194d04460958dd109a6136400780190daa45fc6e98045022104666e88045851e370a00cc045001e04ac00c86d51c590066095804500321b546e840198256006402281190daa39f208cc043008a0064095868300161cdc39a811d09b2396c73886b5298e03dc17d831b00fe046408687b91d12217440b96d11d0104760228019122604aa08cc1e302e90206005807f010203740c38097839237e200cc019008b025c022856d02550116022800f0efe025c08c8e891ce2078c6e88e2d0086002c72d82fb01ee1e140ba8e7d0a8e403c85c811d057a05ee0158e4e82331cd43a6874b0e72046436f41758a7e06c20b5c00b01ee03740e48169819237e204bc735008a003c39c80970aea472c7a78119023b002c6e88e5b1c5a39c47448e8b01ee010c17d81e30a8606c204bc12b0e6e025c85091dd0a12003c005811d1ba2396c7168ded02a326549ca411d8e6a011439c811989a61702088cdc71b9236ecb268dbc81bb002c07b80f11bbd034600582aa812f159c09540458f0a1e1c3a787510a92011406880db01ba0b5452740458a92003c005804500a2025c73b8dd11cb638b407b810d0c7e15ec284807f0f761f1c42b93951bda4774740845b08f61e143c3877f0b4203b60e485fa812f1d2c3a686df09a6003c0228051001625e431f91cb0a12025c7298e551b8203b46fc81c90632377a076c1871c21025e3a6874b0dbe134c007804500a203b404b8e2681db003c02280510e9a1d2c36f80ed01ee01fc3dd87c712f218fc8e5850909a64e5408c81111bcd0466007804500a2025a076c74d0e961b7c269800f008a014404b8dc880a303b46e380511b75025e4bc863f23961424022800f012e36ec71280f700fe1eec3e388572e1e) (ReplayFast.packedGroup 6 0x1c735801989ae000439a874f0e7207042e34007801639440038e670e5255ec00087850e6a1cec3c3877f0e96509432381051eee259c16384551cbe036418d839f28d2022c007c421295d001e00087370e6a1d2c2a5812b09be13542b68e6b1cc6001c00486b50d16092c08494ae800f04acabd831b2e3615ca000c7350e72001c01581910b8a003c00c803d0056001c1e28195032200041db817f0192002c2cf8df5027a37c48cc80ea8057001c01e802b0032003c3a5803f1c7e03247018041039238ac97a8dea8083002c2cf874d0e9e02540e482cd00a237aa01fc02b0e4e0002003c00f005600043938e668003002c007803d0b3e00ac00c874d0e961d44022803f08620ec4220819f00020b340038e3705f60ca440f90e523e201fc0208042800f1d343a882f90652207c87290e7240a47c403f80070082011c6f98dfd1d920dec8b18df08003002c2cf80690f0a1e1c3bf832b103e206c87290e7240a47c403f80070082010c17c8001008e37cc7018dfd05360dec0b785fb1be238142dd80f8808f42940e48dd7024e378a021cddb039237d201fc00b001e00f42cf812b0056006402382ab0d761b54025803f00fe4de4b4d87c31c7e033417e82f710f2158c7218e310dca143471e403f808200fc02180a11be5012e005859f00be012c17c874b0ea2079c3a6874f04a61bec46088c91ac2336c6d3907f10a204e478081d12a525eb202fc2db1c39011e02280190e9a1d3c14d80471c82017c16680612302025410790cb1be9018600c8045032a03246fa405f808a0a6c00c80471c82003c71f800b007a167c095802b0e9a1d3c02f817f032a020c6fa84eb09d21f0c020806508c621e4b4d84ab019a465a02fd181041e432c6fa81c91bb6014601f90c923e1011e022800b001e00f42cf802b05f2011c193881f21ca439c041830502fe0142023c02b008a1d2c01e800f0e9a011c76582f90e9a083c02f80ef0d12336c6d3957918a9011e3a68751059a3b24023874b03ce0a6c11987850e6a1e1c3bf874f0e72012c09a86fb1ac2297462a83b701462bc409b85fa80971d2c3a68a50808b1d2c3a881e70016003c01e859f025600ac00c874d054e0abc11986bb0daa002417c804502fe020c3dc87c12162208c1938a51026a09941299081027101163a5875103ce1e143a687870efe1d3c02282e700824de437d8d6315e101163a6874f0ea201840b08ec903920b340a18de0807b00f40648db5032a370a01ec0c91b6a00f46e3800f1b9a01146e98537012e145c0524045801e373400c803d1b8e01140648db50e9e012c6e78dc302561cd439d874b015213ac16e86d50b76082c8de83a7230102a60078dcd007a371c02280c91b6a37240c480a5839236ca04bcdc3019236d4022802b003236f417c800f1b9a03ec3a6874f2cf2158c166887510ee025487388231b760ca480b843100a30de48c0404b8a6a07246d98517009603f2022c02b001e1c9c6e6403d801e3734015803d0e5201446e8403d805600f403280451b66025c00c8dbd05f2003c6e680fb0e9a1d3c193881d0f8e029411f80a90a12143c79f8a651b9502a63c3800b008a003c6e6802b01f600f46d98065012e00646de82f9064e20743e3882510f202941779679228a14c46e986e51b9502963a8874d0e9e24b428480a8812f1d3416682d10c7636fa022c03d26be01140078dcd187e372c298803d005600646de82f901f61d343a787292cf20c9c284881f2e9e43342318dc90d165b42028d22d0079011661f803d00ca1d343a882cd0e1500f600c812b00160aac267803d019207246da403d803236ec6de802b0e6a1ce46d987ab202e0de4aa797448057003c0058e591b82167c01587b921620064719874d0f0e1d2c095803d008a39440ca803300a2388415582170d76033c105918103920de4179826927b6508c54240518e96002c728874d0e6e0a6c72d8289034101160058168807b00ac3dd87c7001600f40c38df8807b05fc005874d0e9e1d44a4081c91bbe00fc8d780a51ca614249d9402b80161d343a787510816394c90291f100fe020c7108ddf008205fc6fc8e51012a520405b93b280330064007800b0e9a1d2c3a8802b1cb20114742803d01a2025c02880b5046e0b3c6d28e4d06423fb41d88cdc816b002c00780190e9a1d2c01580451d0a025c14087870e9e1d4405f82f305d63fb41db81210392380a04bc00f0056399a022c28f1ccd00ae00580190e761e1c05a802b051e011416680971fda3ff41c383b707ce037472d8e2d05b206f46f640dd80161d343a5874f0ea2034409080dd037637e206ec74d0e961d443948da52afe06ec6f94097859a0a3c3a6874b00d60344779406b8016396c71682cf1c9d0116015828f016a002c02280190e9a1e1c3a5874f0ea201ac7f68387076e0e2c07b80d1017e048417980970206037204bc00b012d040e3a6874b0e5219ac6d240f78016003c2cf80691cb638b47388e1500860bec0ef81811d161b947408531036101ae015828f001600643c380b505d602fc0358044817f1d343a580d1278101ae00587371cb638b40a88e8b063602fa015c0b50016003c022859f00320ac40358fed1ca2388c0158e4680d71aec130800b04ea394471180f705b648143e188790f761ffc3dc885d0086002c728874d00d65a6c06682fd05f6)))) (q (q (ReplayFast.packedGroup 6 0x2dfc035803d022501ae00080190f2e0a5201ec019007a1e5c10e803d008a199401580bb163e01ac0098b6e80d700643cb842f27ee197a01ec665005602ec0358b1f007a020e156905280d7199405d84a100d6034c001406b8056312c023c6f51869011605d8045151a011c37e8ac4808f011454680190c2601acac18263008e08dc808832115c9011e0228a8d003200ac0238a9f046616c4572406b80321e9c0158ae1153e195400186d92c3901160228ac509421ef2022c6f515c9000e204804500d62b4c237907f20c604cca5a804d046623dc204875d067e006499e8f4b086e187409c884d106632a40018585114e199c3278ae12d762b8a035c40920a610dc42688330097060c65440458812006c56f882b2ab100f658f8b6f00262a32015c03d1af600f400c802b25122dfa01ec03d00870834095403d817600ac5bd803d1922101c1d487ec807b28ec039402b8dee00646bd86d92a5a0066015803d0262005401e8bed003233440258a41005635ec021800d00e62304649907f06820d7c119806b0df234c2021c04b007a00ac6bd8165100500f637980bb005600545f58a3b0032333c022804b21fa2324063803d192201cc021403d880e00f482c40458096083c01586c3189200646678923017500ae00c804b017200ac0228cd08057012c0158051814e04aa015c001009601440158c4b001a230483f801517da19540a089110466090c1af833d1e6100ae01582430466012c028808301761bdc000804b0caa050448880b9163e083c7c28b31069e3cc2015c04b0caa050448880b90c5621eca1a86a3091602ec12988bf1fea1bdc5be802b29de100c1088b30810702e415d40518176012c00a840900a22fb413b8069909a10da028c04b0172005402881bf174901460258409005602e400a832116122df413b943511ae08cca39871f0269010e6248019199e091c05d40198176010c02880691922020c6bd801517d60d040258089041e1b04624812b1af2103c32d801904c20a22044c04b21fa51b47c288c1025e08cc41c80990fd9020e02180c500d31bec03480818de62dfa034c081002a01a402589dd0086020c5eb408180d2012c4ee820f00a2010c05d808104663e1437c8c7d0107007c5104081866612b4021935480d3012c4ee820f00a2005405d8965135e1bec7c2893104664c52028c0690666010c02580ff058a3d1c02840698086012c07f80c48087010c034804a808702040258d67025625d40214081809619540a085ff122235dc04086bb29ba173412d8d528103012c0438c4b017643f40e288c11aa641fcaac820315c901a600a8bed1ace2e92025c069009501fe1fa834f08460f949a5965e80fb1bfc380815a80d7047c34040699b0a1bcc6be84a102010196204882a80c3031c5bf405f917e23247fa8851292a4a5a02ac01518a1014e35888c880a334bc37a8802809734cc37a8d8480931bcc6254007800e43f2023cff915c1011637b8b4280871bdc1e14041802a300201fc0bd11a500f63aa842928da3e143d98705009a0b3c887402b8d82434200cd41506fa20c437f818e802f1db48d89065107608cc419950d16c1003e15986eb0dfe5184bc2837c80171d5499f9011106e4d042a182191031001e3aa86c10e4a1c5c99f92971786307c63688d5067e20e41be88b107a5000639c874f0e961dfc3c387350f0a0004003812b0116002c26f84d5298e003a005c12b0002001c39b874f0032062c01e94a70e9e04ac0008019031600f4003800b0116005c3a6874b0056397473c8e871d1639b439494af053236943368e2e80571d3c09580010032062c01e800b01161d343a5803f05ba024c015403f8e6a1d3c09580010032062c39c85c5002e00f42708785000e1cdc31381c90a5a112201ec00102561cd439c84d70b8d00ae72d87211d0900660008017000e002c3c287870efe032404e8e091bfe04f414c828d054a37cc6fa935b0bf5005e000812b09ba001c26894c70f0a1cd43c3877f0e961d3c39c808b001f171c064818b1c1238042fd94af0d0e092a003c001000e0a64064800700020a940158017001e04ac00087850f0e1d443a78089000e0a34b5b811b006a5604a40805500160bcc39a873b0e960904b8d89671eee0e9c040918104162a2a007c00b0f0e005c179812b001e001c00087850e9a1cdc3bf874b0bf6006414682892781005e3a5800f005604ac003800100161d3439b8787051a00f400b803f008207246f98df90cda36941448729057a428470182eb00a501063c287870efe03b201ec00102561e1439a87870efe1d3c3a8803d0bf65adc0c582e8807f07246ff403d8002001c146812b001e1cdc39a874b09a21ad412581c901f100ae015812a8033002c6f98df905b20012007c00f000e00040cc87850f0e1dfc00c803f2a2e00f40cb82a5009100fe007800700020a640cc800b0e6a1e1c39c807d2e36170417982eb0aaa0c5c4c0403d80021cd439c909b2a2d006600087850e9a1cd43a787510e72083c117918115ce491c84d812a801f001c0008199020a1bfc30a81eb0032003c99a401980161e1c0038001053204140f58f7705d606643a7874d0ea2365c1178231054a01aa003c0070256000404580191cd600043a6874b0e9e1d4439c809d2d6e046c4d8809280330064000402b81160002003c12b0002) (q (ReplayFast.packedGroup 6 0x577c3da40478022011a029c7cd05823cca008c12b002200243b686130802080c05340118122059400688c1001200441a78053025e1adc119815880a70d3c20091c306b6184cac080b7001a232442888c1110e0754943819d0356000c02a810b00d6014c09d8213246e15a4acd4055835606bc05b84011e8e0c2c06b4053863e01ac21c80f28023059400688c10012470c048883920fe004413185d126490136b8b807280131bec02986f3173a1d5449e89430eda00540f389dd0762003446388a1118220e483f88bf041e10c410580ff170e2ce4b6690f5009a1be411a8b69001209847fe827504f20d2c5ca86490e8a1cf4148869725fe1bfc384811708be1bb4607817102c613fc40d881500060c9415b8619289a3ec47de840303e9002602683790012086c1ec91b1033a0454201806d2b621934b5492ff0b12000a029c6fb0cca019c115800d0cca0154379814f00a62e7203ec76d04cd0156379807d0df62e1c02a86650ba6280a03ec6f300aa01f437d8a93164a250c2e8834f0ed62dd44c7858b23760524052407d8cca0de410340558cca004e009820520d21004011c76d0491004e101876d040a004c309879d00c1004e03e87450026008c0958205057241a41018b27040207e404180548027080c011956700262d9203ec07d04061db4102879d2d8627bc5b28097029501f610180230256081415c9069040207e406f805500fa2c9ca098b6480fb04ac15c94792e561aec03e408382560ae4a3c972b0d7655ec03ec9d1055101560f885cd19a5008e101820520d208040fc800d1ef6232442880830156173409580f300aa10dc21c8b4f063e1bec3798023263201f2011c0f3160e2de40118b2e80fb07a40a64055a0d203cc095807d0df601541a7800d11922144460888702ee1dac5e49545028a160430a80030bc642140ce80c516f101f61a7906901e604ac00688c1110e05dc1078d6521fe01f420180bf2e1a26c447683e70c2a1604aa98002815702bc05580c1098204aa055c2051ef60034460907f01550306057820520d2006c0418177040603040018583018e18542e140c7869e003446488511182221c2f19085033a335c0e180c5a4924caa05fc12b1362130ca2340af840a3dec00688c120fe080c10080550157049409786850255015601380548107081483484010396020c37d876d0d0a4f62041c76d177501f63b696b30eae50ec1079257080610645a785cd1b224bec0944029805202ac66e4029817e02bc1ad8da90862298c1fa807d0c1a3bcc0698029137a02dc04181d50c8a081445594811d7e124c05ec9bf24f502be64e843106ce031c77940ab9de602a410180aa815b00d489840ab9de62bcc06981da80fb01f405e8d8f14c6033c05593831b1e033c05e80ad000610dc4258849110e3fd43ca87930dfe1caca5097070bc102ae1a780cd24f602ac001819d15ae02bc83e407d9b1e315c03e80c9193901f600a80bd1b1e2ffc03e86192c6a4d04aa688d511ba08cc16d8839172210049a4407d97fe02f421880032cc6181c2c986150bf2067403e80c521c2055c9c140c9819e4cf205ecef3086203241b3407d97fe067403e8c9d0f3a024a057c84b1092221c7fa92f080fb337406283a921c20b6c5c84029937a33740d78da514c602dc6d480c9058a2b5c5b1807d063e02bc5ff8865017a00a428a40d18cc20e22067c6350c2a49aca8340cd8366181c162844d2baa567c37889e28193100c2048c1b18ad02be1628a63086a4cfc425872d0eba528483f835f18ae02bc03c8233069e306c52f91ce818f0ea44de40c583ca48ea05fc01517fd02be03c8c1b15ae02bc21140bd87e60bb205dc4e3025502d605b82c511a62b5c0398b63049a0cb44df8166802343d487c823300210006000908681530004ad040a7800223aa052c00101c5028e00095d081430004798409d800210ea04cc0012005025e0009206812b0004a9a4093800248ca041c00124b50206000847080d700042254065800218f2030c0010f15015621184188093181400140478de60ff2022c00124ee2d1a015c13528221eca00cc00120a9000e0958019000605f4668826f0032000c0be90d7155610bc0798763044a173c6664003802a04ac001802b17d6006421786d717be435cb5180f50b9e04fa015c00300a9004e16294ab03de104c18e82508007000c00986fb0101000e01580190026000c37986f91a62195c05b8c93079605e43bd402b803200ac01ed34d025500ae02480138026006486b8002802702ec009800300320f2ca758d7b1af2031c39f81cf062a0c7cb9f8c90802700ac04a8c4b0dee2c7c2508046800700f437d80130c6a02ec0228083000501160158044802700f4030802b00d6004c01e80bb0126025c03283ff20c5025e6ba81ad1aed024e05d803d00c200640498d730d9635dc4af85b08127041c00c401380c200ac0098045812e312a009c0930132011403080bb002600643cb93f71a9d024e030802b007a02ec0498d531aa206b461d409980c200ac05d8003188d024e030802b007a024c03540978dee00f2049c045002602ea035c6f71895018637d803d817600f4035806101a6000c049809580563122049c06101a655a402280bb00d6018406980030862540409b95490de6324c0398c4a81130cfc20495e880c300f4030406b80d6) (ReplayFast.packedGroup 6 0xbe00f876320d20a7401387972cfa24e460c40238136027c0114027804200bc9704025a6d649fc0e980210ec6007c01240218042435c2178763003e162c013829d24ca460c24680e922f658b2013c6d903a5008686b876302fa007c9fb86cb0ca60b2c3cb81d31f7619e433d80311f0d007e0108e9f003d008e06d915a803f007c2dc8020803f007c041402180461e043bc80208047275c01091f500c605f42c58023269a0ee4a9694eb261a497ca8080270292018c3b5801f0b163b1403b80810145009e03b94d4804755f4010c01f00e50076b32812a8037035c00d401980ce1bd402140098012006402a80328013008c0048075003a55ec0138035004200dc05540278caa0fd42d580270d9e13f4245806c803b0fd41a7801d2af6008c00480750caa0c3c309803f0141007601c834f012a007201cc65500450076011804d2af602141fa81af004d002600e8009009e06bc02c83f500ae011c37a806f00e6009e32a91ff0cfe127c01d89bf014e0b24a7d4009803a020c01c804f035e06ac00e805900a6011c5c68b630ae200240f0802700e5013e029801d00be01bc02785130255013e00e805f00de0fd4029860d00ca0754059804f04120c3c02b805900a2011c03d80ab080601fc9c38079011d01961fa801d008e014c187805f00de024c7998209002a016410281fd03920194a40901f1eae018c03f8d41042101b607290a080bf007437a805680b30064029c01d00aa2a2c101805280ab0074041801d0b7201ca029c79d0126013600e80828067007404180930f3a007401980430dee0152019c04d0066003a026c01d00661bdc02c40338b9e080c019403faa5e3ab433f40278916127c4fb402380e6007604480a900a606ac0d780230012013401392b9227a0072011c0890152008c02981af0356009c30686cd07ea0b141f296f70e8e1d141a78cb7282600fc15a92771ef243b46a14023a47a0224029834f017e0674054802700da222446b80d1132213b437f9237004603cca39805e80db415c044834900da0cf402980a9295200fe013803e80a70fd45e980890152009c36683f501b2037405e8ce700a602b401382c512520c748e840ad8c1a00d40a48cb70159014e30683f5016e014c03281d504460524a1340bd811202a4013860d07ea037c05b801500ca07541029481203e54bc05e40df8d9a01f206ec1fd011103663a3927a81131b34044807c813b02d40628002803b00744944089858a02dc30980931e8e1e7404e8088818b030c0628a4e8123005c048801500e20ea40f340d78dea005a020c04f0dee0102067c01500d9033606980728193177431940038bf2000a063c4ff000503163178002818718c400140c18c4e000a05fc1b3000502e63038002816b164c00140afac1a09ea053c227014d02961fa80a481570fd4a1440a784e208a2044d66914d902060ec8080805353bc014406d83ce022437a86f300da128400340018002132a052c3570699025e09680768053069c0474007800e00a2019c007006502460038122811f001c125408b800e29e2044c007139901d600380748107001c1ea407d800e26f2039c0071de501c60038ce480df001c5b5406d800e2f72035c007197d019e0038d3a80bf001c6214059800e2dda02bc007173501560038b8880a3001c5a6404f800e2e7a023c0071291010e0038d988083001c6d8402b800e3532011c0071ae1006e0038c84802f001c6524013800e3182007c0071ad900261f09486800f0024003800daba604aa004c009000e00345b2400981a6001e00380b9001d001e0098009000e015c57840078ba2001c0048013009e3582009c12b001e030c009400f8eda003c01180410036005c9ec401b8046010400d800f0ba604ac4ba802b0dfa2b0a015c0410056001c0078051046604ac4ba820303da02248ab4041801e04ac4ba85d10b9a008c3b680410086080c54540438dfa080c56340418256003c4ba8041001e00ac02882330046001c3b6975d01125a52020c00f0056008c00380510466173437e83731a7a16c465d402b801e010c020800e8047003c2ff802b001e001c01190fd118241fc02394b504660142023c02b004643f4460907f001e001c02880410caa0504488823304860d7c19e80a0808300441a24023801e00ac01180070082011c2e8820f00e1011e43d8233025625d404484988083003c09589750dee1bd4493402b801e04ac4ba8452804704ac007801792ea12ea007c3090ba2280c1028022800f001c007801192ea04aa007c0b91645001e00486a1000e00542e6813e800f0024020801500de003c5da80111786101c37b805f00b2001a008c0150152023a007c20b002a00244b5808f016a2e3a006d1c30255002e7a180028013002c06980088017004400482cd0cca1db4006812b13ba55ec37c804700561aec36186bf00fa412caca8c371a9632f42e8865b159a022c0058c81019a06d492185c926fa139a005c409067e002c007831f002d00ae37c800d0012277400886f32b2a30dc6a58cbd0ede102446488510056577c641402b8802097c015806e801b015402380672af6003400883f0801b002400688c1110e0d3c60d82c524f6100c0ce8ea30dfe1bb42769237019a000a033c0111651015602a80470022080c33285d112dd01560088b290df2003446488510022))) (q (ReplayFast.packedGroup 5 0x7c016c00d0056173c0164003816a019c3c08002803f003400f80470256173c02f80350de61bd437b8041008a431401b401fa0c641fc4258f0100f6173c02f801e80f70034831907f10963c046b7906320fe212c780804d8256003437986f51aca25d46964003809a31140014079801a00cc03c8f3f19d201543c0807280f3124c2418613013201cc0108240809f173c0074021809e008203bc29f004101d6143802080b70a4c010405385320082028c2810041012602d804900a60144015812b005e015c03a803980a21e0c3c08038805f00bc010407589860162018c057006101ae09f85cf17c100fe379803e80b301342e385c3006202d201cd0a500d5009e02c8026804b00945d68038800f55dc003400b80160912039c00b1c3101c60058faa80df002c848406d8016059a035c00b1f29019eaa1800680cb002c5644063ac8e001a02fd6a3000d0166005958c80af002cad44055915e001a029c775000d01463cb8006809f1dc4003404d8ec6001a024c761000d011e00580f2808b002c65d40438016109a020c00b19a500fe0058aac807b002c557403b80162f1201cc00b178d00de0058b44806b002c66a40338016186a017c3cb000d00b637986f50dee30f461984a1163900ae01e80068053002c08580ae804f002c904402580162e845d14023801603cc2048ba6804304aca938006803f366c1c786f70dea2e2c2508d3c80370c1c0af40198f2a1c6431c401780364cf2009c6dd000d003e136813e801705f4003c00d000e020c09580072cca01f2004c00b0182030c024856f018e002c93480c4800f001c007807301162882003c00f00e6001c0048090801f006400380170942002400780410bfe010c00f86190026514c27690050255004e44588db02aa021c009401f8caa031c00591b514de05cc116801e8033033c0038071000e005c25080410942101c02b801905b60b5c0109104803341941699010802f002400b400780321bcc00e800680331bdc00c863501061bcc003897527b1006e30a86190015006600c80830de60044003401980121bcc00386f509420064015801b015201aca0084070566008c8d880ce804701ac41f88dd005100863db91b0803f02d4070400d803e0034066401f803e08841e5801f13ae1e040e995430da6009200fc0210ec6007c0139069053a5554087858b0c1e19740169083003e1d8c834829d004e00840be80230b8a45ec06d80e701aa03a406989d9067602348c1804504e61b4c1554023805a00bc2c5860f0cba007c3b19069053a009c01085532bc2008c369877501a6276465a804504e64c2cacc8b49238e031c018c1eb0191) (q (ReplayFast.packedGroup 4 0x226400c86150c32000a003c00d000a000409b804700ca10246208007001a00b4007400580be04fc004802b0b9e0012004c12b02fe00241bc8001025e017c02a802700ae00e402c8e9b09a2014ca0c800d009e425c0354009801200ac006813f0b9e2e9a004c06300562c0437b8baa800b00340118be88003007c00a8017003a2e3c00f8015005600d402180250052001400b957b003a05fc2568f4701320144126823f057e00840248057003601c401c81dd27920004004803100a6090474d402980c6005a002c01700c6005c19a805b00ea0cb403b802b002a007c01a957b003a05fc01482e105860b8c09f802500860124037803300ae3d4c03881d7000a07340308021003607740008079013a13ac2ad827f0505006e0248394800b3ca474b8f391e5a01cc0028f371e76085c05c80f10c2e1a2400d402980b6005c196957b02fe100417880b1009200a40de81c9012e534a01ac01700560b1401a832d00da1d1402494d2806b005c03180172786014c56b805d058a55ec0528e13070a119423591dd0175005e00a8017003e017c09f800d0dee173c5834017802a017c00f813f161e302c01d86fd17b600ac00b80ca803f007c01a8037001a00ac2e78c40806f00d402f801f0056313a01ac05f006a007c37b86f30056313400e8b20806b) (ReplayFast.packedGroup 3 0x958013005e001400080030022051a002c01d00070004002803f001a001c0018613000a005400080f50012100405b95810de62bd40cd8263058a02945b1800a8013000450140078002018c50140058002005407a8afd000a00ac5504005801a2bc401e8ad90812414c097896f0c26280c20080b70cae01240ea8263086e2bdc05f88b71091000e4b78001802a00ac0068001000a04dc001804d1add000e0068005000204dc023800700063104025800d0002001409b8047106601a2001c12b001a001c0bf8005000204dc023805f001e10dc424884f1fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38262 : (runProg 6 (evenMask 217) (s38262,get4 s38262 0) p38262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h78 h80 h84 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R u78 Z795 78) 80),Z4527,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5407 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2377 126),Z6142,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3729,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z998 84),Z4768,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1738 u36 36),Z5536,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2612 u118 118),Z6666,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z363 71),Z4026,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5193,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1909 117),(R Z5681 u36 36),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2830,Z6983,Z2830,Z2830⟩⟩,⟨⟨Z548,Z4326,Z548,Z548⟩,⟨(R Z1365 u28 28),Z5290,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2083,(R Z5829 u120 120),Z2083,Z2083⟩,⟨(R u126 Z3202 126),Z7510,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4566,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1590,(R Z5440 u120 120),Z1590,Z1590⟩,⟨(R Z2423 u43 43),Z6358,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z247,Z3789,Z247,Z247⟩,⟨(R u84 Z1014 84),(R Z4810 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1758,Z5579,Z1758,Z1758⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z422 65),(R Z4207 u36 36),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5215,Z1197,Z1197⟩,⟨Z1957,(R (R (R Z5706 u36 36) u120 120) u127 127),Z1957,Z1957⟩,⟨Z2888,(R Z7043 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z620 u14 14),(R Z4366 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1390,Z5313,Z1390,Z1390⟩,⟨(R u44 Z2151 44),Z5855,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3318,(R Z7591 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R Z4640 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u80 Z1638 80),(R Z5470 u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2490 80),Z6442,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u7 Z306 7),Z3859,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,(R (R Z4848 u36 36) u127 127),Z1054,Z1054⟩,⟨(R u107 Z1796 107),Z5610,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2671,Z6895,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z467 78),(R Z4243 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1242 57),Z5237,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1996 7),(R Z5740 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7203,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z4419 u127 127),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u84 Z1434 84),Z5345,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5986,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3357,(R Z7690 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z4687,Z917,Z917⟩,⟨(R u1 Z1675 1),(R Z5506 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6538 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3982,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,Z4877,Z1104,Z1104⟩,⟨(R Z1865 u108 108),(R Z5644 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2757 117),(R Z6949 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z490,Z4275,Z490,Z490⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5258,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2052 u36 36),(R Z5776 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),Z7338,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4467 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,Z5376,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6062 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R Z7761 u28 28),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 (R u78 Z799 78) 80),Z4534,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1560,(R Z5415 u120 120),Z1560,Z1560⟩,⟨(R u126 Z2386 126),Z6166,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3737,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1002 84),Z4773,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1743,Z5545,Z1743,Z1743⟩,⟨Z2620,Z6702,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z367 71),Z4031,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5200,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1924,(R Z5687 u36 36),Z1924,Z1924⟩,⟨Z2843,(R Z6995 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z573 80),Z4332,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨(R u57 Z2100 57),(R Z5837 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),(R Z7524 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4571,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1602 u127 127),(R Z5447 u36 36),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2431,Z6378,Z2431,Z2431⟩⟩,⟨⟨(R Z271 u14 14),Z3821,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1018 84),(R Z4826 u36 36),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1762,(R Z5586 u127 127),Z1762,Z1762⟩,⟨Z2657,(R Z6843 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z430 65),Z4214,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),Z5222,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1974 u118 118),(R Z5714 u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2897,Z7086,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z626 78),Z4383,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1421,Z5320,Z1421,Z1421⟩,⟨(R Z2183 u108 108),(R Z5862 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3323,(R Z7596 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z4655,Z899,Z899⟩,⟨Z1643,Z5482,Z1643,Z1643⟩,⟨Z2507,Z6462,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z314 7),Z3864,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1067 117),Z4853,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u107 Z1808 107),Z5615,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6900,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u78 Z473 78),Z4248,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1268 121),Z5242,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2012 71),(R Z5750 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7248 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4430,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1439,(R Z5353 u36 36),Z1439,Z1439⟩,⟨(R (R u107 Z2240 107) u108 108),Z6002,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3375,(R Z7695 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R Z4698 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1695 65),Z5510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2572 54),(R Z6558 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z331 71),Z3990,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,Z4884,Z1119,Z1119⟩,⟨(R Z1869 u108 108),(R Z5652 u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6959,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z514,Z4291,Z514,Z514⟩,⟨Z1322,(R Z5265 u120 120),Z1322,Z1322⟩,⟨Z2058,Z5781,Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R Z7357 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4486 u36 36),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1497 u125 125),(R Z5381 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2321 u61 61),Z6078,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,Z7796,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z803 80),Z4546,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1572,Z5421,Z1572,Z1572⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6202,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1006 84),Z4778,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1750,Z5560,Z1750,Z1750⟩,⟨Z2632,(R Z6721 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z387,Z4044,Z387,Z387⟩,⟨(R u71 Z1165 71),Z5206,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1931,(R Z5693 u36 36),Z1931,Z1931⟩,⟨(R u117 Z2863 117),(R Z7000 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u80 Z578 80),Z4346,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1378,Z5301,Z1378,Z1378⟩,⟨(R u121 Z2119 121),(R Z5842 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7529 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z4584,Z859,Z859⟩,⟨Z1606,(R (R Z5453 u36 36) u127 127),Z1606,Z1606⟩,⟨(R u107 Z2440 107),Z6402,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u78 Z290 78),Z3825,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1022 84),(R Z4838 u36 36),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5592 u36 36),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2661,Z6887,Z2661,Z2661⟩⟩,⟨⟨Z443,Z4224,Z443,Z443⟩,⟨(R u84 Z1213 84),Z5227,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1981 7),(R Z5729 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7130 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4396,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1425 84),(R Z5328 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2188 u108 108),(R (R Z5872 u120 120) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3331,(R Z7633 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z4668,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u80 Z1651 80),(R Z5493 u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2522 57),(R Z6494 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3880,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z4858 u127 127),Z1079,Z1079⟩,⟨Z1848,(R Z5629 u120 120),Z1848,Z1848⟩,⟨Z2700,Z6920,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z479 78),Z4259,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1276 121),(R Z5247 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),Z5763,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7309,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4444,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1461,(R (R Z5360 u36 36) u120 120),Z1461,Z1461⟩,⟨(R u44 Z2258 44),Z6022,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3382,(R Z7739 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R Z4707 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),Z5519,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z6594,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4004 u36 36),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u118 118),(R Z4891 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1894 u53 53),(R (R Z5660 u36 36) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6972 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4303 u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1337,Z5270,Z1337,Z1337⟩,⟨Z2071,(R Z5788 u127 127),Z2071,Z2071⟩,⟨Z3104,Z7391,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z746 71),(R Z4495 u36 36),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1533 126),Z5397,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2334,Z6102,Z2334,Z2334⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3525,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z4559,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1581,(R Z5431 u36 36),Z1581,Z1581⟩,⟨Z2404,Z6262,Z2404,Z2404⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3762,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),Z4788,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1754,Z5572,Z1754,Z1754⟩,⟨Z2642,(R Z6754 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u1 Z398 1),Z4195,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5210 u36 36),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u54 Z1940 54),(R (R Z5699 u36 36) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u54 Z2881 54),Z7022,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4358 u120 120),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1385,(R Z5306 u127 127),Z1385,Z1385⟩,⟨(R u121 Z2126 121),(R Z5850 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),(R Z7578 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z4627,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5463 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6418,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z296,Z3837,Z296,Z296⟩,⟨(R Z1047 u53 53),(R Z4843 u36 36),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1791 u43 43),Z5598,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,(R Z6891 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z460,Z4232,Z460,Z460⟩,⟨(R u84 Z1225 84),(R Z5232 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1990 7),(R Z5735 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7143,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z651,(R Z4411 u120 120),Z651,Z651⟩,⟨(R u84 Z1429 84),(R Z5337 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2232 107),Z5966,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3351,Z7642,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R Z4682 u120 120),Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z5498 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6514,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R Z4865 u120 120),Z1088,Z1088⟩,⟨Z1856,Z5638,Z1856,Z1856⟩,⟨(R u84 Z2707 84),Z6926,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u78 Z483 78),Z4270,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1282,(R Z5253 u36 36),Z1282,Z1282⟩,⟨Z2024,(R Z5771 u120 120),Z2024,Z2024⟩,⟨(R u57 Z3022 57),(R Z7322 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4458 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5367,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 (R (R Z2266 u36 36) u43 43) 44),Z6046,(R u44 (R (R Z2266 u36 36) u43 43) 44),(R u44 (R (R Z2266 u36 36) u43 43) 44)⟩,⟨Z3388,(R Z7752 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨(R u84 Z952 84),(R Z4724 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1729,(R (R Z5529 u36 36) u120 120),Z1729,Z1729⟩,⟨(R Z2607 u118 118),Z6626,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z341 7),Z4019,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z4896,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1900 117),(R Z5666 u36 36),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6976,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4314,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1341,(R Z5276 u127 127),Z1341,Z1341⟩,⟨(R Z2079 u120 120),Z5823,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3120 u108 108),(R Z7502 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R Z4510 u36 36) u127 127),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u126 Z1541 126),(R Z5402 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u125 125),Z6126,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u78 Z796 78) 80),Z4530,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1553,(R Z5409 u120 120),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6150,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3732,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z4770,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1739,(R Z5539 u120 120),Z1739,Z1739⟩,⟨Z2613,Z6670,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),Z4027,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5196 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 Z1911 117),(R Z5682 u36 36),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2832,(R Z6992 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u44 Z550 44),Z4327,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1369,(R Z5291 u127 127),Z1369,Z1369⟩,⟨(R u57 Z2089 57),Z5830,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z7511,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4567,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1591,Z5441,Z1591,Z1591⟩,⟨(R Z2426 u43 43),(R Z6362 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R Z268 u14 14),Z3795,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1015 84),Z4815,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1759,(R Z5580 u127 127),Z1759,Z1759⟩,⟨Z2652,Z6818,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z424 65),Z4210,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5217,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1963,(R (R Z5707 u36 36) u127 127),Z1963,Z1963⟩,⟨(R u54 Z2890 54),Z7044,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4367 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1391,Z5314,Z1391,Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5856 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,(R Z7592 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z4647 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u80 Z1640 80),Z5471,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2495 80),Z6446,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u7 Z308 7),Z3860,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1056 117),Z4849,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u107 Z1799 107),Z5611,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2677,Z6896,Z2677,Z2677⟩⟩,⟨⟨Z469,(R Z4244 u120 120),Z469,Z469⟩,⟨(R u57 Z1244 57),Z5239,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1997 7),Z5741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7205 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4422 u36 36),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1435 84),Z5346,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5990 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3359,(R Z7691 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z4688,Z935,Z935⟩,⟨(R u65 Z1689 65),(R (R Z5507 u120 120) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6542 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3983,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z4878,Z1105,Z1105⟩,⟨(R Z1866 u108 108),Z5645,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2758 117),Z6950,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z493,Z4283,Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5260,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2053 u36 36),Z5777,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7348,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4470 u36 36),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,Z5377,Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),Z6066,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3417,(R Z7768 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 (R u78 Z800 78) 80),Z4535,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1563,(R (R Z5416 u120 120) u127 127),Z1563,Z1563⟩,⟨(R u126 Z2388 126),Z6178,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3739,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1003 84),Z4774,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1744,(R Z5548 u120 120),Z1744,Z1744⟩,⟨Z2623,Z6710,Z2623,Z2623⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4038 u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1158 71),Z5201,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1925,(R (R Z5690 u36 36) u120 120),Z1925,Z1925⟩,⟨(R Z2848 u53 53),(R Z6996 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z574,Z4339,Z574,Z574⟩,⟨Z1375,(R Z5297 u127 127),Z1375,Z1375⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5838,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7525 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z4578 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1603 u127 127),(R Z5448 u36 36),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2432 107),Z6382,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u78 Z287 78),Z3822,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1019 84),Z4830,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1763,(R Z5587 u36 36),Z1763,Z1763⟩,⟨Z2658,(R Z6846 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z4215,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u20 20),(R Z5223 u36 36),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z1975 u118 118),Z5715,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4384,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1422 84),(R Z5324 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2185 u108 108),(R Z5866 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3325,Z7598,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z4662 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u80 Z1646 80),(R Z5485 u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2509 57),Z6466,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3866,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1070,Z4854,Z1070,Z1070⟩,⟨Z1814,(R Z5616 u127 127),Z1814,Z1814⟩,⟨Z2694,Z6905,Z2694,Z2694⟩⟩,⟨⟨Z476,(R Z4251 u127 127),Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5244 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),(R (R Z5751 u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4431,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u84 Z1440 84),(R Z5356 u36 36),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2241 107),Z6006,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3376,(R Z7696 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z4699 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1698 65),Z5511,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2573 54),(R Z6562 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z332 71),Z3996,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u118 118),(R Z4886 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1870 u108 108),(R Z5653 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6961 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z515 u43 43),Z4292,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1326,Z5266,Z1326,Z1326⟩,⟨Z2061,(R Z5782 u127 127),Z2061,Z2061⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7365,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4490 u36 36),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1498 u125 125),Z5391,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2323,Z6082,Z2323,Z2323⟩,⟨Z3425,Z7836,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z809 80),Z4547,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1574,Z5425,Z1574,Z1574⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6214,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4781 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1751,(R Z5563 u120 120),Z1751,Z1751⟩,⟨Z2634,Z6725,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z389 1),(R Z4046 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5207 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1934 54),(R (R Z5695 u36 36) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u117 Z2864 117),Z7003,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u80 Z583 80),Z4347,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1379,(R Z5302 u127 127),Z1379,Z1379⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5844 u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7530 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z4586 u127 127),Z864,Z864⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5454,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2451 u127 127),Z6406,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u78 Z291 78),Z3830,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1023,(R Z4839 u36 36),Z1023,Z1023⟩,⟨(R Z1788 u36 36),(R (R Z5595 u36 36) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,Z6888,Z2662,Z2662⟩⟩,⟨⟨Z450,Z4227,Z450,Z450⟩,⟨(R u84 Z1219 84),Z5228,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1984 7),Z5730,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7132 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z635 78),Z4399,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1426,Z5333,Z1426,Z1426⟩,⟨(R u107 Z2226 107),Z5954,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,Z7634,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z4670 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u80 Z1652 80),Z5494,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2535 121),Z6502,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u54 Z1080 54),Z4860,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1850,Z5632,Z1850,Z1850⟩,⟨(R u84 Z2701 84),Z6921,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z480,Z4263,Z480,Z480⟩,⟨(R u121 Z1277 121),(R Z5248 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),(R Z5765 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z7310 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z696 78),Z4446,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5361 u36 36),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2261 44),Z6026,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3384,(R Z7740 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R Z4721 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1704 65),(R Z5522 u36 36),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6598,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z337 7),Z4006,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u118 118),Z4892,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1895 u53 53),(R Z5661 u36 36),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6973,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4304 u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1338,Z5271,Z1338,Z1338⟩,⟨Z2074,Z5817,Z2074,Z2074⟩,⟨Z3115,Z7489,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4502 u36 36) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1535 126),Z5398,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4561,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1582,Z5432,Z1582,Z1582⟩,⟨Z2409,Z6286,Z2409,Z2409⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3763,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1011 84),Z4793,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1755,(R Z5574 u120 120),Z1755,Z1755⟩,⟨Z2645,Z6755,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z415 65),Z4199,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5211,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u54 Z1943 54),(R Z5700 u36 36),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2882 54),Z7024,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4359 u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1386,(R Z5310 u120 120),Z1386,Z1386⟩,⟨(R u121 Z2128 121),(R (R Z5851 u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R Z7588 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z4628,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1634,Z5465,Z1634,Z1634⟩,⟨Z2482,Z6422,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z302 7),Z3841,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1049 u53 53),(R Z4844 u36 36),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1792,Z5601,Z1792,Z1792⟩,⟨Z2666,Z6892,Z2666,Z2666⟩⟩,⟨⟨(R Z462 u14 14),Z4235,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1232 u120 120),(R Z5234 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1992 7),Z5736,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7144,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4414,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1430,(R Z5339 u127 127),Z1430,Z1430⟩,⟨(R u107 Z2233 107),Z5974,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3352,(R Z7643 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R Z4683 u120 120),Z909,Z909⟩,⟨(R u1 Z1666 1),(R Z5500 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6526,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u54 Z1089 54),Z4866,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1857,(R Z5640 u120 120),Z1857,Z1857⟩,⟨(R u84 Z2708 84),Z6929,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u78 Z484 78),Z4271,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1288,(R (R Z5255 u36 36) u120 120),Z1288,Z1288⟩,⟨Z2030,Z5772,Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z7332,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4459 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1473 u61 61),(R Z5370 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u44 (R (R Z2267 u36 36) u43 43) 44),Z6050,(R u44 (R (R Z2267 u36 36) u43 43) 44),(R u44 (R (R Z2267 u36 36) u43 43) 44)⟩,⟨Z3390,(R Z7753 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3708,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z958,(R (R Z4726 u120 120) u127 127),Z958,Z958⟩,⟨(R Z1734 u36 36),(R (R Z5531 u36 36) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2608 u118 118),Z6630,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z4020,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z4901 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1902,(R (R Z5669 u36 36) u120 120),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6980,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4315,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1358,Z5286,Z1358,Z1358⟩,⟨(R Z2080 u120 120),(R Z5825 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3121 u108 108),Z7503,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z4511 u36 36) u127 127),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5403,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2345 u125 125),(R Z6130 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R u78 Z797 78) 80),Z4531,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1554,Z5410,Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6158,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u84 Z181 84),Z3733,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1000 84),Z4771,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1740,Z5540,Z1740,Z1740⟩,⟨Z2617,Z6682,Z2617,Z2617⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4028,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1146 7),Z5197,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 Z1914 117),(R (R Z5684 u36 36) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2834,(R Z6993 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u44 Z555 44),Z4330,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨(R u57 Z2091 57),(R Z5835 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),Z7513,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3551,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4568,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1600,(R Z5443 u36 36),Z1600,Z1600⟩,⟨(R Z2427 u43 43),Z6370,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R Z269 u14 14),Z3800,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1016 84),Z4820,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1760,(R Z5584 u120 120),Z1760,Z1760⟩,⟨Z2655,(R Z6829 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z427 65),Z4211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1204 u20 20),(R Z5219 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z1971 u118 118),Z5710,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2891 54),Z7062,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R Z624 u14 14),Z4371,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1392,Z5316,Z1392,Z1392⟩,⟨Z2171,(R Z5860 u120 120),Z2171,Z2171⟩,⟨Z3321,(R Z7594 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3612,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,Z4651,Z895,Z895⟩,⟨Z1641,(R Z5472 u127 127),Z1641,Z1641⟩,⟨(R u80 Z2500 80),Z6450,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u7 Z309 7),Z3861,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1058 117),Z4851,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u107 Z1802 107),Z5612,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6898,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z470,Z4246,Z470,Z470⟩,⟨(R u57 Z1248 57),Z5240,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),(R Z5744 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7217 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4426,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u84 Z1437 84),(R Z5349 u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5994,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3372,(R Z7692 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z4690 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5508 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6546 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z329 71),Z3984,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z4880 u120 120),Z1108,Z1108⟩,⟨Z1867,(R Z5650 u120 120),Z1867,Z1867⟩,⟨(R u117 Z2761 117),Z6953,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z499,Z4284,Z499,Z499⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨(R Z2055 u36 36),(R Z5778 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3048 121),(R Z7355 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4471 u36 36),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1495 u125 125),(R Z5379 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6070,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3420,Z7780,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 Z801 80),(R Z4542 u120 120),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1564,(R Z5419 u36 36),Z1564,Z1564⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6190,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨Z189,Z3741,Z189,Z189⟩,⟨(R u84 Z1004 84),Z4776,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1746,Z5549,Z1746,Z1746⟩,⟨Z2626,Z6713,Z2626,Z2626⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4039 u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1161 71),Z5202,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u54 Z1927 54),(R Z5691 u36 36),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2849 u53 53),(R Z6998 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z575,Z4343,Z575,Z575⟩,⟨Z1376,Z5298,Z1376,Z1376⟩,⟨(R u121 Z2115 121),(R Z5840 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,(R Z7526 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z4579 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1604 u127 127),(R (R Z5451 u36 36) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2434 107),Z6394,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u78 Z288 78),Z3823,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1020 84),Z4832,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1764,(R Z5588 u36 36),Z1764,Z1764⟩,⟨Z2659,Z6884,Z2659,Z2659⟩⟩,⟨⟨Z436,Z4216,Z436,Z436⟩,⟨(R u84 Z1209 84),Z5224,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1976 u118 118),(R Z5716 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2941 57),Z7098,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4391,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1423,(R Z5326 u127 127),Z1423,Z1423⟩,⟨(R Z2186 u108 108),(R (R Z5867 u120 120) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3326,Z7603,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z4663 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u80 Z1649 80),Z5488,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2515 57),Z6474,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3868,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z4856 u120 120),Z1076,Z1076⟩,⟨Z1845,Z5625,Z1845,Z1845⟩,⟨Z2695,Z6911,Z2695,Z2695⟩⟩,⟨⟨(R u78 Z477 78),Z4254,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1271 121),Z5245,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),(R Z5752 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7255 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4432,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1443,(R Z5357 u36 36),Z1443,Z1443⟩,⟨(R u44 Z2254 44),Z6010,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3378,(R Z7735 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4702,Z943,Z943⟩,⟨(R u65 Z1700 65),Z5515,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z6566 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z333 71),Z3998,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1125 u118 118),(R Z4888 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1871,(R Z5656 u36 36),Z1871,Z1871⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6965,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z517 u43 43),Z4295,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1328,(R Z5267 u127 127),Z1328,Z1328⟩,⟨Z2067,(R Z5786 u120 120),Z2067,Z2067⟩,⟨Z3071,Z7383,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z742 71),(R Z4492 u36 36),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),(R Z5394 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2330,Z6094,Z2330,Z2330⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z4548,Z811,Z811⟩,⟨Z1579,(R Z5428 u120 120),Z1579,Z1579⟩,⟨Z2401,Z6226,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),Z4782,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1752,Z5566,Z1752,Z1752⟩,⟨Z2635,(R Z6738 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z392 1),Z4191,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5208,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1936 54),(R Z5696 u36 36),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7010,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z584 80),Z4348,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1381,(R Z5304 u120 120),Z1381,Z1381⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5845,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7567,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z4587 u127 127),Z873,Z873⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5456,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6410 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨Z1044,(R Z4841 u36 36),Z1044,Z1044⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5596 u36 36),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2663,Z6889,Z2663,Z2663⟩⟩,⟨⟨Z454,Z4228,Z454,Z454⟩,⟨(R u84 Z1220 84),Z5229,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1986 7),(R Z5731 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7135 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z641,Z4403,Z641,Z641⟩,⟨Z1427,Z5334,Z1427,Z1427⟩,⟨(R u107 Z2228 107),Z5958,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3339,Z7636,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z4674,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1654,(R Z5496 u120 120),Z1654,Z1654⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6506,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z4862,Z1082,Z1082⟩,⟨Z1851,(R Z5635 u120 120),Z1851,Z1851⟩,⟨(R u84 Z2702 84),(R Z6922 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z481,(R Z4266 u36 36),Z481,Z481⟩,⟨(R u121 Z1279 121),(R Z5251 u36 36),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),Z5768,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z7314,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4447,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5362 u36 36) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 (R (R Z2263 u36 36) u43 43) 44),Z6030,(R u44 (R (R Z2263 u36 36) u43 43) 44),(R u44 (R (R Z2263 u36 36) u43 43) 44)⟩,⟨Z3385,(R Z7742 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),(R Z4722 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1706,(R Z5525 u36 36),Z1706,Z1706⟩,⟨Z2596,Z6602,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z338 7),Z4010,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R Z4893 u127 127),Z1129,Z1129⟩,⟨(R Z1897 u53 53),(R (R Z5662 u36 36) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6974,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u107 Z526 107),Z4306,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1339,(R Z5274 u120 120),Z1339,Z1339⟩,⟨(R Z2077 u120 120),Z5818,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),(R Z7491 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4504 u36 36) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5400 u120 120),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2339,Z6118,Z2339,Z2339⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4564,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1584,Z5433,Z1584,Z1584⟩,⟨Z2411,Z6350,Z2411,Z2411⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),(R Z4796 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1756,Z5575,Z1756,Z1756⟩,⟨Z2647,(R Z6769 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z418 65),Z4203,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5212,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1951,(R (R Z5701 u36 36) u127 127),Z1951,Z1951⟩,⟨Z2884,Z7025,Z2884,Z2884⟩⟩,⟨⟨Z599,Z4362,Z599,Z599⟩,⟨Z1388,(R (R Z5311 u120 120) u127 127),Z1388,Z1388⟩,⟨Z2136,(R Z5852 u127 127),Z2136,Z2136⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7589 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨(R Z888 u20 20),Z4631,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u80 Z1635 80),Z5467,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2488,Z6426,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R (R Z4846 u36 36) u120 120),Z1051,Z1051⟩,⟨(R u107 Z1793 107),(R Z5605 u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2667,Z6893,Z2667,Z2667⟩⟩,⟨⟨Z464,(R Z4241 u120 120),Z464,Z464⟩,⟨Z1235,(R Z5235 u36 36),Z1235,Z1235⟩,⟨(R u7 Z1993 7),(R Z5737 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7158,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4416,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u84 Z1431 84),(R Z5340 u36 36),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2234 107),Z5978,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3353,(R Z7649 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R Z4684 u120 120),Z910,Z910⟩,⟨(R u1 Z1672 1),Z5501,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6530,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3886,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1095 54),(R Z4867 u127 127),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1860,Z5641,Z1860,Z1860⟩,⟨(R u84 Z2712 84),Z6931,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u78 Z485 78),Z4272,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1296,(R Z5256 u36 36),Z1296,Z1296⟩,⟨Z2032,(R Z5773 u127 127),Z2032,Z2032⟩,⟨(R u57 Z3031 57),Z7334,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1475,Z5371,Z1475,Z1475⟩,⟨Z2295,Z6054,Z2295,Z2295⟩,⟨Z3412,(R Z7754 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3710,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z969,(R (R Z4727 u120 120) u127 127),Z969,Z969⟩,⟨(R Z1735 u36 36),Z5534,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2610,Z6646,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z361 71),Z4023,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R Z4902 u120 120) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1903 117),(R Z5670 u36 36),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6981,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z540,Z4319,Z540,Z540⟩,⟨(R Z1363 u28 28),Z5287,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2081 u120 120),Z5826,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3123 u108 108),Z7505,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4515,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u126 Z1544 126),(R Z5405 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2346 u125 125),Z6134,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 (R u78 Z798 78) 80),Z4532,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1557,(R Z5411 u127 127),Z1557,Z1557⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6162,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u84 Z183 84),Z3735,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1001 84),(R Z4772 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1741,Z5544,Z1741,Z1741⟩,⟨Z2619,Z6686,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z366 71),Z4030,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5198,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1919,(R (R Z5686 u36 36) u127 127),Z1919,Z1919⟩,⟨Z2842,(R Z6994 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u44 Z561 44),Z4331,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1372,(R Z5295 u120 120),Z1372,Z1372⟩,⟨(R u57 Z2093 57),(R (R Z5836 u120 120) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),(R Z7522 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3563,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4570,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1601 u127 127),(R Z5444 u36 36),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2428 107),Z6374,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z270,Z3818,Z270,Z270⟩,⟨(R u84 Z1017 84),(R Z4823 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1761,(R (R Z5585 u120 120) u127 127),Z1761,Z1761⟩,⟨Z2656,(R Z6839 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z428 65),Z4212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),(R Z5221 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1973 u118 118),Z5711,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2894 54),(R Z7085 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z625,Z4379,Z625,Z625⟩,⟨Z1393,Z5317,Z1393,Z1393⟩,⟨Z2180,(R (R Z5861 u120 120) u127 127),Z2180,Z2180⟩,⟨Z3322,(R Z7595 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z4654,Z897,Z897⟩,⟨(R u80 Z1642 80),Z5481,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2501 u108 108),(R Z6454 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z310 7),Z3862,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1064 117),Z4852,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u107 Z1805 107),(R Z5614 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6899,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u78 Z472 78),Z4247,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1265 121),Z5241,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),Z5745,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7227,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4427,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1438 84),(R Z5351 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5998,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3373,(R Z7694 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,⟨(R Z940 u20 20),(R Z4691 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5509 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2567 54),(R Z6550 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z330 71),Z3986,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,Z4883,Z1114,Z1114⟩,⟨(R Z1868 u108 108),(R (R Z5651 u120 120) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u117 Z2764 117),Z6958,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z505,Z4290,Z505,Z505⟩,⟨Z1317,Z5263,Z1317,Z1317⟩,⟨Z2057,(R Z5780 u120 120),Z2057,Z2057⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7356 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4474 u36 36),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1496 u125 125),Z5380,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6074,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,Z7781,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z802 80),(R Z4543 u120 120),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1566,Z5420,Z1566,Z1566⟩,⟨(R u126 Z2391 126),(R Z6194 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z194,Z3750,Z194,Z194⟩,⟨(R u84 Z1005 84),Z4777,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1749,(R Z5550 u127 127),Z1749,Z1749⟩,⟨Z2630,Z6719,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z370 71),Z4042,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5205 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1928,(R (R Z5692 u36 36) u127 127),Z1928,Z1928⟩,⟨Z2850,(R Z6999 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z577 80),Z4344,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1377,(R Z5300 u120 120),Z1377,Z1377⟩,⟨(R u121 Z2117 121),Z5841,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7528 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1605 u127 127),(R Z5452 u36 36),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2438 107),Z6398,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨(R u84 Z1021 84),(R Z4835 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,(R Z5591 u36 36),Z1765,Z1765⟩,⟨Z2660,Z6885,Z2660,Z2660⟩⟩,⟨⟨Z440,Z4223,Z440,Z440⟩,⟨Z1210,Z5225,Z1210,Z1210⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7112,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4392,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1424,Z5327,Z1424,Z1424⟩,⟨Z2187,(R Z5868 u127 127),Z2187,Z2187⟩,⟨Z3327,Z7604,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z4666,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1650,(R Z5491 u120 120),Z1650,Z1650⟩,⟨(R u57 Z2521 57),Z6486,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3875,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z4857,Z1077,Z1077⟩,⟨Z1847,Z5626,Z1847,Z1847⟩,⟨(R u84 Z2696 84),Z6918,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u78 Z478 78),Z4255,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1274 121),(R Z5246 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2018 71),Z5762,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7308,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4439,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1447,(R Z5358 u36 36),Z1447,Z1447⟩,⟨(R u44 Z2255 44),Z6018,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3380,(R Z7736 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),Z4703,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1701 65),(R Z5518 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2579 54),Z6570,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z334,(R Z4002 u36 36),Z334,Z334⟩,⟨(R Z1126 u118 118),Z4889,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1893,(R Z5657 u36 36),Z1893,Z1893⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6971,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4302 u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1336,Z5269,Z1336,Z1336⟩,⟨Z2069,(R (R Z5787 u120 120) u127 127),Z2069,Z2069⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7390,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4494 u36 36),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1530 126),Z5395,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,Z6098,Z2332,Z2332⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4551 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1580,Z5429,Z1580,Z1580⟩,⟨Z2403,Z6230,Z2403,Z2403⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1009 84),(R Z4783 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1753,(R Z5569 u120 120),Z1753,Z1753⟩,⟨Z2637,Z6739,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z396 1),Z4194,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),Z5209,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1937,(R (R Z5697 u36 36) u127 127),Z1937,Z1937⟩,⟨(R u54 Z2879 54),Z7016,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z586,Z4350,Z586,Z586⟩,⟨Z1384,Z5305,Z1384,Z1384⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5846 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3302 126),(R Z7568 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z4588 u127 127),Z882,Z882⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5461 u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2459 44),Z6414,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u78 Z293 78),Z3835,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1046 u53 53),(R Z4842 u36 36),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z5597 u36 36) u127 127),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2664,Z6890,Z2664,Z2664⟩⟩,⟨⟨Z456,Z4231,Z456,Z456⟩,⟨Z1222,Z5230,Z1222,Z1222⟩,⟨(R u7 Z1987 7),Z5732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7142,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z644,(R Z4410 u120 120),Z644,Z644⟩,⟨(R u84 Z1428 84),Z5335,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2230 107),Z5962,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3341,Z7637,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z4675,Z907,Z907⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6510,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1083 54),Z4863,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1854,(R Z5637 u127 127),Z1854,Z1854⟩,⟨Z2706,Z6923,Z2706,Z2706⟩⟩,⟨⟨Z482,(R Z4268 u36 36),Z482,Z482⟩,⟨(R u121 Z1280 121),(R Z5252 u36 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),Z5769,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z7320,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z705,Z4451,Z705,Z705⟩,⟨(R (R Z1471 u30 30) u61 61),Z5365,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 (R (R Z2264 u36 36) u43 43) 44),Z6034,(R u44 (R (R Z2264 u36 36) u43 43) 44),(R u44 (R (R Z2264 u36 36) u43 43) 44)⟩,⟨Z3386,(R Z7743 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),(R Z4723 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1712,(R Z5526 u36 36),Z1712,Z1712⟩,⟨Z2602,Z6622,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z340 7),Z4017,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z4895 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1899,(R Z5665 u36 36),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6975,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4311 u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1340,Z5275,Z1340,Z1340⟩,⟨Z2078,(R Z5820 u120 120),Z2078,Z2078⟩,⟨Z3119,Z7501,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z751 71),(R Z4506 u36 36),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1539 126),Z5401,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2342 u125 125),Z6122,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4565,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1585,Z5437,Z1585,Z1585⟩,⟨(R Z2422 u43 43),Z6354,(R Z2422 u43 43),(R Z2422 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1013 84),Z4805,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1757,(R Z5576 u127 127),Z1757,Z1757⟩,⟨Z2649,Z6794,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z421 65),(R Z4206 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5214,Z1182,Z1182⟩,⟨Z1954,(R (R Z5705 u36 36) u120 120),Z1954,Z1954⟩,⟨Z2885,Z7026,Z2885,Z2885⟩⟩,⟨⟨Z615,Z4364,Z615,Z615⟩,⟨Z1389,(R Z5312 u127 127),Z1389,Z1389⟩,⟨(R u44 Z2140 44),(R Z5854 u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3317,(R Z7590 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R Z4639 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1637,Z5468,Z1637,Z1637⟩,⟨(R u80 Z2489 80),Z6430,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u7 Z305 7),Z3858,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1053 117),(R Z4847 u36 36),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1794,Z5606,Z1794,Z1794⟩,⟨Z2668,Z6894,Z2668,Z2668⟩⟩,⟨⟨(R Z465 u14 14),(R Z4242 u120 120),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u57 Z1239 57),Z5236,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1995 7),Z5738,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7176,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4418 u127 127),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1432,Z5342,Z1432,Z1432⟩,⟨(R u107 Z2235 107),Z5982,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3355,(R Z7688 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z4686,Z915,Z915⟩,⟨(R u1 Z1674 1),(R Z5502 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),(R Z6534 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3955,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,Z4876,Z1103,Z1103⟩,⟨Z1863,(R Z5642 u127 127),Z1863,Z1863⟩,⟨(R Z2713 u120 120),Z6947,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z486,Z4274,Z486,Z486⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5257 u36 36) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2044,Z5774,Z2044,Z2044⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4464,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,Z5374,Z1485,Z1485⟩,⟨Z2310,Z6058,Z2310,Z2310⟩,⟨Z3413,(R Z7757 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3725,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z997 84),(R Z4730 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1736 u36 36),Z5535,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2611 u118 118),Z6650,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4024,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1141 7),(R Z4903 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1905 117),(R (R Z5671 u36 36) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2825,(R Z6982 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z546,(R Z4322 u36 36),Z546,Z546⟩,⟨(R Z1364 u28 28),(R Z5289 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2082 u120 120),(R Z5827 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3200 126),Z7506,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z791 80),Z4523,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5406,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2347 u125 125),Z6138,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38262 ok38262)
