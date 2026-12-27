import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s21631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150566939844758159404) (lf 90117) (lf 90117)) (node (lf 7449600047) (lf 138001058660388) (lf 7449600047) (lf 7449600047)) (lf 1531270608053633044) (lf 3440961)) (node (node (lf 2214731789) (lf 1008906379203444790) (lf 2214731789) (lf 2214731789)) (node (lf 12416622745) (lf 138002266128458) (lf 12416622745) (lf 12416622745)) (lf 1892579) (lf 16643981323)) (node (node (lf 6789122479188201341064) (lf 9150566955237920948296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033746499) (lf 765702103586127908) (lf 5033746499) (lf 5033746499)) (lf 1859763) (lf 109963242962996)) (node (node (lf 1368103) (lf 1130494775330652172) (lf 1368103) (lf 1368103)) (lf 58829979623499) (lf 3227907) (lf 126458870415456))) (node (node (node (lf 1089541) (lf 8486367063997741006900) (lf 1089541) (lf 1089541)) (node (lf 3557187619) (lf 1130525563401519142) (lf 3557187619) (lf 3557187619)) (lf 999917328870719638) (lf 3490133)) (node (node (lf 12013707411) (lf 918836585679126586) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 12349145096) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108203214755541699262988326) (lf 102264782405656)) (node (node (lf 1564833) (lf 8043744303011894837332) (lf 1564833) (lf 1564833)) (node (lf 117111747289283) (lf 12349472816) (lf 117111747289283) (lf 117111747289283)) (lf 17114783975) (lf 123157516910646)) (node (node (lf 12416589989) (lf 1130517865612050452) (lf 12416589989) (lf 12416589989)) (lf 114912724082885) (lf 3260685) (lf 8264952087519248678956))) (node (node (node (lf 13221666949) (lf 9371981916323250487348) (lf 13221666949) (lf 13221666949)) (node (lf 169328347742228) (lf 1130512369932877872) (lf 169328347742228) (lf 169328347742228)) (lf 15101305045) (lf 3244399)) (node (node (lf 810731505810817156) (lf 9150485886046581620800) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11732417495893935570990) (lf 1071957875780075532) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 1957999) (lf 7822284261949826400280)) (node (node (lf 15100813465) (lf 9150621008329054142554) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 122058542137406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056411) (lf 123158187999296)) (node (node (lf 90068884532267570048622602) (lf 1130534358420930582) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 6375989323) (lf 3178785) (lf 8043618180232095678508))) (node (node (node (lf 221195) (lf 900819988146356278) (lf 221195) (lf 221195)) (node (lf 105015777091735) (lf 1130517868430622782) (lf 105015777091735) (lf 105015777091735)) (lf 17114587355) (lf 3416479)) (node (node (lf 14429659287) (lf 9150620994035402981440) (lf 14429659287) (lf 14429659287)) (node (lf 175926223028272) (lf 12349259798) (lf 175926223028272) (lf 175926223028272)) (lf 17181573296) (lf 98967589650476)) (node (node (lf 1315075282931302404) (lf 1130496974085505032) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 44535120453641) (lf 9445881521099734106334) (lf 13691076684)) (node (node (lf 95119232770189) (lf 1130494776672829472) (lf 95119232770189) (lf 95119232770189)) (lf 5839167571) (lf 3244337) (lf 9150485875051465343020)))) (node (node (node (node (lf 286731) (lf 1035922479409578028) (lf 286731) (lf 286731)) (node (lf 11215908654132681342992) (lf 1130514568150859812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 120960574963908) (lf 3162439)) (node (node (lf 3288473609) (lf 9372062982216054931510) (lf 3288473609) (lf 3288473609)) (node (lf 16711622809) (lf 1130534362313244752) (lf 16711622809) (lf 16711622809)) (lf 15235326117) (lf 981883680853491723)) (node (node (lf 1269787) (lf 1035937872572366920) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 8191246172719034187814) (lf 14161584323) (lf 14161584323)) (lf 8121147495) (lf 119858847760436)) (node (node (lf 10847144912193109417990) (lf 1130512367516958732) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 99740291179273090748661770) (lf 3350935) (lf 15435907174))) (node (node (node (lf 4630585349) (lf 918833287144243252) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 138001058709546) (lf 12282405043) (lf 12282405043)) (lf 1794139) (lf 3359067)) (node (node (lf 1220629) (lf 8265105217603160948794) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 114358336749576) (lf 12685107373) (lf 12685107373)) (lf 1108012517094375590) (lf 119856968712216)) (node (node (lf 1826971) (lf 1008922871877861460) (lf 1826971) (lf 1826971)) (node (lf 13758963909) (lf 11812012080) (lf 13758963909) (lf 13758963909)) (lf 16577781943) (lf 105565599039546)) (node (node (lf 101166882275492) (lf 1130494776001740822) (lf 101166882275492) (lf 101166882275492)) (lf 121510062301381) (lf 3244303) (lf 6863008545114027376684))) (node (node (node (lf 188423) (lf 8043618185729653817398) (lf 188423) (lf 188423)) (node (lf 103915996881045) (lf 138000521297968) (lf 103915996881045) (lf 103915996881045)) (lf 1826911) (lf 3391859)) (node (node (lf 954862087049461892) (lf 7896161332227578953792) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575611) (lf 828744804740546580) (lf 12953575611) (lf 12953575611)) (lf 69826438324271) (lf 7822338305145354944536)) (node (node (lf 2617548835) (lf 9372063002007264231514) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 114362497499206) (lf 127008023060679) (lf 127008023060679)) (lf 2056381) (lf 112163608428616)) (node (node (lf 11544125602) (lf 1130496975293464602) (lf 11544125602) (lf 11544125602)) (lf 7449862223) (lf 3178789) (lf 7527136367765052981292))) (node (node (node (lf 9887652990688889487364) (lf 9371864823832450269238) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010591510958326464662) (lf 1130534361105285182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332689952801) (lf 11543085063)) (node (node (lf 118209782145171) (lf 8265060189303468556360) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115557171377) (lf 10067181590) (lf 106115557171377) (lf 106115557171377)) (lf 811091) (lf 109962706092076)) (node (node (lf 11611185315) (lf 1130511267736879112) (lf 11611185315) (lf 11611185315)) (lf 12101532530700077023300) (lf 17249067257) (lf 126458065109076)) (node (node (lf 846773498580123788) (lf 1130507970812559392) (lf 846773498580123788) (lf 846773498580123788)) (lf 14698586323) (lf 3391797) (lf 8486421102795223040044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754095341912116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381430800) (lf 1130500274633703462) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 120960574849172) (lf 3342663)) (node (node (lf 5436219409) (lf 8043645209526441345082) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629418) (lf 1130534363252768862) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1605796) (lf 102261695397899)) (node (node (lf 10404369013426299748362) (lf 1144024264971468872) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15235342531) (lf 8781650069469870669862) (lf 15235342531) (lf 15235342531)) (lf 8523800663) (lf 139650057355316)) (node (node (lf 127005875298467) (lf 137998105378828) (lf 127005875298467) (lf 127005875298467)) (lf 13691871426) (lf 3383707) (lf 17046683754))) (node (node (node (lf 9463472261) (lf 8043744285419708792884) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 1130514568553513002) (lf 12550856883) (lf 12550856883)) (lf 1558295504352788506) (lf 3440993)) (node (node (lf 10182836929063844724740) (lf 981886980462428218) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564735) (lf 90169349013516) (lf 1564735) (lf 1564735)) (lf 7449960491) (lf 6862963498122637312024)) (node (node (lf 999903581619568790) (lf 9150566962934502342742) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 117111747289221) (lf 13289062470) (lf 117111747289221) (lf 117111747289221)) (lf 206716307161192) (lf 126456320278586)) (node (node (lf 101166882259080) (lf 1130507970141470742) (lf 101166882259080) (lf 101166882259080)) (lf 990906280989769868) (lf 3195157) (lf 7822239236948668891180))) (node (node (node (lf 9739988966106397196292) (lf 9371783759039157452854) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 846776247694688404) (lf 138002266783818) (lf 846776247694688404) (lf 846776247694688404)) (lf 69825498701903) (lf 3408249)) (node (node (lf 47832446984211) (lf 954868681233039424) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114341567) (lf 6272631656766815633428) (lf 17114341567) (lf 17114341567)) (lf 17047609574) (lf 8265105198911463276568)) (node (node (lf 11208532131) (lf 9372063008604333998182) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789314) (lf 8781650087062056714310) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140754267373756) (lf 126457259802696)) (node (node (lf 1417261) (lf 1130511268944838682) (lf 1417261) (lf 1417261)) (lf 101553310987325458780586000) (lf 3227943) (lf 8486367059599694495788))) (node (node (node (lf 11543879812) (lf 9371900852629469298742) (lf 11543879812) (lf 11543879812)) (node (lf 9076653869361651826838) (lf 1130514570432561222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1153045214564942032) (lf 12482723847)) (node (node (lf 18143619768341) (lf 8265096218100487585864) (lf 18143619768341) (lf 18143619768341)) (node (lf 7121298999747529801888) (lf 91270202834976) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2056439) (lf 119858310889516)) (node (node (lf 1417381) (lf 16845438984) (lf 1417381) (lf 1417381)) (lf 114912455614601) (lf 2105593) (lf 123159664394326)) (node (node (lf 3288719399) (lf 1130517866417356832) (lf 3288719399) (lf 3288719399)) (lf 14430134467) (lf 3424567) (lf 8043735273822407524396)))) (node (node (node (node (lf 1335443) (lf 7822284277342989189172) (lf 1335443) (lf 1335443)) (node (lf 12953460909) (lf 1130512369261789222) (lf 12953460909) (lf 12953460909)) (lf 12618104422856248672278) (lf 3178833)) (node (node (lf 1812127763) (lf 7896107285733515526202) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559979) (lf 828744803935240200) (lf 105016045559979) (lf 105016045559979)) (lf 57731273252903) (lf 1008923970718318603)) (node (node (lf 120409073868947) (lf 1008918473831350348) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734143692867) (lf 1071957877793341482) (lf 46734143692867) (lf 46734143692867)) (lf 17114800375) (lf 112162400469046)) (node (node (lf 11208532105) (lf 1130494775867523092) (lf 11208532105) (lf 11208532105)) (lf 1679437) (lf 3293449) (lf 7527082324569524437036))) (node (node (node (lf 10000375941) (lf 981883681927544884) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 138000118644778) (lf 12550824083) (lf 12550824083)) (lf 9224362949183415074970) (lf 3391851)) (node (node (lf 99516071190661) (lf 9371981919621785370682) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956079) (lf 96766418878476) (lf 69823350956079) (lf 69823350956079)) (lf 876621) (lf 810731502924365848)) (node (node (lf 1297071879269580816) (lf 9371981935014948159574) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1630279) (lf 1507432) (lf 1630279) (lf 1630279)) (lf 17181909238) (lf 112163071557696)) (node (node (lf 58827831877675) (lf 1130517865746268182) (lf 58827831877675) (lf 58827831877675)) (lf 5436465223) (lf 3293463) (lf 819749697295401004))) (node (node (node (lf 10268778629) (lf 8486367065097252634678) (lf 10268778629) (lf 10268778629)) (node (lf 11437512784544503578662) (lf 16845832296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 140202833862871) (lf 3506553)) (node (node (lf 10256777044238822162438) (lf 981890278997311552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 108861583835156) (lf 17114325175) (lf 17114325175)) (lf 17181819088) (lf 981868288764755992)) (node (node (lf 11476983971) (lf 1130488177992351752) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 13959495760) (lf 44535120453701) (lf 44535120453701)) (lf 1720444884563640382) (lf 117661435084876)) (node (node (lf 26941055082509) (lf 1130525562596212762) (lf 26941055082509) (lf 26941055082509)) (lf 15101206733) (lf 3244331) (lf 7527172396562072010796))) (node (node (node (lf 112161729912964) (lf 8265123229802647207990) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953526455) (lf 1130534361642156102) (lf 12953526455) (lf 12953526455)) (lf 1153045214564843680) (lf 14630469639)) (node (node (lf 101715094462613) (lf 8043744296414825070664) (lf 101715094462613) (lf 101715094462613)) (node (lf 9445602264933327044768) (lf 108862389141536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2056419) (lf 136350985551916)) (node (node (lf 99517413499013) (lf 1130485979237498892) (lf 99517413499013) (lf 99517413499013)) (lf 114362699792520) (lf 3162371) (lf 126458467762266)) (node (node (lf 4228243499) (lf 1130534359092019232) (lf 4228243499) (lf 4228243499)) (lf 1744981) (lf 3244351) (lf 9150539918246993887276))))) (node (node (node (node (node (lf 155653) (lf 8486511174787770613804) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 1130507971080994852) (lf 1450033) (lf 1450033)) (lf 1531270608053633044) (lf 3522881)) (node (node (lf 3288473613) (lf 1035927976967716918) (lf 3288473613) (lf 3288473613)) (node (lf 16711622837) (lf 1130534361910591562) (lf 16711622837) (lf 16711622837)) (lf 1859779) (lf 17046683659)) (node (node (lf 828750302635278484) (lf 9371927884122838220872) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 5570617411) (lf 96768029491236) (lf 5570617411) (lf 5570617411)) (lf 1728691) (lf 112162266251316)) (node (node (lf 10846928735012479320070) (lf 1130496974353940492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 58829979639883) (lf 3252619) (lf 15033253984))) (node (node (node (lf 872488965) (lf 864790091615698996) (lf 872488965) (lf 872488965)) (node (lf 3557187603) (lf 137999850209318) (lf 3557187603) (lf 3557187603)) (lf 1108007568553951382) (lf 3539285)) (node (node (lf 14161191059) (lf 8265096210403906191418) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 104462731952136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 131407143297191) (lf 105563317338136)) (node (node (lf 1826977) (lf 8265105231896812109908) (lf 1826977) (lf 1826977)) (node (lf 13758931139) (lf 1071957878195994672) (lf 13758931139) (lf 13758931139)) (lf 17114783959) (lf 126456051843126)) (node (node (lf 11879620745) (lf 1130488178931875862) (lf 11879620745) (lf 11879620745)) (lf 114912724082829) (lf 3293453) (lf 8486313016404165951532))) (node (node (node (lf 13221798021) (lf 7084387493895012302902) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 1130514568956166192) (lf 99517816152213) (lf 99517816152213)) (lf 15101305037) (lf 3285391)) (node (node (lf 954846693886673028) (lf 7822338327135587500096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732696719620923932718) (lf 909804097522712588) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 69826438324327) (lf 7896071238244798824472)) (node (node (lf 15101075617) (lf 9371981937213971415130) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 12751536190) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2056379) (lf 126456722931776)) (node (node (lf 90068884532267569981440010) (lf 1130491477735243802) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7449731147) (lf 3211553) (lf 837764095804915756))) (node (node (node (lf 352267) (lf 9150485880549023481910) (lf 352267) (lf 352267)) (node (lf 135802505339063) (lf 16845881406) (lf 135802505339063) (lf 135802505339063)) (lf 17114587351) (lf 3359103)) (node (node (lf 118209782161559) (lf 1144019866924957760) (lf 118209782161559) (lf 118209782161559)) (node (lf 175926223028256) (lf 104463671476246) (lf 175926223028256) (lf 175926223028256)) (lf 974947) (lf 100067101294636)) (node (node (lf 11611185315) (lf 1130500272620437512) (lf 11611185315) (lf 11611185315)) (lf 57729259986953) (lf 9445881521099734106302) (lf 139651667968076)) (node (node (lf 97318390243469) (lf 1130496975696117792) (lf 97318390243469) (lf 97318390243469)) (lf 6107603027) (lf 3260721) (lf 7822338316140471222316)))) (node (node (node (node (lf 286739) (lf 9371981911925203976236) (lf 286739) (lf 286739)) (node (lf 1369129474381430828) (lf 1130525563267301412) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 120960574963860) (lf 3211591)) (node (node (lf 5435957257) (lf 7379562422871689527354) (lf 5435957257) (lf 5435957257)) (node (lf 9150449853405433594008) (lf 16846143582) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1851588) (lf 864791188308672523)) (node (node (lf 1270046982567772170) (lf 9150620998433449492552) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15235326147) (lf 122056931524646) (lf 15235326147) (lf 15235326147)) (lf 8121147479) (lf 123157382692916)) (node (node (lf 88859811120685952352403462) (lf 1130514566540247052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 99740291233317385855918090) (lf 3449251) (lf 136354877866086))) (node (node (node (lf 1409392645) (lf 8265096207105371308084) (lf 1409392645) (lf 1409392645)) (node (lf 12550840499) (lf 1130507971483648042) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 3391835)) (node (node (lf 46732801122323) (lf 9371909862027747311674) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559221) (lf 122054918258696) (lf 12953559221) (lf 12953559221)) (lf 9076870067985174806694) (lf 126454038577176)) (node (node (lf 1564823) (lf 9150593983432754987092) (lf 1564823) (lf 1564823)) (node (lf 14295834821) (lf 12752191550) (lf 14295834821) (lf 14295834821)) (lf 16577650871) (lf 109963645616186)) (node (node (lf 96768164659336) (lf 1130496975025029142) (lf 96768164659336) (lf 96768164659336)) (lf 114912724033677) (lf 3260687) (lf 7084369473998944649260))) (node (node (node (lf 319495) (lf 8486340043499488362550) (lf 319495) (lf 319495)) (node (lf 846777897163571364) (lf 1130534360165761072) (lf 846777897163571364) (lf 846777897163571364)) (lf 53332690034775) (lf 3506547)) (node (node (lf 954862087250813060) (lf 8043735284817523802176) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 140200686117051) (lf 82473304375316) (lf 140200686117051) (lf 140200686117051)) (lf 69826438291535) (lf 954846691000483864)) (node (node (lf 2885984291) (lf 9150621011627589025888) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 122059079008326) (lf 127008023044291) (lf 127008023044291)) (lf 2105565) (lf 116561655005256)) (node (node (lf 12483657899) (lf 1130500273828397082) (lf 12483657899) (lf 12483657899)) (lf 1712209) (lf 3227941) (lf 7822284272944942678060))) (node (node (node (lf 9887797105876965343236) (lf 7896161326730020814902) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925158) (lf 1130512371275055172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556818512) (lf 11543085067)) (node (node (lf 14429905047) (lf 918844282260521032) (lf 14429905047) (lf 14429905047)) (node (lf 106115557171361) (lf 12349292570) (lf 106115557171361) (lf 106115557171361)) (lf 811059) (lf 112161729380396)) (node (node (lf 12148056227) (lf 1130512367248523272) (lf 12148056227) (lf 12148056227)) (lf 12101532530700077006856) (lf 2105599) (lf 14227947604)) (node (node (lf 846771849111306380) (lf 1130511269347491872) (lf 846771849111306380) (lf 846771849111306380)) (lf 14295916739) (lf 3424565) (lf 9150503889449974857772)))) (node (node (node (node (lf 1204357) (lf 7084387492795500675124) (lf 1204357) (lf 1204357)) (node (lf 1369129474381414416) (lf 138001058676774) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 1761367) (lf 3457353)) (node (node (lf 1204243) (lf 864793390150582330) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 138004682096744) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1892455) (lf 105560230330375)) (node (node (lf 12550627475) (lf 9372062992111659581512) (lf 12550627475) (lf 12550627475)) (node (lf 14161633475) (lf 96768432144426) (lf 14161633475) (lf 14161633475)) (lf 8523800631) (lf 102266795671606)) (node (node (lf 126456052375714) (lf 1130534357749841932) (lf 126456052375714) (lf 126456052375714)) (lf 14631403723) (lf 3178761) (lf 139654620758136))) (node (node (node (lf 10000343173) (lf 8265105214304626065460) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 1130517867088445482) (lf 12282388643) (lf 12282388643)) (lf 9224371956933029675210) (lf 3490145)) (node (node (lf 99516071190675) (lf 9371927876426256826426) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356244535) (lf 738667311682322444) (lf 35738356244535) (lf 35738356244535)) (lf 7181459499) (lf 7822194189957278826520)) (node (node (lf 1318945) (lf 9371927891819419615318) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 13557497930) (lf 13758931077) (lf 13758931077)) (lf 206716307161192) (lf 12483117114)) (node (node (lf 1400875) (lf 1130511268676403222) (lf 1400875) (lf 1400875)) (lf 990904631520952460) (lf 3162391) (lf 7896026213243641315372))) (node (node (node (lf 79791760533807327459983364) (lf 7527136373262611120182) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1499191) (lf 138002669437008) (lf 1499191) (lf 1499191)) (lf 69825364451415) (lf 3424633)) (node (node (lf 10256632912558071889926) (lf 9150539929242110165056) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819325111) (lf 6493992585651732906004) (lf 12819325111) (lf 12819325111)) (lf 17248936145) (lf 963853890255241240)) (node (node (lf 11476967587) (lf 1130480481410842632) (lf 11476967587) (lf 11476967587)) (node (lf 126458200129735) (lf 122059347443786) (lf 126458200129735) (lf 126458200129735)) (lf 2089087) (lf 13422641224)) (node (node (lf 26941055131685) (lf 1130512368456482842) (lf 26941055131685) (lf 26941055131685)) (lf 12396644407632502259728) (lf 3260711) (lf 864785693569187884))) (node (node (node (lf 13691363460) (lf 8043744286519220420662) (lf 13691363460) (lf 13691363460)) (node (lf 9076653868811560468630) (lf 1130517868967493702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1013431976714698912) (lf 12482723851)) (node (node (lf 13745439023113) (lf 954873079279550536) (lf 13745439023113) (lf 13745439023113)) (node (lf 9445602264933595545776) (lf 12349341728) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2023651) (lf 123156845821996)) (node (node (lf 12148056197) (lf 1130525561388253192) (lf 12148056197) (lf 12148056197)) (lf 114912455598217) (lf 17249018049) (lf 14362165334)) (node (node (lf 4228259887) (lf 16845635616) (lf 4228259887) (lf 4228259887)) (lf 14430134419) (lf 3522871) (lf 8265096202707324796972)))) (node (node (node (node (lf 1597587) (lf 7896071253637961613364) (lf 1597587) (lf 1597587)) (node (lf 1581233) (lf 1130514568285077542) (lf 1581233) (lf 1581233)) (lf 12618104419007622332438) (lf 3375445)) (node (node (lf 5570256915) (lf 900822187169611834) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 82472499068936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 61029808136231) (lf 94568200896536)) (node (node (lf 119859250946194) (lf 1035940071595622476) (lf 119859250946194) (lf 119859250946194)) (node (lf 97926090784102505085681668) (lf 909820590197129258) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16712130791) (lf 116560447045686)) (node (node (lf 12416589991) (lf 1130496974890811412) (lf 12416589991) (lf 12416589991)) (lf 44535388921869) (lf 3178765) (lf 7822230229749414133804))) (node (node (node (lf 11074117765) (lf 9371927873127721943092) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1130534359763107882) (lf 1482805) (lf 1482805)) (lf 9224371956382669815962) (lf 3441003)) (node (node (lf 117108257235077) (lf 1144016568390074426) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576148527) (lf 792710507210866700) (lf 34638576148527) (lf 34638576148527)) (lf 876589) (lf 819738702179123224)) (node (node (lf 1297089471455625232) (lf 9372062999808240975958) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687899719) (lf 15973417070) (lf 56630687899719) (lf 56630687899719)) (lf 140754200477880) (lf 116561118134336)) (node (node (lf 58827831894059) (lf 16845553686) (lf 58827831894059) (lf 58827831894059)) (lf 6376005711) (lf 3162395) (lf 9371765739143089799212))) (node (node (node (lf 13490135177) (lf 864791191127326774) (lf 13490135177) (lf 13490135177)) (node (lf 11437512784544503578646) (lf 138004682702958) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101321431) (lf 3539321)) (node (node (lf 100615582834835) (lf 9371927879724791709760) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019871287689398) (lf 9932963860) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 17181819056) (lf 9371927857734559154200)) (node (node (lf 15235113123) (lf 1130491476527284232) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 14899019870) (lf 57729259987013) (lf 57729259987013)) (lf 1720444884563509310) (lf 119860458373196)) (node (node (lf 3288703013) (lf 137999044902938) (lf 3288703013) (lf 3288703013)) (lf 15101206729) (lf 3309867) (lf 7822320301741961707564))) (node (node (node (lf 385041) (lf 8486484158687564480566) (lf 385041) (lf 385041)) (node (lf 106115288719513) (lf 1130517869235929162) (lf 106115288719513) (lf 106115288719513)) (lf 1153045214430625952) (lf 15435874315)) (node (node (lf 101715094462601) (lf 8265105225299742343240) (lf 101715094462601) (lf 101715094462601)) (node (lf 9445602263833815416992) (lf 122056528871456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2056403) (lf 139649520484396)) (node (node (lf 12148121765) (lf 1130488178260787212) (lf 12148121765) (lf 12148121765)) (lf 114362699776136) (lf 3187075) (lf 14630600794)) (node (node (lf 7449468971) (lf 1130494776941264932) (lf 7449468971) (lf 7449468971)) (lf 46734814781461) (lf 3277119) (lf 8043744281021662281772))))) (node (node (node (node (node (lf 286725) (lf 1008900881645305900) (lf 286725) (lf 286725)) (node (lf 35737416622125) (lf 1130511269615927332) (lf 35737416622125) (lf 35737416622125)) (lf 186922681532436) (lf 3547567)) (node (node (lf 5435957261) (lf 9371981917422762115126) (lf 5435957261) (lf 5435957261)) (node (lf 12953526425) (lf 1130525566220091472) (lf 12953526425) (lf 12953526425)) (lf 1859747) (lf 837764092583575559)) (node (node (lf 828746454143238280) (lf 9150593976835685220424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13356277955) (lf 792723701350400036) (lf 13356277955) (lf 13356277955)) (lf 1126035161941164210) (lf 116560312827956)) (node (node (lf 10847144907794593103878) (lf 1130500272888872972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 58829979607107) (lf 3293443) (lf 136354475212896))) (node (node (node (lf 1409359877) (lf 9150485879449511854132) (lf 1409359877) (lf 1409359877)) (node (lf 3959873587) (lf 1130534359494672422) (lf 3959873587) (lf 3959873587)) (lf 1108003719927611542) (lf 3359063)) (node (node (lf 10403111059) (lf 954865382698156090) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 107761266884616) (lf 12953559227) (lf 12953559227)) (lf 1108016365720846534) (lf 109961363914776)) (node (node (lf 1269911) (lf 8265123246295321624660) (lf 1269911) (lf 1269911)) (node (lf 14295802051) (lf 104465416306736) (lf 14295802051) (lf 14295802051)) (lf 17114783927) (lf 12214681654)) (node (node (lf 12416491657) (lf 1130491477466808342) (lf 12416491657) (lf 12416491657)) (lf 121509793849541) (lf 3162383) (lf 810742498040643628))) (node (node (node (lf 7231862348606289805445) (lf 7527109351664846848054) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103916265447573) (lf 16845766704) (lf 103916265447573) (lf 103916265447573)) (lf 14832804045) (lf 3482023)) (node (node (lf 954862087250813074) (lf 8486421113790339317824) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11732696719620923899950) (lf 122055186694156) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 61030076833871) (lf 8486367048604578218008)) (node (node (lf 123158188531864) (lf 1117012562409242714) (lf 123158188531864) (lf 123158188531864)) (node (lf 98531217821735768159698950) (lf 108864805060676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2105595) (lf 12885770304)) (node (node (lf 102815948431523) (lf 1130493676758532122) (lf 102815948431523) (lf 102815948431523)) (lf 6375989319) (lf 3244321) (lf 9371783753541599313964))) (node (node (node (lf 614411) (lf 7896125297933001785398) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 1130525565012131902) (lf 101717107859607) (lf 101717107859607)) (lf 1144037465621479638) (lf 3383707)) (node (node (lf 12282159251) (lf 9372062987713613070400) (lf 12282159251) (lf 12282159251)) (node (lf 175926222913568) (lf 108861718052886) (lf 175926222913568) (lf 175926222913568)) (lf 974931) (lf 102266124582956)) (node (node (lf 12148056227) (lf 138001058430984) (lf 12148056227) (lf 12148056227)) (lf 57729259970569) (lf 9445881521099733975230) (lf 119860995244116)) (node (node (lf 846773498580123812) (lf 1130500274231050272) (lf 846773498580123812) (lf 846773498580123812)) (lf 6107619411) (lf 3309873) (lf 7896125292435443646508)))) (node (node (node (node (lf 548883) (lf 1116987273641803820) (lf 548883) (lf 548883)) (node (lf 1369121227842879504) (lf 1130534359360454692) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 117112082825364) (lf 3227975)) (node (node (lf 3288604689) (lf 7527136375461634375738) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 16846274670) (lf 34638576050203) (lf 34638576050203)) (lf 1851556) (lf 864793387331960843)) (node (node (lf 1270064574753816586) (lf 9371981927318366765128) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624729795) (lf 11140923430) (lf 13624729795) (lf 13624729795)) (lf 8121147447) (lf 126455917625396)) (node (node (lf 12282290339) (lf 1130517865075179532) (lf 12282290339) (lf 12282290339)) (lf 120410282221763) (lf 3514795) (lf 139653412798566))) (node (node (node (lf 2483134469) (lf 954862084163272756) (lf 2483134469) (lf 2483134469)) (node (lf 12148170915) (lf 1130511270018580522) (lf 12148170915) (lf 12148170915)) (lf 1558297154224275530) (lf 3318163)) (node (node (lf 46732801155093) (lf 8265123232001670463546) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 9127657480) (lf 12685058221) (lf 12685058221)) (lf 66527500755017) (lf 10201415704)) (node (node (lf 1826967) (lf 9371954912317672259668) (lf 1826967) (lf 1826967)) (node (lf 13490495621) (lf 13154844740) (lf 13490495621) (lf 13490495621)) (lf 9372063017957162926262) (lf 112162668904506)) (node (node (lf 101166211170440) (lf 1130500273559961622) (lf 101166211170440) (lf 101166211170440)) (lf 990906280989769924) (lf 3293455) (lf 7379517379178834346028))) (node (node (node (lf 581639) (lf 837769593363054646) (lf 581639) (lf 581639)) (node (lf 846777897163571348) (lf 138001461477438) (lf 846777897163571348) (lf 846777897163571348)) (lf 69825498701915) (lf 3252619)) (node (node (lf 1237015) (lf 8265096213702441074752) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 828750302298767380) (lf 12953575607) (lf 12953575607)) (lf 13503516619794991923246) (lf 9371900836136794882072)) (node (node (lf 2886000675) (lf 9371981940512506298464) (lf 2886000675) (lf 2886000675)) (node (lf 117661167575234) (lf 13288407110) (lf 117661167575234) (lf 117661167575234)) (lf 2105533) (lf 117661166649416)) (node (node (lf 102266125508770) (lf 138001058578458) (lf 102266125508770) (lf 102266125508770)) (lf 53331750412361) (lf 3162407) (lf 7896071249239915102252))) (node (node (node (lf 81000834017446539126980612) (lf 8486457137089800208438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 1130525565414785092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556818464) (lf 12214255623)) (node (node (lf 963870386017198226) (lf 9150503904843137646664) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115288670369) (lf 122056126218266) (lf 106115288670369) (lf 106115288670369)) (lf 679987) (lf 116559775957036)) (node (node (lf 12148121765) (lf 1130514566271811592) (lf 12148121765) (lf 12148121765)) (lf 114912455614661) (lf 17249067233) (lf 139652204838996)) (node (node (lf 846773498580074636) (lf 1130512368859136032) (lf 846773498580074636) (lf 846773498580074636)) (lf 14295916691) (lf 3522869) (lf 9371864818334892130348)))) (node (node (node (node (lf 1335429) (lf 7379562419573154644020) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 1130507971215212582) (lf 12953460909) (lf 12953460909)) (lf 52232641372183) (lf 3195211)) (node (node (lf 1543675923) (lf 9150449853951027707962) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814563866) (lf 828743704423596040) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 61029942616135) (lf 105560230330379)) (node (node (lf 14698111123) (lf 8265096220299510841420) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 792726999885283370) (lf 15235375299) (lf 15235375299)) (lf 7986798679) (lf 105565330604086)) (node (node (lf 11879637157) (lf 1130485979774369812) (lf 11879637157) (lf 11879637157)) (lf 119860459299010) (lf 3211529) (lf 7084360466799689891884))) (node (node (node (lf 11074084997) (lf 9371909858729212428340) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 16845717546) (lf 12282388627) (lf 12282388627)) (lf 9224371956933029675162) (lf 3514795)) (node (node (lf 117108257235091) (lf 9371954898024021098554) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956091) (lf 93467883945996) (lf 69823350956091) (lf 69823350956091)) (lf 61030076604459) (lf 8043555118842196099096)) (node (node (lf 53330676293657) (lf 9150593984532266614870) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295801989) (lf 111063023288394) (lf 14295801989) (lf 14295801989)) (lf 25233924214) (lf 139650460008506)) (node (node (lf 32438747504683) (lf 1130512368188047382) (lf 32438747504683) (lf 32438747504683)) (lf 990906280989720716) (lf 3227927) (lf 8043600165833586163756))) (node (node (node (lf 9740205138888510980100) (lf 7896071254737473241142) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239992635415) (lf 2056376) (lf 30239992635415) (lf 30239992635415)) (lf 69825364451407) (lf 3449251)) (node (node (lf 10256777027746147745798) (lf 9371900858127027437632) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140200551866551) (lf 6494019607249497178132) (lf 140200551866551) (lf 140200551866551)) (lf 16040730801) (lf 9371909843336049639448)) (node (node (lf 12013838499) (lf 1130484879457419272) (lf 12013838499) (lf 12013838499)) (node (lf 126458200121538) (lf 13556842570) (lf 126458200121538) (lf 126458200121538)) (lf 69826438225983) (lf 136352864600136)) (node (node (lf 26941055131661) (lf 1130514567479771162) (lf 26941055131661) (lf 26941055131661)) (lf 123709085556937) (lf 3309863) (lf 9150449846254446313516))) (node (node (node (lf 112161729912964) (lf 8265105215404137693238) (lf 112161729912964) (lf 112161729912964)) (node (lf 12416639157) (lf 1130525565549002822) (lf 12416639157) (lf 12416639157)) (lf 1153045214564941984) (lf 12885426187)) (node (node (lf 18143619768329) (lf 9150539933640156676168) (lf 18143619768329) (lf 18143619768329)) (node (lf 9445602264933595545760) (lf 101165808025632) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023635) (lf 126455380754476)) (node (node (lf 1482917) (lf 137997836943368) (lf 1482917) (lf 1482917)) (lf 936859236700815496) (lf 2105569) (lf 136353804124246)) (node (node (lf 7449485359) (lf 1130525562998865952) (lf 7449485359) (lf 7449485359)) (lf 14698569923) (lf 3359035) (lf 8486457131592242069548)))) (node (node (node (node (lf 1597603) (lf 8043645206227906461748) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 1130517866820010022) (lf 3691421747) (lf 3691421747)) (lf 12618104422856248573974) (lf 3391829)) (node (node (lf 10134659219) (lf 9150485882748046737466) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 828750301493461000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 108203214782563847118798918) (lf 98966247473176)) (node (node (lf 1319067) (lf 1117004865827848268) (lf 1319067) (lf 1319067)) (node (lf 112713432342723) (lf 122057199960106) (lf 112713432342723) (lf 112713432342723)) (lf 16712130775) (lf 117659958689846)) (node (node (lf 11879637129) (lf 1130500273425743892) (lf 11879637129) (lf 11879637129)) (lf 5167996997) (lf 3195149) (lf 7896017206044386557996))) (node (node (node (lf 13221601413) (lf 8486511179185817124916) (lf 13221601413) (lf 13221601413)) (node (lf 169328347856932) (lf 138001058758704) (lf 169328347856932) (lf 169328347856932)) (lf 14832853205) (lf 3342701)) (node (node (lf 117110136316053) (lf 9372062984415078187066) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823216705591) (lf 12349177868) (lf 69823216705591) (lf 69823216705591)) (lf 630829) (lf 837753100688637976)) (node (node (lf 10625756967207516176400) (lf 9150593986731289870426) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 98530627489893313900199942) (lf 108864402407486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17181909176) (lf 117660629778496)) (node (node (lf 90067113590792198824411146) (lf 1130525562327777302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7449747535) (lf 3195163) (lf 7084387488397454164012))) (node (node (node (lf 109961364447364) (lf 9150449851752004452406) (lf 109961364447364) (lf 109961364447364)) (node (lf 11437512780695877238806) (lf 1130512370872401982) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 17114603743) (lf 3187075)) (node (node (lf 118207768879251) (lf 9150593972437638709312) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581121) (lf 828750302432985110) (lf 1581121) (lf 1581121)) (lf 15973613744) (lf 9371954879332323426328)) (node (node (lf 8338730055520019054755) (lf 1130493675550572552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 130856782774366) (lf 40136939708425) (lf 40136939708425)) (lf 1720444884026638398) (lf 123158993305676)) (node (node (lf 97318390292645) (lf 1130534358689366042) (lf 97318390292645) (lf 97318390292645)) (lf 123159329734856) (lf 3178801) (lf 8486403088396713525292))) (node (node (node (lf 9961593105863934033926) (lf 981884781439172662) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12416639129) (lf 16845979722) (lf 12416639129) (lf 12416639129)) (lf 1859683) (lf 868359)) (node (node (lf 101715631349909) (lf 9371909869724328706120) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 10738270240) (lf 1597507) (lf 1597507)) (lf 2056371) (lf 100067638165556)) (node (node (lf 11611185285) (lf 1130491476795719692) (lf 11611185285) (lf 11611185285)) (lf 1663051) (lf 3195139) (lf 136354072559706)) (node (node (lf 4228243495) (lf 1130496975964553252) (lf 4228243495) (lf 4228243495)) (lf 186922681647172) (lf 3350935) (lf 8486466138791496826924))))) (node (node (node (node (node (lf 548869) (lf 9150593961442522431532) (lf 548869) (lf 548869)) (node (lf 35737416605713) (lf 1130512369127571492) (lf 35737416605713) (lf 35737416605713)) (lf 121510330671253) (lf 3178821)) (node (node (lf 2214731785) (lf 1144014369366818870) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 138002668781648) (lf 16711688377) (lf 16711688377)) (lf 15504007363) (lf 837768490630152203)) (node (node (lf 828750302635278472) (lf 9371954905720602493000) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13624713411) (lf 104464745218086) (lf 13624713411) (lf 13624713411)) (lf 8523817079) (lf 117659824472116)) (node (node (lf 10847144912192639614982) (lf 1130507969470382092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 99739700883462732043010058) (lf 3318163) (lf 139653010145376))) (node (node (node (lf 2483101701) (lf 9371846808334429126708) (lf 2483101701) (lf 2483101701)) (node (lf 3959840787) (lf 1130500274902138922) (lf 3959840787) (lf 3959840787)) (lf 9076798001593970114710) (lf 3490135)) (node (node (lf 7748434236364146507923) (lf 8043744288718243676218) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 108860778528776) (lf 12685107381) (lf 12685107381)) (lf 1108016365720846502) (lf 117657945423896)) (node (node (lf 1564827) (lf 8486511196778003169364) (lf 1564827) (lf 1564827)) (node (lf 117111747322053) (lf 122057602613296) (lf 117111747322053) (lf 117111747322053)) (lf 16577781975) (lf 139650191573046)) (node (node (lf 12416589961) (lf 1130493676490096662) (lf 12416589961) (lf 12416589961)) (lf 112713566560397) (lf 3211535) (lf 9150395803058917769260))) (node (node (node (lf 73735) (lf 7896044233139708969014) (lf 73735) (lf 73735)) (node (lf 101716973625493) (lf 1130525564072607792) (lf 101716973625493) (lf 101716973625493)) (lf 1008927827197329612) (lf 3359091)) (node (node (lf 7822230218758660702340) (lf 918839884214009920) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115691405495) (lf 9396092940) (lf 106115691405495) (lf 106115691405495)) (lf 69826438324303) (lf 9150485864056349065240)) (node (node (lf 1335331) (lf 1144034160576118874) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 13154189380) (lf 118210990497987) (lf 118210990497987)) (lf 2056413) (lf 139650862661696)) (node (node (lf 102266125508770) (lf 1130494776270176282) (lf 102266125508770) (lf 102266125508770)) (lf 7449731143) (lf 3277089) (lf 7379562415175108132908))) (node (node (node (lf 1155085) (lf 918834386655871030) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 138001460822078) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3441023)) (node (node (lf 14429642899) (lf 7896125307828606435400) (lf 14429642899) (lf 14429642899)) (node (lf 106115691389105) (lf 122055857782806) (lf 106115691389105) (lf 106115691389105)) (lf 974899) (lf 105564659515436)) (node (node (lf 1351843) (lf 1130507969201946632) (lf 1351843) (lf 1351843)) (lf 57729796874249) (lf 9445881521099197104318) (lf 123159530176596)) (node (node (lf 792728653582860428) (lf 138001058627616) (lf 792728653582860428) (lf 792728653582860428)) (lf 14430150867) (lf 3375413) (lf 8265060173910305767468)))) (node (node (node (node (lf 548899) (lf 1144008871808679980) (lf 548899) (lf 548899)) (node (lf 11215908654132681342992) (lf 1130496976098770982) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 990909030104334484) (lf 3260743)) (node (node (lf 5436088337) (lf 7896071256936496496698) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 138003608305758) (lf 32439015923739) (lf 32439015923739)) (lf 15168209060) (lf 102261695397895)) (node (node (lf 1270064576834265098) (lf 1117002666804592712) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 14161600707) (lf 999890383721447462) (lf 14161600707) (lf 14161600707)) (lf 8523800679) (lf 12080463924)) (node (node (lf 15503646887) (lf 1130525561656688652) (lf 15503646887) (lf 15503646887)) (lf 119860459299010) (lf 3547567) (lf 16643981418))) (node (node (node (lf 2483200005) (lf 9371900851529957670964) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 1130512369530224682) (lf 12148170899) (lf 12148170899)) (lf 1558297154224275482) (lf 3408225)) (node (node (lf 46732801122309) (lf 8486484160886587736122) (lf 46732801122309) (lf 46732801122309)) (node (lf 864795044787683500) (lf 81373255860236) (lf 864795044787683500) (lf 864795044787683500)) (lf 7449960523) (lf 136349643374616)) (node (node (lf 1827007) (lf 981902373625217110) (lf 1827007) (lf 1827007)) (node (lf 14295867589) (lf 107764488405060) (lf 14295867589) (lf 14295867589)) (lf 2039929) (lf 119859250413626)) (node (node (lf 101166882275464) (lf 138001058545686) (lf 101166882275464) (lf 101166882275464)) (lf 936861435992506508) (lf 3326223) (lf 7527091331768779194412))) (node (node (node (lf 1122313) (lf 9150422830154240180278) (lf 1122313) (lf 1122313)) (node (lf 828761849185206420) (lf 138001998348358) (lf 828761849185206420) (lf 828761849185206420)) (lf 69825498701911) (lf 3375481)) (node (node (lf 47832447000599) (lf 8486457142587358347328) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117047) (lf 87970862596116) (lf 140200686117047) (lf 140200686117047)) (lf 17114718439) (lf 8043744270026546003992)) (node (node (lf 3422871587) (lf 9372063005305799114848) (lf 3422871587) (lf 3422871587)) (node (lf 126457260597442) (lf 999907975907491910) (lf 126457260597442) (lf 126457260597442)) (lf 1810621) (lf 123158724870216)) (node (node (lf 12483649698) (lf 1130507970409906202) (lf 12483649698) (lf 12483649698)) (lf 53331750395977) (lf 3211559) (lf 8043645201829859950636))) (node (node (node (lf 112711552835717) (lf 954863183674900534) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 1130534361507938372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 193520556703776) (lf 12214255627)) (node (node (lf 1253401) (lf 8043735289215570313288) (lf 1253401) (lf 1253401)) (node (lf 141300197695665) (lf 10335617050) (lf 141300197695665) (lf 141300197695665)) (lf 1666396739890462770) (lf 117659287601196)) (node (node (lf 11611185285) (lf 1130517864806744072) (lf 11611185285) (lf 11611185285)) (lf 110514274869385) (lf 17249067201) (lf 119861129461846)) (node (node (lf 3288719403) (lf 1130514567882424352) (lf 3288719403) (lf 3288719403)) (lf 14698602707) (lf 3359031) (lf 7896161321232462676012)))) (node (node (node (node (lf 1597573) (lf 7527136372163099492404) (lf 1597573) (lf 1597573)) (node (lf 1450157) (lf 1130511269750145062) (lf 1450157) (lf 1450157)) (lf 12618104422856248672326) (lf 3244363)) (node (node (lf 1812111379) (lf 9371810782835944980538) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 81372987424776) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61029942616103) (lf 1144019866924613643)) (node (node (lf 14698373275) (lf 954875278302806092) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 12349423658) (lf 1613893) (lf 1613893)) (lf 7986667575) (lf 109963377180726)) (node (node (lf 12416508069) (lf 1130491477332590612) (lf 12416508069) (lf 12416508069)) (lf 14631395522) (lf 3227913) (lf 7379508371979579588652))) (node (node (node (lf 13221568645) (lf 8265123228703135580212) (lf 13221568645) (lf 13221568645)) (node (lf 12550824099) (lf 1130525563669954602) (lf 12550824099) (lf 12550824099)) (lf 9224371956933029609626) (lf 3457383)) (node (node (lf 117110136283283) (lf 1035930175990972474) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956087) (lf 765688909446594572) (lf 69823350956087) (lf 69823350956087)) (lf 13355938164155175485482) (lf 774702705905336344)) (node (node (lf 53330676293649) (lf 9371954913417183887446) (lf 53330676293649) (lf 53330676293649)) (node (lf 7822338331541218279556) (lf 13960151120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 25233924200) (lf 109964048269376)) (node (node (lf 58827026571307) (lf 1130514567211335702) (lf 58827026571307) (lf 58827026571307)) (lf 5436465227) (lf 3277079) (lf 8486322023603420708908))) (node (node (node (lf 9740205143287027277830) (lf 8043645207327418089526) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34638307581975) (lf 138003608961118) (lf 34638307581975) (lf 34638307581975)) (lf 69825364418639) (lf 3473785)) (node (node (lf 10256777044238889312274) (lf 9150548936441364922432) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 17114325179) (lf 12349243412) (lf 17114325179) (lf 17114325179)) (lf 17248690353) (lf 8265123213309972791320)) (node (node (lf 15235063971) (lf 1130485978969063432) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 122059750096976) (lf 1646665) (lf 1646665)) (lf 1720444884563640414) (lf 139651399532616)) (node (node (lf 24741897609229) (lf 1130517866014703642) (lf 24741897609229) (lf 24741897609229)) (lf 14027432137) (lf 3195179) (lf 9371810775139363586092))) (node (node (node (lf 13691617421) (lf 8486466144289054965814) (lf 13691617421) (lf 13691617421)) (node (lf 101717107974297) (lf 138001997692998) (lf 101717107974297) (lf 101717107974297)) (lf 9445746397716005126304) (lf 14227767307)) (node (node (lf 18143619751945) (lf 9371900862525073948744) (lf 18143619751945) (lf 18143619751945)) (node (lf 9445602264933595480224) (lf 104464342564896) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023603) (lf 11543593004)) (node (node (lf 1351813) (lf 1130534357481406472) (lf 1351813) (lf 1351813)) (lf 110514207752328) (lf 2105537) (lf 123159932829786)) (node (node (lf 3154468903) (lf 137999447556128) (lf 3154468903) (lf 3154468903)) (lf 14698569875) (lf 3391803) (lf 954857686116761644)))) (node (node (node (node (lf 106663500726404) (lf 8265006135112823734324) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959857203) (lf 16845684774) (lf 3959857203) (lf 3959857203)) (lf 1108007568553951430) (lf 3424597)) (node (node (lf 10403094675) (lf 8486421110491804434490) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 87970057289736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108203214782563847118798886) (lf 100065759117336)) (node (node (lf 1319063) (lf 1144026463994724428) (lf 1319063) (lf 1319063)) (node (lf 13490495683) (lf 11409358890) (lf 13490495683) (lf 13490495683)) (lf 16712130743) (lf 119858981978166)) (node (node (lf 12416508041) (lf 1130507970007253012) (lf 12416508041) (lf 12416508041)) (lf 5167996941) (lf 3244301) (lf 8043591158634331406380))) (node (node (node (lf 11074183301) (lf 9371954894725486215220) (lf 11074183301) (lf 11074183301)) (node (lf 169328347856916) (lf 1130507971886301232) (lf 169328347856916) (lf 169328347856916)) (lf 14832853197) (lf 3211631)) (node (node (lf 117110136283269) (lf 7822320312737077985344) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705583) (lf 101164465848332) (lf 69823216705583) (lf 69823216705583)) (lf 200118230417452) (lf 7379562404179991855128)) (node (node (lf 12953329817) (lf 9371954915616207143002) (lf 12953329817) (lf 12953329817)) (node (lf 98531217785703672605851654) (lf 114361960628286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2089211) (lf 119859653066816)) (node (node (lf 90068884478223274941366282) (lf 137998776467478) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5302214727) (lf 3244315) (lf 7379535393577343860780))) (node (node (node (lf 106507) (lf 8265042165009354391606) (lf 106507) (lf 106507)) (node (lf 105015777091751) (lf 1130514569895690302) (lf 105015777091751) (lf 105015777091751)) (lf 140202699612375) (lf 3219847)) (node (node (lf 12282175639) (lf 1035933474525855808) (lf 12282175639) (lf 12282175639)) (node (lf 35738356162593) (lf 87970996813846) (lf 35738356162593) (lf 35738356162593)) (lf 140753461969072) (lf 1143997876692402200)) (node (node (lf 1351717) (lf 1130494775062216712) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 1071978764487688286) (lf 57729796874311) (lf 57729796874311)) (lf 140204310388959) (lf 126457528238156)) (node (node (lf 97318390292621) (lf 1130493677161185312) (lf 97318390292621) (lf 97318390292621)) (lf 1728595) (lf 3211569) (lf 900814490588217388))) (node (node (node (lf 1140957193) (lf 9371927874227233570870) (lf 1140957193) (lf 1140957193)) (node (lf 12953526453) (lf 1130525565817438282) (lf 12953526453) (lf 12953526453)) (lf 7181492323) (lf 868363)) (node (node (lf 101715631349897) (lf 8265123239698251857992) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033730115) (lf 93469494558756) (lf 5033730115) (lf 5033730115)) (lf 1859795) (lf 102266661453876)) (node (node (lf 12148056197) (lf 1130493675819008012) (lf 12148056197) (lf 12148056197)) (lf 50032947060803) (lf 3219847) (lf 139652607492186)) (node (node (lf 7449468967) (lf 1130500274499485732) (lf 7449468967) (lf 7449468967)) (lf 186922681647124) (lf 3408193) (lf 9371909854331165917228))))))
set_option maxRecDepth 524288 in
private def p21631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3134633c1f10302012c27c84f10a7e04bc26881270952302419c8c67183a31841e08a3698cf07c4025853f09a2124c5c78c2498bb080c5eb497f98ba25fc4c14c658a822e5462789b50046318e07a805098c315045188b95145d317e2a08393189e0e64011806a98bb07640ea89fc98b7171462cc64d0b2d315e2a083c3078e315650d8b951431314e03e8c518b4a15ee2bd85dd0421190624b849b14ed160e2e885830c821332627c541172a0e4c4c483a314e53136046808912b5312e2a1853f050a09f416d4c49978214ca4bfc1d312fd2f0e5e18532988f023460e4c459436126c538459d8cbe1672621c541138e275424d8b9513a5310650c8495144530fe046812313c130f62d2807c9877018c025814d184a06fc2e7865f0bad30e6018837100b930de0258c24986b01f40358c338b4a19742cd4c31806201c2617c3c3078e29c22c4c61100fa16242d74c2d80fa16942d4857b0b06164c3068007800e0152615c07d067e16a4326860c9853012c0268a18984f051c0e74c25829a06125f7c54117dd308e18084150689308624d833e983f15041e183c714862e545204c1d80fa16942bd85dd0419306e5ca8a74983316d40694c178132049c4e44c1593a62e544ea4c1380a2000c0694c11896a2942607cc0b00f9303632685b4981716d432685a8800f001c19f4c0980c2018c4e44c079402074c5144c038092009c04380f517c3014403e8be10b252f5e2a284da940b28144ae835d140d1fee2a18c0483d715242a187fb17ae07ac60181e5180b05640e74c0383d62f9c52d4bf389260d125f3c5430a7e0b9c12fc25f05b507ae5128be71496300c3fd81eb03be28ec0fb80630096150c29f812f15222f6c03e85a90b0617445f2825317e5300e5f38a4b024227e42a1853f010e25dc0958c0317e72fcc16d4c0389fa13c40d3826e97cf2f5c5068a2502921fec0e8812713ba01846018be7011a04844fc4c0397b604bc5484be783e2012c2a1853f00fa2f8c2d482dd0b060b6c2e8825303052f5e0f587fb03a2150c29f81e103c628ec525806303de04bc0958121152227044fc8bdb0092023403e85a90b0617445eb8a2517c62f9416e825305b52f5e0f587fb03c228ec03181e3149607bc0978a9117b604ac4e08049024227e4046807d0b4a15ec2ee81d10412150c29f82dd17ae0b6a2bfcbe317b62f9a0f5c9930ff6300c09089f90102017c2a48c05147607ac097812b024e2a444e089dd0afe03d4603457f80922f6c2bf807d03ee06545124c07834625da602c9930ff6300c09089f90102017c0e885430a8207740e78a0d003a00b409389dd00d2166c2bd85bb025e04ac1cb8a9113822a0c04c842b0219300e2a4854303d230060f68bff82a6073a5fec3b9009a01f42d285a90af6160c30c860d07a2112c19e47fb8ff6296a2bfc099009215fa3fdcbf11476150c29f812113f21fec52582e705b6094c130825f13822894024814d03ee06840d38183141a25dc2e68027010e03d45fdc57b0b2601423fdcbf114761fec0e98a0d03aa2fe44c9457f8b4a169c2d4857b0afe160c2e085bd0b6a04ec086844b01a92fe601d807097ef060c5fac5b70c86174a5efc0d300a21ffe2d9865d0b251fee3ff854109f613c4097812b024e2a444e08bdf15062e543fd4bed84360bea3fdca79084e10543fd47ff97da150429f84fb09e204bc0958127152227044ee842b15062e543ff8a7897e70b9c52d47ff884e10543ff4bf18a86072a5f7c3a307252fb62a084fb09e204bc095812715222774229842b15062e5421386ee97d72e5421346398cc218e25f4c5d50b0f01f42c385ac97cf048c5484be5829a060a5f1c20900fa17745f0c65d0b492f7e4ee854108561bc25eec03900e12f6e2a083c507822f6653c8b9515052dbe2838b6e97af097c52d4bd58a7e13425e9c4d109b52f462b584cf0ac517ce19384450811163e2c785f2979f0ffc5e6c6210a6a16362c686588b2316443314bcb84362f262bb84e0978f038c1374bc58a0e156a5d3cba70be92f0e11f8bc18ca22efe33085e8977b194429a458b8ca6162c30082e08b23164432785349777145419d8416977315c428fc51f0a712ede2b88538976b13b411f4bb38a0e14d25d8c155003d18c623683e10c62187c1ff4baf8a26156a5d6c13505c517be33285ee9757087411f4ba980b60de2314c0cf04b5187e32a861e8c37186c3328628974f199432745f18b1617c412d4ba5882e186c312c6650c490a7e2a1829d053e08dc0e445eb8caa17aa20cc517019e10625d1c46b1743194c32a8630973f144c15b8258973b0f841fe4b9b8026006c19b4b9985422e5e0a981c88487090c05080c0972b0c341cb4b9384fe2e46155824a95532aa41af8aa6971f08342e6865d0bb90a862a182a0971b183c32185b682af0a9c115824a82ab05540ab8504971713cc27f84228ae715cc29e4b8982462e0a5c3c443076914ee28c853a970b14fc2a188ba970725b42158972970305d42484421884610842938b7e96ef0c1c5bb4b7f86da2df6182834e96f70dc41a74b7986e601725bbc3a1071d2dd61b8834c96e705fc0b5801e96e3110c2a84b6f8a662db62ac8b6b8c9e2da6332866296cf142c29a4b658a1a14d21f6c3eb07da007a5b1c22505660a425b0c15903250f3e22583e508590da61e7833b06d1) (ReplayFast.packedGroup 6 0x4b44ec46b7840a06d429f854317ae049c4e586b7138e012c0f886bd05b62f5412981210926270c0c4808d171d1af610281b5024e272c35b8bd705ba271c0f8804b0a82048409789c318ea27640468b9513aa01941e08be28d6f084c2a487fb18d2156e0cb81e4840b06d41028127036a081429f85430ab60b6c17389cc8ab7086c0da82050242270c27e84f10256268c2ad826f1896069c4ac80f5042e1ada2adc12f13b204ac4d18121138606540ce8c390ff627144ac81eb139230241e481fb1805081610b855b139e081429f880f056a086c3e946bb901e0af43dc45e78a7e179c15982bd11c5179e29f8887056a216a2adc4f90d72049410284fd09e214fc136855b042a203c2f387b88ab713f4278826d040a14fc2ad885b11c6179e15e8a4c8ab713f4278826d040a14fc52682b50566221a102c543042e1f0a0dac5e7024e179c10281b5139a04844e185431896069c095855b0d79179e10281b509f2179c4e686b9834212322fac2b71099179e5c284fd09e2150c09285e704da213410d86b91125179e0928b8509fa13c42a1819b04e621342f3821b1125179e0e88bf1056e28ac50a81f718f508160da8b8509fa13e427885430bce17d409286bb040a28fc4088893056e321c42648118a92151464942058a8615242a282051926224a103cbc10479081635d8125170a13f4278853f0a8a150c10282b7109a09cc0c78bd2840b081c10281d117e204942a186910d1e26c45158c8503a62854501814d034a320c0e18967133e176464080f30c9a165c02846bb824a2e142a484fd09e215142a182f304da224c42686b9856e29322fac9cd139606d42f389cf03e6150c0da86910d1e2e140e881cb1392074c64589c512b2065c04489c7029a070c2ec85d70c9a197c2e885df17ca0adc10845e783a2150c5f881271392273462581210256322c35e89c30ab7268c07a8958836b204409381b51399089e288844f0ab506d640881d117e2208c11385f50cca179c2a0853f189604840958127025e270c4d189c9181227640da8c8b12b203d436f86bb0db209d422a86b918063232408c8231022273c09289b103a22fc451581b51906267c04a8c7c991b087c11e482390220744411812717e228ac0da8c7a990b065c0cd8a0303a628fa63dc12703a22fc45158063024a26c45268c7b03a6075c51f81a712ce04a408e8a6513d2300c1e083c50776313c52f4c7b949a07442a18a03034228fc642898703aa28ac0a981cc904708941298811044e17d433285e703a214fc2a189cf17e20b6c4e4812b0242268c4e189cd189609fc1738c8b139625640e980f5047a1ae2408c1d10a7e150c64c8811057a0acc4718c9f0562326c64748119932089c2fa86650bce07442a1881118f60ad441181cb145131ee64c82b1191a0494651482389f231ec13c8275192e208a63dc4f910b631ec64bc23d1727057c246481199320ac427e84f11021089e27e84f1044e0ac464c8297044a204610f8ca3024a323415a8811192e065c63d827310b5204627e84f1194a31ec5c9826d102132962a484fd1046216c13a824a994707442a18c9f8396272264cc1b51932327c65182b5191e27346458197034225644e389cb008e02245f2857b8af61732651c2b10a7e221c6468c8f139a14fc0d082791396238c16f8ca1823e270a64fcc990562152429f8545057a0acc4718c8f139a065c0d089c705ee095c08f89a299330ac42a4853f0a8a326415e82b311c6047464ec21b05ed326e2a48545192a15242a281a11925326609282b10a9213f42788545191a0ad46478c97032e06841398c9310b5325e092854909fa13c42a2826d10b6325610d82f29927047417b4c918bda181432d8534991f13e42464c8d89fa13e4278853f110e09b4643c273032e1232113c293052a089c11281b518fb31f4643812712b22734645c1a7034a272c0e989c49913023c03e4c8783a2259c6438c31130d321e0eb81d51406068c51f4c7d98fa273c643811d13d1321e09289b1010e03d4640804703a201442c9865d0b9a2f9450a8c85130e075c0ea8a03032a28fa642c5410a86046c0098070990715042a18c7e990315042a18025133e31fe04f811a98fb011c0318127025604bc09089a313b2270c04380f501a616cc2db865d0c86164c2d5807d078a0f041dd8c6513a931ee13c827f102131e61d580748cc719943318bc48b6316c432f859498cf272425a89d497072e0c4ac42138426080c2a4853f0a8a150c63c8c6705b531e61098c6909fa13c463bc12b04dd31d627c84f10a7e31ce25484d098e307bc0f88a0e98df30a45078a2f0312126451c4c6984062f5c2a485451872319e09082fa987314fc2a182db031e2f52109cbf1040614fc2a2854318722f5c090812b024e04bc2688c0909c20f2c633819f031e128c62682db05ba084c2f0864d0b2e31bc4d58957134a26f40f7804718d23072637cc4d009231ac4f189f513da07bc1e28c1c98d7012463681ef183a31a453a897318d62a3a636c04912c228e45178c6b81ea0d8c02b4c69878a0f044b58c6514e1319e2a084f909e226a450789e1144212a402481ef011a2e5460e83c1143531561e283c118a930e66258c3898bb02344be4c3998d23174090818117e213e4278853f18ce020c048808d09a225f44f88c39095131a662e812117e2)) (q (ReplayFast.packedGroup 6 0x6dc6354caf808e07e44f38c9f810e01f25f9c7fb0a8a136c2518a2f148227b452e81f90112281e16f8210940b15042a1868d872e006c08d433d84a6060402385410d1a2fcc19e8151032e064c5288493172a0e5c52c8a4f05fa0d8c19f433d808e013c2a08a09172a0e5c50382fd060e1054502833c984f1fec514819713f92fce0c08047024e094c3468bf30ff6150464f8a3118c20e5c20a8a3905fa309a5f9c54114be2e541cb8a5d003a0bf420a8bf30325327e031868d03020474023854103f2300c4f78b95072e27dc4f682fd082a309e1b1833c8d1b1fec0c08109036a047409380650d1a12d451589e3040228a40cb8c0313f91a361298181008e1a346138493184631fc2518a07032e293a63fca0d032e296a613c53f032613440a88a0c8d1b01943fd8181023a049c29f8c2709a201943fd80470926308c2518a5d13da1a345174c2794d227e451d868d83f2300a0c0c009021206d408e8129024e049402389a9134a26c44de87fb010e32644d5806303f201f42d285a90cba19342c9860d0302094c34689b7096a001c4e0468d808e15045ca8397136a007417e8307032626cc24985fb86ba0cfa0c0c125025226f464c8127136200244d487fb135607e408e89a5010e011c031807d0b56190c2fd85a90c9a18342d2865d0b26001c4e08555058a0b7c4d7819b1359001e023853f09a2128c24989b5137e0d8c0034009823a04a40938125008e1a3400489a5136226f404381fd1932060464f807d0b5219342e8868b8a862f940c18c27135506060928127001226c40fe811d134a021c34684fd09e2060413980470a92151417b89ad05be1a2c6524009823a013c0048c7f010e31344f24c7f8d1a047409285410a8632bc0fe885f13e603d463f89969953150c5f2818317bf309c4f1485f808e21d431685d50306002c0028bde80131a3408e8129008e150c65781fd10be00244fa80f510ea18b42ea8be50306304e6138a3690eb011c2cc85b91825217e65781fd0d1a0474023808700fe25f464181df132e278c079809517ca2fd40694009995e07f434680470a7e217c32185ab0ba6060c0c48009092601f426883c917b5217e657868d024a049c27e84f1030209cc08481b5023a32c4654885f042e14fc2a1885117e21eec0dc89e290bf1a34092812709fa13c40c08273023a04a42a384f90a7e15142aa8453089a27e426884d513ee12a44f8847706ce21d41a4885e996332bc3468125024e13f4278818104e61504656821b10ad32be3468127023a011c2a08543190227a404380f5192f01442c9865d0b66325a656c5410a7e150c43f82b5109132ae4f78b9513d932a62db8ca0994f01f416285ab0c8617ea650c0470a82150c07a8c9781a6024c08d468d992e04740938125008e152429f85450a8626944d8808703fa328417b8c8f05be329434682bd0d2d3296092811d134a049c4d882df025226f464c8c52994726e426a89c097f72fec2d24ca1824a04a44de8c99024e26c40fe811d134a021c0238c9f00fa169432e85931906265401280f700a1327e031805f1356326e0ef8978993315041e083c5136e2e544da4c97823a049c02385410a86095c64089e9010e03d402885930cba16942d9899f03ee28ac649c1cf0032046a4cfc127023a27a407a80870252299402385411906267c04a80d5082a29745ca8a5f00ca0f0403e4c8f947e095c4d64c0d981a16fa2edc5ad037a18b42ed4c8b825609aa643c54313fe2ffc513426184c21ada642cc8513b907760a981dc990b0a3451d4c7d872e290a308c5af068617f430841df8a86077c0e54c33986601f22d8c5a700f902c60128047010e014c2d880b098f7021c08e89e098d3289c1468a3e84bf14fc2a1825e83bb150c0ee81cc93e703cc4f94c5b98b604e261dcc590b3d30e604c80d297ab018c0de4ba1856a0b822fbc6610bed2e1602380870272034c60685c493e703dc4d249bb8c5a168a0f1c1e317f1238e3298600910f1c3c440c6ad015a1daa42dc5db002218b42c248238026046a310c9bb13e603d44b8458d8b1a1882408cba108d91ade29f854305ce0b6a32ac5070a6518ae330862a8ca71954329461d939e04944d8455b8cc2187222ac0f1047d081610f823e836b15042a181b5040a1adc22a81250ab628fc4d88049023a27a4046812914ca204451581cf0ff6007450a839703e2297c03283c118392046046853f00c607bc4088a6909a2124c60e8c3b078a28542518a5c90230f240f78063188d1aee0cb8a4c8beb073c515455b824a15242a2855b0bea324c35e45f58a9213f4278827304da1fec0cb827903ca1aea2adc54909fa13c416e86bb0bce09cc13687fb0ab5179e16e85430bce17d45c246bd8a86204235dc53f0a861f0c40782b50fa5115635b89cf040a06d42a485450d76271c22a82f305ee09e435e46bb939e152429f85450a861fec35d88230f86203c15a87d304f20bca411c54910451aee4e785490d76208e0f28197139920462f388928d7714fc2a186bb0f851af62a0853f023e048c0a189a313b2095c443887d089a220234ac04b0a862f940c18c271391115635b869508aa328234ac9c7139e13f42788543134609cc12b85e7109911564e3804b040a272c35b89cf03e606d42a084fd09e214fc2a182df011a224c34a88d911c6179c5f1827308aa) (q (ReplayFast.packedGroup 6 0x18b42d6807d0706131c53f8a91172a31d22fac53f0926130c2688a908bc701840fe80470a860a3451b81cf0396077c0a381d1131e060c03f802300d226ec2ea45d384ae07f40668047009e048c2dbc621187216dc32185d31951171e4ec81231385171612b8cad0a7e16cc15a87268b67112406684f10a7e150c27d885108a6108c423413b81a20334004854109fa13c429f854309f6271c4f08121024609cc50a8a2102760afc2158a1b172a0e5c50c8427003a10540e78a0f051a211c15b88aa857f150429f8543195a0acc15b88b2827703444f0812314420cf40668121142a13f427882730012271c03080470a82150c09d8a0f039e072c00e81d1072e286c215818704322844044899e830f150429f854310ae236c15e8890827703444f08123144203340908a150012271c2a084f10a7e150c27d828d0276225c448842b08a6286c5f5888e827703444f08121142a07e40918a21067a04ec50882ed142504ee00489c700c2011c0448be303a207540e9898117f227ea068c13b030e034450f41398b26165c32e864d0b66171406a85f50279034609780f5010e011c06882bf027217142e3864d0c86165c2da85d10bc6014407a80470006035420980f5010e011c02b83570d32321c52381f7184a1054249835314811a6604381f1042104e604380f502710afe07a808718b60afa2fac5410a7e112c2278c4b0db5034606882530b431adc52a42bf808e1a6209dc18701ea002409d85a1057e273a2d0c13b0b4203d404381fd10bd168609d8009030e03d44e382bf81322e1209dc133019a002409885f50276285215dcc590bc104ee15f89810012271c0c380f5010e011c2a181390276171c15d828d0c86283c2f181cb03be07441048a10857f00244e38061030e03d404380470a8604e409d85c7051a190c50785a1039607440db413b8132018409d810a830f14fc2a182dd030e094c16d82bf0beb095c53145c38a86051c0a685f48b570eac039413b8a8214fc2df85bd0c9a197c2da85c301aa04ec233c41308ce119215fc2dd0a8614fc0c3825305b6285415982b70a7e150c39a418781ea021c0668009008e03444e38061187216cc2db865d0c86164c2d5818700fa0afc4fd8699804e014215fc087008e014401080231302078c0388a1103c231c20dbc02300d1061e2a084fd09f213c429f8c57067a289451084d1025e09cc50a8cad0bce0e0c50d8b950951034607a808700120d0406889cb030e27140ee81b71391061e07a80870012011c29f814910be21d40ff862d13ba17540c340d18682034407a8087008e30e42d9865d0b260afc4c2802300a10d0607a808703e2217a15fc04701ea30e42db86430ba616cc32e8593010e14fc15f885f00a207fc00280270682061e0c3868d892613421a0ca3b03ba283215fc0f5010e06de0fb885e8303134452540d1808e03d40688c390b6619742c985b70c86174c07a8087008e14fc42f805103e207dc0ff8005004e321c0c381df0926134451d40d181ea021c004885f03e207dc4e581df139100262a08543025200240688999144103460c0811d0252049c09285490a8214fc2a287fb036e0afc06883c107920eec1e28bdb18c213442518a7713da29745398a7109aa0e4c6278bef07420bdc0f48a4107ae29ac16f81d506ca1f1a15fc5470a8213c42a284fb00c6017c03289e3130628c46308b9517de10542138477146611a434c40d1836e1fec0688181023a04a40938125008e0d0451589e3010e03d415f807d0b521a34326800318310afe3fd89e30a8e13c429f85450a8613ec10081f31476289c26884d5094611dc5198427145e11a420a8937057e22a2346c181023a1fec4f180f5010e1a321a0c181023a04941a089f301ea183a1a0c34101a2060409380471806000c64080d303f2303a601c34101a2060402385410a86325a1a0c11d009e021c626807f068227925fdc1f903de28fa346c04717f5183e6418996868304240da811d010e022c4f8897d17de183c4f741b78ff603440c0811d0252049c0238a6513ea28dc043806303f206dc03e85a90c9a16d465041b7825215042a18c270d1a29fa068c181001204740948127008e150412981b7144229944fa87fb010e03d451b8a5700c607e40cb8a0b004e052c60180510b2619743048579184e29fc5ca839714ea007417e830703260044536849301a20d741a04c278a7e0efc1e18a7515222f8625184d0836f00242a08543036e26664cc8c93141d267e0f98be2933300244cc833d030204744f080f5024e285463d804700c607e45f04999804a320c4cc4053808e00a41b28052867b150462a41b78a8214fc2a181b707820f241e28bdb09a2128c3468a70836f060408e8127008e0cf4304865d0b2606dc013899f184e27a24cfc1b7004e0cf4304865d0b261fec0c0811d008e267c4f18c27810e318a502c2011475267e19e860d0c9a16a408e8047009e018c0fc8caf00fa021c626819b13c9183e25a84d513f106de19e860d0c9a16a408e8127008e06dc0cb8c271406277c03181f9193d06de19e860d0c9a16a43fd811d024e28a40db8063195e280a0dbc12703021fec514833d0c1e190c2db860d0c9a16a4304865d0b26094c08481b5023a04a4092804f0a8a05440c98195140a294403284b518fe128c27083cb195e27a44cf8a3f010e) (ReplayFast.packedGroup 6 0xb7c44741b787920c6c00480470a8206dc0da89c7098a30244e48c6700fa12d45ca83970b52310c4e982fd060e19344e8860d0bf5131600480470a86073c0ef801d028e25ec02f802300fa0b0c2d28493093619744e983f98b26211a0dbc3c90636011c030807d0b521934306802901fa169432e859b01a204ac2a184c50aaa0fe42158a310396077c0e881b71315131603085431456072c0ef81d1036e261a22bc4a706a50fe62a0853f0efd0f462a0853f145628c42aa842b128503f602385410a860df41cb801d05fa0c1c0e78a2d141e0fe4630402987920c6c023806100fa16a432685d10b4e197c30a85d70b4a19742cd80d10256150427c84f101fa2e541c9839709560e641e8830707962fbc014845718bd00a60308a17130200a40354457808e126c61243f9893617ea1e8c54101a204ac08f83c9008e018403e85a70cbe175c30a80fd072e0bf45ca85a90c9a18341e889e113e227b41b08c2087a30334068811f0a8a151c23b854102560f24023806100fa169c32f85d70c2a03f41c98399172a169432e86190b3614fc2a183d10aaa0a3445c88b508d2317c24d8a1c87a3298452e846906c20f4207ec06107920fe450a85c314be10ac25a80fc87f314fc2a18555051a12c445d413b8a82150c09d89e8871712d4458431b81a2047c09580cd001215042a18087011201fc04589c313d227d44fc89e512fa27c40ef8bef13c604ee4f7828d096a10ac45840d1819a000400480470a86268c4d489bd00c204ec64c80d11356073c00e831b138207fc1c582c3011201fc64d89ac871713c427d8493093626d421183548637000400489a3019a26f42a180d1135626a40e58c9902760184023853f09a2124c16082c303e2085c4d642c397d20612068c001019a26f464c89a9027600244d18061008e14fc0fb80d11382134424981850baa18b42d6807d0583022404589ad09aa26e2068c001135207dc06689bd193204ec00489a300c2011c2a0853f01a226dc21584b5128e15544d88121134a021c03e85a70cbe175c30a80fd837e12f41c540d1827600244d18061008e15045ca8393072e26d41cc801b002e0bf4183849b136600a41ae833f0c12182c306865d0cbe1934303857d0b520c6c008807d07f2025c0438995134a26bc07e80c2819b000409689a9027600244d18061025e26c40fe8123134a021c27e84f104e6011c2a084f90a7e033416f85e7057e26b406889c109a2124c26a8185095226e42ea8b950c5a26dc2d683b700f9034609d8009134601840fe8087008e03442ea862d0b5a166403e8383077a0f1c63289b681a307f40c28497137d0336000812d135204ec00489a300c204bc4d881fd0246269404384fd09e209cc02385410a7e03340c28493058213444d689c1093626d45ca89b7078601f42d285a70cba197c2cd85d701a226ac14684b503850b0609d8009134601844d280871362011c2a4854504060bdc35e885713821314447413b8a86051c0a681cf135503360238001025a04bc4d88009134626a409189a5010e03340fe85cd0cba177409d8211191d04ee0968001024626940438009134601844d4812f136207f402385d50c5a16b403e85d10c9a17e42ec85a30a8213e4278853f01a226ac0a6828d0586070c26389c109a2135425489b9172a0edc4db40d1801204b44d180610246269404385430396077c0e881b712f1033603081fd0a82150c34585d50b9a1744316865d0c9a16b42ee85f900fa0b0414689ab039e072c00e81d1072e08244db89ad07860edc651400189fa13c406680d10276171432182b104ae09cc000857f08ae01fc2e982570562033400481310b6e026412b81fd008e150c2d9828d058a060c0a38149039e321c4fe81e313050b162a085d50ba218b432685b90bf20364162844f08a6061c0a1887888af095c000809900c207f415880cd0012011c2e981310b6e225c0a481830baa1744316864d0b5a16e42fc807d01b2115c16245b7856200242a1813114ae291c17685e3108515fe068813b0b8a190c12b80cd09fa13c41588273000207f402380890af615fc2e985b71521174e12b85d3000116de03081fd0a8214fc2a185b7146e0a3442488510bea21322dbc5410a86073c0e5801d03a20e5c5f183c314fd15fe02381fd04ae02242bd800100c200242db85b30afe15541e48ca68aff150c2bf8c8503a2072a2bdc53f09a2124c2bd8188800307f400485c70d2a17542e685d10c5a197432685ad0b3217742fc82c50aaa277400089cb01120842000c009008e13544eb89db01160eec1b3807d0002015244bc5b3051a321c44b82ed0e29225e51481dd140116ce2a085430b662122321c64314c5223e0ff80470112314a42bc1f10a7e1344249857b0309190e06885c50276002409089c30c86215c0f881f713ca278c10c8bf090af011c29f854313ce0b9c4f2808910ae27e426884930422178432685d1030a30945ef4875839e278a42bc4c117ad171606880090b8a215c4e781211385217e091812f13d1215e2e282dd0c86298a423c34f06ae0152324c6610c9213ba35bc1f103ee28fc5158699842e072a321c13b01a214fc2a1812105b6094c2db81f103ee27944f18621842e2fc22dbc047019a013c2db45c582760344066800909fa13c415882730b8a171c2e98a8a8beb15042fa81890baa)))) (q (q (ReplayFast.packedGroup 6 0x138426884a30926000c00487fb181215242a085431386278c4fb89ed051a0d8c01083bf13de0e4c5f783d703d225f4029c1d50f7d00860238c2c800f2f5c000853f09a2128c249800300121fec604804710be001c4f189e913ee27b44fa81ef02560d8c1e289a500fa105430840078006217c5eb80010a7e1344251849300121fec6048047023e04844d880d114ce29745328363082a0f142c483428007151400184da800b30bc53c83bf1505000e003800900021fec60480470a7e151426884a309c200140e8805503de074c0ea8053000604bc547898f00422fbc2c98a7f0cba309c61e40538002014c0968a0b032e295a001c00500aa07540e885450002138429f84d1094600243fd8c09008e04e40108a77000626441df8bef150104e6002805503aa07bc2a2800109c214fc268813300121fec60480470b26165c32e864d0b4a178403e8bf3140e0efc4c3805797de297a029c0f5134e065c4d74021808e015c029805106c629ac0108c7913110156000853f09a2128c00387fb009e28dc097812d01a228ac4d58a07057631b2002c5450002138429f84d10946001c00487fb1812011c2a481ff03d22fbc0028a37145e28c409783bf01a23072002c545000213842a487fb03fe07a45f7853f09a2128c00380091812011c0f78055025e04e400282df13a627541df8be280ab000429f84d1094600243fd8c09008e29d453f83bf183900160f78545000213842a487fb03fe07a45f7853f09a2128c00381330012302402385410a860bdc09c82df051a2f8c1078891112617842ef83830c9a197c5408a710b2e175c1b181bd000a01520ffc0010a7e134400381330ff615242a2854304260bdc068813905be1ef43eb82bd031e1eaa09cc0010a7e1344251804714ca299c52e812d06c626c410680f50bca015c316859881fb0b7c066c28d0f79001e00087fb0a92150429f8545000e0eec1e483c1078a2f6c63084d1094613845388a7707262fbc5bb8c4f07ae07a453581d506ca1ba2003c54509b6002400087fb1812011c00380d100fa03342d2865d0bba281c35d40d197f607cc51540cd80fa30742d2865d0bba281c51581d31405001e000853f09a2128c00487fb1812011c003825f05ba03340f78c52819b000412f82dd02561fec023804f1356305c07a813918d9001e000853f025604cc3fd85490a8a150c17d82db04a6001c0f78a28800f002400087fb1812011c03e85a50b52197432685930c1a16d400380f518722732001c7fb147207bc03e85a50cba1774503821114ce0b7412f8a588003002402380cd01a204ac08f80fd0002271c4f08a1514420cf4030808700fa169432e85dd0006281c508400381a2047c00089e1010e00244e3806101fa011c0668a21067a01f42d2865d0c32000c26a8a23143a11a41b383d2800303f429f800309a2124c068811f019a00240238543000207fc4ec89f500c2021c2d985b7148e0b7c42b8147029a168a2dbc53f09a2150427c84f109aa12a45428b95076e29fa2d9c07d0b5219342e885430586309460945a3839e28da0ffc0fd0a7e000c268849301a2047c00480470a82150c0ff89c3010e0fe426281cf003a051c1cb82c300ca2752262cc091392053416143f98a820f041e28c1483ff03f429f800309a2124c068811f008e150403081ff04020c6c16183c1078a32aa18dc0890116279426a89f08403150c0a3814d10e907fe030800101fa14fc00184d10926011c2a084f909e2150c04384a906722e540ff8147001605340e78c61078210ac03e85a70cbe16f408641ff858606141dd83c10b9a29ec32e84d50bba281c52141b780fa0b7c628400181fa14fc00184d10926034408f812b019a0004023861d13d2170c5328061010e0b0c087c54107820f1452f8b9514b903f6068812b0a8603f40fe86b681fb03440958543142a07e40f98a0f0d322842001c0d10256000c014c02903fe080450a4029944a07f453440038636034408f812b019a002402385490a8215142a18029144a27745348a9117b6018403e85a90c9a17440018a3b039e00740a38397150610ac0c18253057e32740c3400380122774030804717b601f42d3865f0b7a1504146810b021e0034001842b15062e541c9839714f20e641838c3514de264c1ae8bef17fa2a22014c31b01a204ac06680090a8200a45108a6513b203f451b828d036e0f0c1e38c1b14fd06de07e8a37029a00244ec8061008e150403e85a70b52197c32685d70c1a070c25a8a7f172a0e5c53a82fd060e126c2fd8a6c81fb00244ec8061008e15042a181cf003a051c0a98397141629fc01383c3058601f4249849b0b4a29d432e83f880530c6c068811f0256011c2a485410a7e15141e481b705ee00a4262806100fa16a4326860d01fa168c4f08a15143628442aa85b28b47168c2a285490256047c17b85410a7e150c0a381490b86073c643855513c628c42d9c2df0856236a2d1c3c9008e018403e85a90c9a17442d2865d0bba15142a4812b023e0bdc0c182530b6e15542d985a313de10ac15f45b78a8628ac51f81cb03a208322d9c5550b460b7c2bf82be8b4701841e485410a7e236c447857f8856290a262c5450a920344095811f05ee0f24004853f138e273c4e189cb0aaa0b7c34b888e80530344095811f036e0f2400480630052271c4e789c31396) (ReplayFast.packedGroup 6 0x97c30ac55510fd178651d84f909e228bc25585e10c2312bc44145b3834e29320ffc4fd09e209cc00085410a86257c4ab8967170616ca09dc28d0a7e150c09d84b5117615540ff413b89e213e42558a79152210ac2a08543051a166409d88ae8c17069c1354609811e0b0a303ca7b011e27ba2fdc00112b6023c4b743d1947613e42788a2f095617841e845d38ba607e40fb8a148ba7174c51545f98002061c5c181a714a204462158a56801706f4005814d0222286c2158a208bc7178c4e045f587b61382068cbfb01a2289a2efc4f109f20ce42558a370bc2177a2f1c4b51355178651d849b141d177e29f8a3b141e26ac2aa82571109174e0fe8a0e827704ec51245c785be22422e2c1d50f81061e15f81868b870b7c0c345b3851a095c42445af839628aa2d1c5550936250a2ccc5410a7e150c146855511650e2e2a0854314ea28dc5488b95051a0e2c53f45978a8214fc2a188b3115a113c45345938432072a2c4ca0f03be26022bfc07d181603521e2c257077712d4426400d8b7a175c30a800c87130f2c270437f856215242a285431482048c4f682f7068b0b7c449433f87b21382006c28d03f201840064003867e000c517433f86720efc0018a30842707cc0fe8a10841f125445b41ff94422a4427c84f10a8629d425581eb893622da09dc499152503f60f58a688117008c03640898a8a138202bc98b03d2013e0ea80fc8013150c0e7801d000f15041cb400389f213c429f87fb18e500060048003011201fc0458001139625ec4eb8bef09aa07fa000c003011601fc04480010a82150c09d81210246001c627804f00ae083c1098a6514fe2a44146838a8427083c027800300fe022c0038c4f027604842a0853f0a860cfc45888b3068a155410943458002000c044808b000e015c546433f841e04ec090828d14c5083e000807b8ff628d202bc00f14821354539404f800601fc0458007189e29f409d8123004f10ac54540078276048c090811f0006022c03f80010ff61504278853f0a8613ec19c8427009e009c02b820f051a22c445388b3063612d42aa807b000e26f218dca91082a2702107c4fb09e20ce4213854114ca26c45348a61130e10545f78213125d015e27d84f10672109c2a0853f145626ac51b8a3b082a15544994027809e13ec09d812309e2047c19c84270242000c045807f011200043fd82c10636015c146800700f610ac0138a46800f083c003898f17de2a12003c53f0a86001a107c99317de2a2203dca8314fe1554107402780021fec001807f011604ec09182c10242015c146811f06360264027807b00123024180842b152212d401381951415015e5328a61130e10ac02b431b85fa25e45f789b8858328dc4c18a3308562fbc518404f89f604ec09184f1023e0ce421381210006022c04480010ff615042a182c10636013c1a284d518d20cfc52343458a82150c5308a85051a0cfe20a88a6809f00043fd80030112022c18d813b0246048403f833d14c20a34027433d89aa26145238bef0afd013e09d811f00060b0427d812309e20ce4213808b00fe013c2a08543150a2634543842b082a0d8c53d889907260e9c1ba431b944e1354519413b80060224043800113ca04ec5f389e68277000c043807f12fa022c4f88bef13de00043fd89e3063627e425a85410a8627a409d828d05fe22c44f5837f0756228209dc003010e01fc4be808b13e22fbc4f780010ff6278c18d89f9096a02244f2807b001230244f4813b051a27d409689a50132009c0ca89de804f011c013814b10b6070a18dc003010e0c6a029c5af00f9003625a800d00a50bf64de842b136d0aee548842b057507ee3268580827304e40fd40038002000c17dc4f9032a123215dc54117b1097e630842b146d084e25a8a5e83f728ac0fd8a6880ef151c2a0807100ee005c01e8397075908462a284d8841f13ec22484f10672109c2a0853f0a8622cc455842b082a26da0ffc0010ff600240e0c1b518ce27720c0c5410a7e1554215877e827307e45024055860e122a010c09901a9000e0008009008e14fc00189cb004228fc090812b025e2f5c4f289ad148e134400780f50132124c5248a4106c60f1420a80d5171a0d0a010c0010ff6000c5138009139615042a28543051a008460f8a4b001e13845248a4106c60efc521839307ae1caa010c0010ff6000c51381f90012272c1468c09008e150403e85a70cbe16f42eb8615004229045ca8a43001a003c52584b500a7070425e8388801f14fc5f0400d83f20a34006800f02220e140e14021801200043fd8c090006289c0fc804700fa16a4326860d0a8229241b18021067e0bf41808c7c804314fc24984950301001e20a85551155000e00480010ff6302402385410a7e15140018bd709a2124c25184e10796001c0f98055023e048c029807d0b521934306813900422a3c4df8c23082a2a041a282fd072d00861b180208273002400087fb181207cc023807d0b4e197c2de89d314ea28bc4da828d0132044460e842b03aa313c53840538a8a13841e580010ff600242a485410a86014c4e98a75145e29dc1e0828d14e20e4c6278bef16ee0f5c0ea81e914d60d943df40538a8a138400087fb001215242a08543078a0efc2e38a37151e29fc146836307262fbc1eb898f03d2014a02ac00703e6151429f8bd70002)) (q (ReplayFast.packedGroup 6 0xafc1628188809f001402781111489013e2a481e909fa13c413980010a8225845138a0f146e26ac2158257010a1ed40d2897e801714fc2688493000a084c030854909fa13e427885450a860bdc005812d04e6061c02781bd051a070401884e109520dc402e80ef038601dc4f08c3f13520b7c5038049112617941c1858680ef0a34030804b029a30942e8864d0bb201da0e1c213142226b4647804b184a2fd461c41c18002150c4af896312b6255c16f8257108506f609681c0809f15142a4800505ee13f4278853f09a2002c0968273030e124c10980610a8607a40e0828d041e06f44f0804f130106f60258c25029a012c2ea85d10c5a19342d685d9038606f41c181d518ba01f2107c4fd09e209cc2a18a11191e1c4a0e0c213144e283c4f189ab00960b7c04682570af504ee2a481e9000225840e08962801715142a4800505ee04ec0c084e100162884215820e80af28c452185490a86015a088c28d000a084c03085490a82150c0f482110222075404187c10d0a1f0c2158383144201f40a685da842300042a08543170617144a941c18002150c4ad804f12a5002e02585450a92001417b821300c2150c09d818103820a34108820f085627d416f808d11260e0c03e85a70cbe16f42eb800b03a6282c0d28a56841f00c42a2854905ee13f427c84f1041d084601884fd09f213c4523842b041f02140c3827301f62de40d2848e838300c403385450a920bdc1e5821300c213f42788a2713c628dc160808d0b860f04042807d04a609cc2d480fb0c9a01742e8837118dd06062a4854303d2060414681c1041e10ac4fa804f131d083e2a0854311221f0416f81d512f907062a08543148e10ac39741818a82289c4f18a3705be10ac39f413b800215042a1896112c6256c5c1828d0b8d04462a481e90a82150c4c2898f08561f044bf81a5010b152427e84f10a8a09ac179818680ef06f4014c1d1186100162a18005139e00a434c81c08053271c0fe804b13aa019429f854309aa13444eb8493076e01dc0ef81cf12f6051c014407793aa13544eb83b70a7e134424989c70222021403b897a822307f402584c4800b0014088407789aa01da014c08505850016002800112da069c5284005827600a400284fd09f213c42a1818104e6083c091825f03ba077c0e7801d04220aec03080010a82257c4ab897712b625744a9804b04ae0f0c01680810e4a30d41c0871e842304ec108425f841e048c0c0813b09fa13c4139831b0a9215142a1825f051a0bb425a85e705fa224a176c543144a270412b871284bf28ec50789ab04ae12bc392420f89fa13c40c082730276001419c84f90a8604c410781cf003a084412f82bb894e2dea12fc0010a8214fc4af895712ee2e0c4b982570c29083e107828d05da097a107ca3b141e26ac12b861c830304ec00283390a8604b4107821506e20aec00a81cf03010aee27c84f100ba038422b41818a82150c0c0828d0e5e150c15d84b50e65097e2a08543109a212425a82ba830328ec0c08a36842b00044bb818112e5083e096811f027615242a2820f042a069c17a85f8842b13f4278860a841f15142a384770002150429f8977170625cc4b7895b0aaa11a449f413b827629f206cc257013207f402585410a7e150c146814d109221440c5845301b2175209dc5430d3213f4278813b04e613541078077842e01da107c5470a860ec410a828d03d6097c12b8a1d041e260212fc5431372083c4bc42159466283c4c189ab0736095c38c413b8a861a6409684d5023e001419c80610ba604ec10a828d03f60e2c510814d04bd0e2e08f85490a8a10ac0c382fd834e0bd212fc04b025a047c29f84d1092613542db89f50c122a1210ac5450a8e11dc2a0853f0a8628cc4f1825f146e11a443c893f057a22b2107c39b0e5907ee2a2854708ee00042a08543170625cc4b7895b08d222b20f5c5410a8621344248381108904ee09684d50a8a151c08f847709fa13c4075826b034e00045c1897312c20a342cb4005800a044600085b2800b13c463a84f9095613f429f8543000a286c5418c45078a31d45418c4509e213e4255853f025a29fc2aa878c800b31d401484f109f212ac0028c2900c213f42a1811104e604ec091821503d606cc0ee81df0396073c0e88147041e0bf450c89a913c216244fd8301013200b4040801103f601a217ec257136a26944bc849b01020b0a107c7231882190439141eb89e213e42558543077607ac50c8a0f14460a3425a820e842b13c427c84ab144a270453c825715261264391413b89fa13c4088827318ea150c09d82fd042a072a088c4f118ea152427e8545023e04b41c581a704d60bd40888186878b09cc4db82571096221414682b51462164c42c41eb84ae07ac14689aa8777150c2f0828d07750c6e0008961051a0f1217ec3d1146d085618d82fd04290c6e27884f90956150418d8a2514322884511842b092a21ea18dc4fb09e2109c2a0859910f621cc320831b14f116662158a910c8218421c5c4f109f212ac00085410a7e257c4bb896b1706168c4b94215842a061a0fdc1fb0b3d01b6619806c81b318b42dc80d885db0bf41c581870b320bb452d42fd88560bf412b8a208b6716cc4b346438e260adc39441eb8a86095c4da89c10bc607aa1e2c0010a86257c4ab83c512ed18762a0853f146e) (q (ReplayFast.packedGroup 6 0x20e0068a11133a27fc647814917ee01da03dc125134a26b44d3808d05be2f8c0e881d317e226aa026c0010a9215144b38963023a07cc17b807a801f1fec0268693136a003c2f1407b80ca04940008963189a255c4ad804905be320c4aa809501e204a44b983c100fa16942d4865d0c9a17042da813d01a60354129844b030d01de04a80f101a5002e000800b033606744b24067805e0042005c003023a002a02bc057135d00860008964801700042d986210a8a000c09284fd09e209cc00581a700ee15240d1824b05ea019c03d8103004101ee27884f9094e020c08481b5024a13ec04f8129010a016c211835300f6304452d40858a8e13ec0708409018d00860418109036a049427884fb00ba0dc42128a510a8214fc01083d508ca01ec25a8a5a810715042a1882280f7177c5174021830e178c1c0802104ae283c25a8a2480ef000c09284fd09e209cc00584d5034e068c10b8bf100cf15242a282f50006049427e84f104e6174c52884f909fa05740c38125001a04240da854700ca0e0c1c28381145226bc02b802107620eb46418031142605345f285d50c5a16b42c2806701de017418e801f0126004403b8997005e277a03bcc8914a5019e2d685b900fa034c04a8997011e268202bc257142500860428852801b012402589a8801704240da81250002150429f895f12da256c4ab804b03fa019412b800512ee0f0c25a896117e207740ef81d112ba254c040802d00da0e04094887f0aaa25ca002c065009600042a184d512de17ec1db807d0b5219342e880050316051c0a681cf12c1001629f868c80070004002800312b2067c4e64003800a00040058003000a1fec2a4800d0042015c0cf819903ca2944091828d0a82150c51e8a5708561f040e98a0080af0084146800d000600143fd800100ae019c0cb896480cf00044b185490a82150c4ae81e500ed015e0008b88804301ec002400d85f60012001c003000a0004005c967033e2932001c5450a92002c17b80050ff60004001896d13de015c3fd8549186206640f2400380162f5c002800b0a8a152417b800d0ff60344604853f001e0084268806700060a340c7819f0332061c0f280d701b230c404480ff13ca020c4be40ff811a02044c240d9877e0e0c1bf40d7809a293a044c07d0b4a19742cd808913fe261401681d700d102264bf8c1c8007289c4f18003145e023402681b680cf14fc268800f0a8a152417b87fb01a230240c08067031e061c215833d13ea29d461382df011a0134014c02917c500860058088801b1fec00085410a8625844b1895b02760a3401082df001e224c448808912d60e04446897507ae0eac445835b12d1002e002800101b2001400080d7001600143fd8c09033a1fec09c800109f2150c4bb8961078612d4146868f001a197c2d3863f00fa17ec07f896b099a124c5bf848a81ff0f0c00084cd092a25d2005c00500020364002853f00161344249800f09aa1fec604854101fe28c453d860714e22a040fc804d07720d7c03e85a50b52197432686190c1a0f4c233834281ff001429f84d10926003c26a87fb1812067400089610bf625bc4b5897503f20edc026830106be30aa005c0050002002c06cc19d12cd002e00280010016035e0ce896c80170014005819d0429002e00287fb09aa06740008961051a07ea002c0d90246036400589d500ca00145eb89cf011227344e389cb13b20fe40008959042603fc0d289c501ae020c4bd803100ba0dc463a40d78292035a06cc00b138e012c4ea8065000a273c10989cb0a92151417b89c3011a03644ee83c3036d036604689cf05be271c02581b501b20e0c2e182530af50366032808d009606da005c0050016044406c40d78096035a088ca4d0002259c27c80ff034a022424780e1806e2de206cc00b000a2f5c5268a3f13d2023450a81f1009600044b3853f0a860694501814909a2124c0c285cd0cba177410681d103a616ba06bc53f0d1a0b0a042c53f03d60ad4434407783a61f02005c00500162f5a027c5490a8630040e540278dce12ec3a240218002150c4bb896112b612d41468344801700140058543039e00840a3801d042613f427c84f10a7e151427d811f024613441398493004e1384254842316e9009e091811f0002257c5c1897312ae012c15f81850132095c16240218016150c0e78147000a00840138a1a80431514002800b0a86072c0e78147003a00540e8821309f213c429f84d10926013c0968077010a1384254837116ea017420980ef143e012c0c285d50b9a18b432e85b90bba082c16f802113490216000895f12b6313402582df10ad01de2498147003a0054109800109f213c42a28963142226b4647804b0132062c27084a90baa0dc45ba862d00ba104c2dc80ef01ad013e2a2854905ee007400a821300c213e4278813100ee013c27084a906e22dd4070805c809f00044b983c1009d01de00e800109f213c42a28963148e10ac27084a9030e03ac5ba404f8002257c4ad8c4d00960b7c5f1400b800a13f4278853f09a2124c0058a1b1462013c08f812304e626dc06c8a7e809f28c40a680278096290c4f782df011a215a005c53f09a2001427e84f909e21514005811f024609cc027807703fe00c427084a906e2017409f8027030d01de091811f0926084c5078a371356012c215809904ae) (ReplayFast.packedGroup 6 0x6e45b143618b1a14da1aec365168907de1ae8363168d034e1b0836316b100b60fb8c368047008c0694005800a00b21b2c365169915e63288bbf17550d9e5a48367169915ce088864e8ad316342984567890212322b2c4ff09e61092272c57709c9158e5df82408ac315ac2a8455581ea2b2a2a3c5070aad14ee0568404851303d457c41898512062228cc5190ad214e228ec0f11531126e24d80f501ee2b2224dcacd01e62b7224cc499161e2c2424a8b10893312645a7849716a1126624c849b16bd146e24084a8826314540988bba8a2f02b41dc44fd846213c61548088806300c402e44ef860e0e3a047c525011d12d618a850482b305640e44099813203c406a41dd893612d40ee44e7862a0e421ddc2a5077513962a182a50aa1135e26784cd8a420212262c52b0a090dde1aa8376897f14ac211443989ca139c21c44378a4a0b3c21b44ab8902122a1b8c48d0916010c1b844798a56107a23bc22f016e0942216c44d08590cb618f832d003d036629080d888e705d42464467815a324411f44578ca22efc646445587c60ffa21dc5170c5110e61ff823f029a188a21bc56f010510d62f88666886714d42c7865a8857113421743f9807a01d21eac50f0ab100d601a805c87a7198c3274347868e007a121c24316c9031e01f80c687a3128c0c943c5809215fa1e1c043003d0f062948504877f17ac30043bb858e08c402b43b987c20ffa1dbc3e1044e0ffc1d3c61f0ccd0a1e1438572873705b41254393888215421c5c4410811032e1f7807c818b032c00980c4870f0ca4245438589fe122a1c1c12f05e90dfe01e83a706e30c1c19b43458a720d0e279848c867b1404247431d87c20c6e2ad83fc852b0ad414a430982f60942180c52b084d0bf6295826c85f715dc10d84da85f3113c23642f3843a0adc12d42f189fe1234245804306120cda176c3e708150ba6155855085cf08a412742c585560932161c32f091d0b0629580e304d90afe15880888577120c24542a38a56038c211429d8656122a14dc485003d0a3e2a684d884e3016c1bd42698aee2fb20ffc48503fd09861ec84d884bf0aa42a8424391c60b8a10ac3d908e1084e10f8296842310fc03b420f807a01ca106c393072e0c1c5c3420b806201ca104c3ef00d9080623c854b08e50556282815503ff120c00f41fb88b211c20fcc311061e14120f9c19f066d07c6114824a83d70ba42a841e98a4615b422c808283bf00fc04e824701f203020eec583186d061e26b8550830301fc01180468297052c0c3818102c1070e06180cb0142092a0e0c3e70be506fe02183368053008c01441bd843e0a420dbc305066d04362a684e081ab0354606810c836b0c141aa413d87ae1382098c13d0261067e18583090a09034e02387ff01a5062e2b4853a831315c429e418183021762058c26909ee09c204bc04b0585022e04b80b080a3017c0454047808e01420c1c04b0305061e03181be821b0184086406980be01a206ac04901a90616032838680d7017c03540118c9a00420c0c64d0b9503fe32e80fe82bb1814301414d8c0a17b20a3c6350c6504f631a86268277191431b41398c8a184a088c6650221043e2fe810e8217197c08541318c9613ba088c64709dd043e31e84be80231604008410b8afa004207fc579002100a604380470051034e04c804901a503f601e85aa81b314fc5e840d7807e090a068c53f0acd023e29f85628113150c14e40858a7e1582041c53f0ac901f62a0843480f7150421b40778a8210e2036c5410865019e2a182a280af150c14d404f8a8210ea002c37d0009013628d8bb6800300044b8402d800225b2014cc5b00a1008603080970215003628e853880170be42a682f0800b000c09380030b42000c27884fd18ee000c0908065025e002c00681a70009003e1eb83ac800b094c00281b50016000c2a182e7025e048410182b1000215044ad8b8312c22364458828f05c217fc33085e9189609d436c8455107100160058003025e04840328005001b07740ef8bf103a2069c000895912b62e0c4ae8953013200b40408069021a166c32e85ba800b000c09081a70002257c4b081f7096a00144bb400b8006098400081a712ad000e0268a5100160474001400b809a2934001800b009a0084032810909fa13c4092826d036a15142a482f3030e0e0c00687fb0332034400780d1147a279c024808d05be301c5f1400f80ca04944d289ad00f60b7c007400d8006042427e84f1024a013413681b50a8a002c2a482f3030e0e0c0328543001a015c1098029009e28f403389e717fe150c04682df17c601f442185a9037219344cd85b500ed019e6418002809f04944d289ad011a3292026c003023a000c005804d000225b40cf8a1b034a28240a48a5f042604944db804904ae060c2e6865d0bba13f42788273148604240da85490a8a150c17b89ef011a0b7c4218209037207445f88a30809b01340cf81a5023a049400680650a7e00a450a89e9147e299c50181f1011a05240948a65021e0b0c249849709a203f2014c5450a920bdc092800d09fa13c4139804d00ca04240da8213030e0e0c1c2838100f600a44f089df04ae080465485d50c5a1614307809500cd00a61098125001a013c6418083011a0b7c014404f81fe013c03682df12fe2f8a036c98513fe289c0eb802d00d9))))) (q (q (q (ReplayFast.packedGroup 6 0x8b400f43d58aba0f544a0844d12951ee62958bc68db7038c05846d796562c8416f8af28da3248c22989248d271a4c36b84530da11b5636d844b0da91ebe15b82b5109d1e96097812d01611e6e1f088a681430284051850484d708d4135479988ae1952397c45b01d6109a394c509127116be2d785468d9312e4364441f884a04b420f4703860a0d42134c27f04d11bce0678ae08db32dcc12546cf856e0b82007c327001d1af622982be885f0c8420742bf8ca2193c3158b69057e10ba1e9c50707a51aee13c86988d6f0f5c5e546998aee325234bc3e308fe14e226bc12f09ad14e628685388d2b18943274693889a113c36743bf975a0efc11f418b8506062a347c1f906a91a365b6853487e30fc4282468b897624a220cc3e508961062342c32d0915199e18b84908ccb112404143498a520d24254465f8a1a197a331c663097a12e43dc466390ce198625d87ae8cbf2f342bf465d974614d22fcc5f9097a12e43fb45f9922e12ec3f145ed8bf217b2319c0ad0d8d0f0624083c088570f8c215462d8c6618b2326c1770921192e191848e874b0e944a2440186c21002323c21d0a1a0962210c11f084111a65ac8afd08d22d6a322c5070a1a142444246418c8220ec22588348c83113c22688308c7f0bd40d082f68c7b022411bc2370472007a31bc50d0a162152165c39707650a7e165829e8c6b150c11b84850a09180630084b909761fb2300c80f097a247a2f8c6010be1129e294818f0902129a319c4bb09721f9a318c32b09550dd661883748c5b246425e88048c530adc113462788a6113449a462383920a82013c0270b79188624281670919187e1f4843d0811187624281690919186e23f82a2804f009c21e83e9022e01f215fcbc502120afa2c5c58b0a65137e260820309bd18665d186548c1f08c40334027804e16f21ffc0ad07fd17f625d86f08b77130c28785568a7308743248bbc874b12ec4004359815a0f3a013c5e1087e009c2b5835885470cec25682a286b3045c16b807d09ea020a151c5350cae04ec24e4027874a009c305429b88fe130c2dd421589761f2a01dc491091a0ccc14d40278bc210fc10a83a50bc210fc27280270bc200ec2b8804d0a7213cc24583a109a217f20edc6e909761d4a01dc619074a178421f85df0076186c0ed878f09761be20edc5070a6a196c0ae8659028e193c31286510ab62efc1e780ad0c1e12ec3c187530d5a0d643b982a30e4a0adc25a81db05c1183e28385350cb6057432c81470c9e18942f78b690ca2156c5df83cf015a1bdc33586f30dd21a6c1ac86ef05461b8c10e82b70c1e175a1acc3e1089e0d6230dc6fb09761e4230cc3a50c2b1b84309c4bb0e1d00ee21f85430075055623e8b9280770ca41eb848b0a020ca41da848b092213fc279803b02a9184605686a48c1f174412d823f05c2089c09a80958992131c04a83c4840f081c5b2460d8f3612ec416460b8ed6182625d86ec8c0f080c26e46058976180e25c86ea896b087411e4313862612d2300c4b909761faa2fec57109b117ee0af85668bf312ec25c87988beb0a9411882c7011117ce25e87608be3203425e891c8bdb1e9425e88288bd712e44614439840607921e7c439079d174e10b85d28bd312e438145e7842e2f4a2f2c4f30915178e0d8820b841607b21d2c3a50bc10c1e18383908bc301541c845df87ee046403e4403976a100a2d6c44f0c610e961d28397062a16b22e9c17103c916d60f184908b5b0c1c2d6459787c615ca1d2c2a9074a10fc08b8596840f087410343a5874a056a10cc577043213821d2c5b5074a0e841cb831509150e962ef83a50b6a174a2efc5b5072e0c5418385de8b6b045c2da425f8a86097a2b1c5630a69176e22285da8bbf123c0f083b48bbb09e405842438566090a2edc32f0811175e15b82428bab0fc400f45d3872e0c542d645d18a260adc2ac457388fe14242b945cf888608562ba82148b9b0ad432a8ba7037908161028bc10ca916f61cb8055862a01520adc1cf02b616f22d7c5af0ccd161e18b848a879f14d43288bbf0ab6161a1dcc3cf0c360ee22e5c44d089e24822b1c5630ca110b61f1842c86b30ff420b835908d5171e00f823906cf0fcc28240d381a60d9a2e2c3f301d20c022e1c0ad0d45170615485430aea15422dbc3e10b6d0f4e1e985348b7b054c24645bb867612722dcc47f098612da1a6c34d095116d621f807d07ee13fc2da45b78a162f3a2dac1c5071a16cc00f45798af22d922d9c33302fa123a2d7c6530ca916b60b8848e8b5705c424845a982e212322d3c17103d9169609a869c8b47027c06445a1842e13822cfc1c5003d161e5da83fe83bb07bc0ee42a387de0a8a1aec50b0b0d07de0fb835c8b3715d42fa408b81ee022a035c02b00d5166615b8bae80a301fc028400980c201944ea80630012272208dc5410a86046c00d8397024e000a2c9c22b0b25135e2b584d68b2f01f428182a08427018403182128b270a9c02b45918a0609ba2c7c22b054e0222065c45f0195162601f80c88b0f0f8420d45858882102a28ac5150a1614444a845838a5614a41a840d381a62aa21b3caad01a7034c1b3415182a2064a2c0c03d00e115ce2b985328aff0f8c1fe457d8b22155a0c1c5cf03050f1604683c48af7051c237406b810201aa177c4ff081d07ae17781ea86cb) (ReplayFast.packedGroup 6 0x112c2988695082d02ee3138948816b02d405d801e88431104210449f8a1e127a243c527090d05e61568178885f111421744a98a4e12a21e3c52f0a290a8e28582a283bb0f1c0ee40f38a8203ca28ac5070a291cbe295872e853f0a9414f430f860a0c3c20748f991f2240c22788fe928300fc5d8459189ea16420fcc4f30a0213e40fc493f8d5a04d43a2493d817a0bb249bc2d90105245e08a804e902315bc48b437b90222d9a1bcc37b036a0de249ac32904e124ce0ff848a92630ca42d545dd831e1772210c3e708420e2a0dbc1b7095524be18b84aa924315d41ed84d88493092406241d596322b040ea8b22923f149c212449f88fe130c24f491d83da079c15481ce88eb09f413a80c4884311c42108474922f245c0414619844a192222bc457176508ce280823504661a121e6c3cd08a2186248cc2d1113111e61948490868f12fc23c80e9068d245e2b7812305e90ebe1da843f072e0eba2eac0a30ba91b6e13e86da867b07fc0bd848e83f307e41a8432582f6153c192833d04a1236e1fb83f516e51b6e293818f178e1b6c071850311b304bc21148c78c4e253a18ac3150729230e2ba8b70872715d41c9485d90ba18840ff832d0c99129615687eb04a109de11482770172093a160c22904ee0b02243c487069612923dcc22904ee1ee2184c2ad061122f6156816d03e1075e00d80170181074e0eb8abb1566074c55b488b89ea140c136487b91162bca2aec3e70bb50c961928335080e157235ec3e50d791f16586825715d1181e5d982b70cb61a340ae84c10c0e0b820bcc179017e09423ddc54b00e20eca21ac1710acd0e8e07780c50935075e1d18b1503ae2c121d1c1d903aa2c0203ac3a3086a01d23d7c22b10f5029611a80a504ce1eae278815900cd0f0e0cf83c287a3037c136435586aa128c1e882d909a10f562ac850707a91b5610b86d487a318841e847a98f521eac3de82bd0fad1ea63d487bb05661f1228ec7af0a391a6e34d86ed015a1b8245dc0eb097d22662b5889886ab22ec2518355036a0c4424540cd9052033245dc4a3117615ac26848bb8946226426840c98082032245cc0dd084d22de09688b58252029a459c6ab0ed202b4386436d86da122a457cb65174e2d8a174c57705d116b609a85ac915b075c0ea8ad2915706ac2b3819291530b54307400d8a960032450c3d70a9e153419483b50922078c09e42ef888a0cbc17782c28dbb12140b482c28dab0ab40b681e480a330ec028414f8292053c11e46938a1a312425a44398d261b5436e427f84fe1a620d9c2b316c60b840d984388fdb1fb400f48998a46118c0414089835206ac02d828a810304a4044406b887e01b2034c44d0a8d00ae015808100d212f40354897973a0f845d24895857a08941484893813e028c03e41f184ea07c2448c56f05a2020a447c44508212236276841a91172a8407a8ae08d4f0064060430787420c1a149c2250525139e3c086ab026a1d0a076c0ed00260172186c30d06a90ef639e81350d4d09762738077060e123a025c3c9077a11aa024c0490096097207cc0f911130274076488581c6041a43cc27d043621e22c6cb9d0b1a2d9a43fc50109190c2e140830a849b1fac00f80b3049921ee15382508953121c1a584a8861705d43108b81091a093c18580410166007a273c4ff09ce01da43cc13f059a002a43ac15f0ccb1234240863d89a20bea18ec31d1765144631e80a5003d10d600b839085cb0ac433242278ad6020a03fc511086a089a011c07f0045024604882e490d31404279826e8223087c08848678ad6023a12cc2250566096218ec31d0ca1217e280827284d30aac134400f888a003a2b0c53f0ac100ce019805c87370ab41cd44d789ae036242ec48b0c420cb242dc041066d136626884d888e7120423947ff889a2eba0fbc1f7154a1ffc556485981d2159242bc0e9069e109242acb5b16960d8c555485384da065c13947ed8fce1fb2131c2630a09214606d826e909f066413744f789ea13dc053484d86661932425c529031e0d32424c483064a122a423c491091a120c19b4839866a19323e9c8390fa5208e0588195091a1ca628084f304d91b4629580e3084906de2b38481031e1b440bb81b68da314a425446278c4e1b4449e451d904623921f8c52b07e1145628a8728852b06e414a449b89362a7428e8a948fa71f4c3e4c4b90f9121160e982e090870c941f5840e907712f425d88a0837b074c0de4839897a12ec46343678a4e0d9a418cb171642075455e4089825e0222416c54d09b515562a08554905320a45898ab903ae2c0a414c82903a6076455a48299562075457f47a9856e0ad43d445558fce03ca262c57f103903ce1f784c481e3010c2454007800e2b3c2aa8a96800f001c54d80f715bd001e07880f3153d000e00380028a27322c137434195fa2ab45948ae906822c32179c51305e5208e45e82b31111203e09680a6901b2c1c5928aa315ee0d04571480595f62d0416f8b268fff0d6c55347fb872201da3fbc3dd09c11f8e29487e70a091ebe3d787e2874f0e9c20247ed8a560d9a125c48d0a02092a3f5c22d045e007a3f3c2330fcd1b5e01e8c78819b2bac36b8b17019a2caa3f3c235003d1a36283868c851b2c7c5a1828d15dd15f6283857c8fc7225415e885c8da3113c49845cb8b961b422aec47704a2)) (q (ReplayFast.packedGroup 6 0x2a7a14cc52b10ad099e0a280c51166139c56741038aee254a00bc62104fa005c424883907da02d43f3801f01b6040c05341c7895a1e32081c11d0205005e0758035002e1d8c3c684b9095a244200bc0eb006a099c13e81c70ea20a6400b8483091616a41b8830500f22ccc5988abd092a0e7c2be88e7089e23a214cc75106a22cc424a84d11675099e13e81c704ce120c245830516620d7c1ee8b3684cf0d44598835b06c62cb45508059066d071e178827d01c61b440c881c7060a122a0f3c2290615071e17881bf0e520ac41e98449069e0c020dfc48b037e12320cec09d018200fc066c491091a0cd40ff403581d6071c1be8621109a18f40a28211006a11d41d0805d01ca001a01ac0eb0c42213410881c70c7a051414c809d019a0e8401a8384819b18844268211013a04942488959014a099c1d08c05070a00c40ce81e701990a660e380eb06fa18f40a2829902ea03141d0803509350e8635284ad0d550a660e380eb0c7a051442682990922123438184ff0e520e84125854f025e049c02e807d10f610e442a86a48743123439481c70a0213fc01d837d018a049c053438f8d3612ec443438595422b5c07b8af286fb0cbc1c285da853303ac310884d071e03a4108c01f03fe0776191848a80771244191803a838f12a419183330fce188413e801f01b60a640e381050206066408e8591014d071e21284a3053205c425483330646188400f80db04fa1f9c18580eb0e060c5c05485890b460f540d18199186202c415881c709c213742a584c1025e0ec403e837d074e1a3447e890311ee0ee448341c789520ccc1918621003e036c13e829907aa066405881a309461f9c18585a30b1202a40b8842502be03ac38183c70742084409782d3038e13441db8b4b16a62c2c5938b1d03ba2d721eac4a906660c8c310801f01b609f4075810707aa15962b285b789a213722b2c12110450f5614c8425094609f425483330646188400f80db020e03ac38187e70616168c2c480a902be0f1c1d0812304220f542e7875687ab0f1c42a83b78ac6190214cc4a906660c8c310801f01b609f421280eb091a13cc39483e50c9a067414c812102050a661588703062e128c054829909c213742a584c1025e224c1d3868d11fa16dc47b43a78a5e12b42b283a7128624e4225894c874f0f541d385ca85330ac41d5829903ce20a41db84ad0dd10ede401880b0fea0edc3fe464d8242041a2e7cbb30ca2156c18b83cb0742084423284050b96215432e874e89531244245850109e6193413e81ff07ca036c0cc8107024209b2251c849065e254424584850169109607580e3071f06442458323066618841a784248323120c32140eb8a5212ac2b38481008603ac1c78849069a06440cc800108150e3e0db84a901d712ac2b380430902128c36d80eb10920f9c2aa838f0fc615143fb805d031e0012251c4ab0ace010c19187e70db6128c021848102ce0fc2254c4ab09020c8c42540eb866e0bc425480eb090d128e01a8000876b149416c845d010506f65d9865b02ba19442fb82b508ae06f45d0437587ce22ea138c54312a906d61ed8ba9036a09c2130c4d104c10c3618683750769104615282c70d75050e13c821b0286002a205c3ed0fc50cc618b8b9c838b07140f240b7817e02da190c4450662102c204832101690cc622283eb07da02d4198841084c315d413040eb894603ac48f447b8b9e048c23d46c989ba03840d545139282103a229c6c90d9502de05b801e87cb08d442842bf88a60f9415f8b668693063c29482290a2509de0c7834882e705cc13b44df8ba2137c36748fb813e030a13fc90f09761f82134c27f024209a213fc2ab04fd11ee2ba83d9088611ea226c8f9089a114c47d407f819e01fa4adc231025a04a43d5c7ab04e525663c981ac86f71d3c1bd874c873708ac140839a811f12ec48740858a4a023c097808487f301e41fc8039081d037611c80dd0579055e1408156908b0acc4228b6292af0c5c30f425795e2095c56f4955854e230a4a9c21b0fed2546197888e906f150c31a85c6906715c41a2421f85b222620aac21f177e32340aa8648899b04bc26682da853330140ac829903d91fb61f98123084519063208833106d1e4e01b805c8acb2d2c5ab835f16b513ee3c9877d08a61dd2212c52b084a159427d850307e30fc43f6491d8a8214141fac3f707ea007a2c4c0a30b110af608c83f7014d05be0b782bd0e6920ce41f8453106522b6226844b11f916065b28b6b0ba1098e4568aae810f1f9c13140478246020a012c025010e03dc02343ad88860f641d6417d82fa187419643ad876216041d64885865e16aa2ffc5db09fe0b0a098c3e5089604c22e4c2170a9a05c448e458780b62212236c2b511c50b9631785ff026a0b945d6416188fa161a07fc0ff0b920582172c2e508d9253e23e848e929705c44a4c217123b124430e84e101fa247245dc45b1175238e17188e30ca905f60be848a928f03a40534643869e15920bec1ff02fa12420b7c2bd0c85058e0b1816f003d0af64a382bd0e8d03265cd80c8857b0af438a429385660a4a4a3c2b505661c9a467c8cf0986234228ac3170b55032e1f7845f0a2a032a49fc55905c2130410184da91ff24fc3c141ef8d4a1cdc09a874e829707bc0a5469596fe159228ac523024a108a20bc50b07ca) (q (ReplayFast.packedGroup 6 0x23aa0ddc4330c8d00b65b2865b02ba193c2f7850d056622bc121825905c206ec0168137171d079e14580310361071e2ba845b084106fe1ee8bc8837310d4075419d905e081c43841018f6212ec43740df81be081c2f640eb8ace057c001817501be03ac103870e81d712ec10386e081bf1c9425d86e280f30adc2c0807907a503360dc88ae80f313245b2865b02ba16041e485d7188e1b3a01bc50d043a119a001c00300f200dc19585250ad608cc24882d910a604b40414037800600dc063c1710ad6252201bc079006e033400185250a7e20e442486210fce007c1f681990a0a037c244840d033a031a06fc621039215ac292849101be22dc49b40df880e027c2b088a9055d031e16c885280f3000c03c827502ea1494114824f03ce2e0402080b78186027407540798006037c00182d9000604042b58525010607bc00180cd020202dc0cc8171172e06fc03c856b03421fda03cc0030ad6149404181bf02ee05c429f80c703de051403c81c683df08cc0968852838f0e8456b83850d36068c41840c7818e028404e8728837f059c0bb852504220b6411a80e510a5066613c815b859e10dc10d81230015041e10581aa8203000c16c8003091a140427f810710ba0404072885d0ad6149445a80828203041c42e8479000612342928501015204040ad8199036f17242e941998bda0f3c2fc4107800615ac2928083020e04b4001848d033214042b5852504e6066c3fb41998ad61494041812d0e51041e001856b0a4a020c246850109fe18844268211116e0314066c003019a037e2b683b4819b09f400180df019a05dc0b3852504660cb406d80eb85b209b2066c0cd0005037e001827d0a4a03340bb80df03fe036c1f287290332193206fc0cd02ee18842b5827d0a4a03ac10880df05b21e9404140eb846a099a06fc1950fed033613e8525091a140416c83d0816f135c00140b58902146c182834c810b15ac04240a587e60a62039c45f041100de0ba85ff03dd00ce195805b05760dda00bc17503e100162418485016d000e00b80030b360f6c11980050aea1362002c85d0a52159c0c781a101d5000e00b85750006168401b80170882001400183d900e6085c2e485a6800700dc00b80030aea136442480de800b004c19a80a50199000e00b803707b207bc0db8849020e20e431083ed01be007c2c2857503920f641c880b50066027c00184d105a6136c1578195000a0e4a001c0030c1e0abc1c941b78c42212441c801f0fce0fb4083848d09f213cc1c982af05a604042c241438c0a050648d84bd1011040604e809f0f55037e24083751095032648484bb0fb90296424848b09fe13e42798512806f005c2ba894b002e029413080370aea2f4c0bb81ef032a068c0d081410916032406f810101620e8409083a28283140427981ff01d7039413740378922005c0528261108e00dc24681ef01920c5c0a0827d01d618020a0c0df0e520404090849b0741037e08f80df070a0e82083c2cd0285029629484ab0902063c0db8323014a0d32080c141020103ae1808bb2814b159c2ba80a509c2078c2558043090206fc2aa820d0759029624083d905e206fc1a5872e802f029400b885d002618841f6832b01d6036c5c0819d081903ae05280170466217400d86310656004c31083ed053a13cc248885311b20a3a052c01701d60294082c5ab042e17240b8820f03d9029600b885d002603ac03c8249020a05140e3823304a609dc0528b8104ea05d424681f1049e0d0c27f854d0a9e027404f826d04ba04bc26c8373004721ec21c8022814b041413b81c7078e005c42e80eb0466041c29a865106aa0c6c42e801b091612441bb84f3014a0694095826a86ab0f1c29a865100360a3c18dc31705290a3e2488377034a0a3a083c3c7020e0c5c29a83018ca20a561c7835a820f041c248428f891612441bb84f3109d09de00b81c710ba08cc29580e904ee2e0413a817505fa09bc24681f1025e1a5414783550b8909de00b885d07e603a408280eb049208cc06280a7021209dc15e8601176617b431685f90ca20f3c31580ad08561aa213bc1090c022ecc2f685f90ca20f3c2fb869b110e02b42e182950d41041e0af836f0c01041600b805b04fa041410b81710361008e5628aab15ce008c5764105802e217406d827d00b6071c0828565020d041600b885d038e09dc13e805b01d6036c00d83cb06ee04140838317015204cc1ad862f08de18b213bc0db04fa14ac3f6858684932174119827904361994166869910f2002c124811f023a222c05341c7802e2174009862101d608cc25585290ace12040c784a7086a09dc18b891d060213bc28d84c106da0c6c1e083df038e1802196c32d12650dbe1b785ed0bf2115c056883b0d610dc63008bb30cb215ec316436f8a0e158c2f6435b8ab610142fc43378afe10145ce80a9057a1dba18dc545000a1382180c36f0332146a133c0db04de066400080a10209071e5d9857d0ca20c6c2e540eb86520e1c1eb84830b5600d64268071075d005e075803503de005c0e3875683df188413a822902ea2e04246824f090602dc42d4017802e03ac01a81030c42099c180884910720fb400f82990e9e07bc3a6844f06f50c06352874b06b21c02133c01701d600d408181450c4212b4133884910720fb400f829906a2139c57c805d06c6) (ReplayFast.packedGroup 6 0xde01b80bf02fe022c5b286510ab6033c22983d70c0e1b34076c56b0279033e1988b808117033c0bf823b006e0d5c0078b3915d2049409580f9023e05ac04581a7165100de38a852f001e00dc2398190806f02fc08380ed119200dc0a081e681db02fc31b800f0a62041c32786250cae04ec07686c10d8a1afc1f080f788fe15cc19d84a104aa0d72076c00f020e033c0868ae901f203b408f8adb155a03dc57e410d821a03b43794107820e1c5201bc6c3006e206a086c6f31112047c1c241078c6e003c29886510ab602fc2978b3905162e0418b80df020e2ba40f380cf173a1b02083c175091a14045c0823b06ae049407c811f011609441b981a7021902fe05f832b0a5e003c0d18107035e05140d8820a835f02fc0d1800f065616ac10081af043312ec37341af8a5e041c0a2832b17021244145815f15ea081c0d7420b95ea2e041454201801e02fc29781a3020e051447f8af5051605d407541078656041c24881a51671079e25d87cc83b71c3c37b82070af2057c05482ef0be502fe00780bf0a5e06461458b38817f076c0ba8005017e198a068c4b90cc102fe0d180fb03b605d4002819103de003c298864f0c4a195c09c80bf0e821d0c39e86a30e7210640f38368817f06440a280d102ea076c0d180fb001e14c405f848d15fa07e45a6833b077a1dc20c8c175000a076c0c881ee81a3003c06881dd828a0772068c175000a076c06881ee800b0014161419183b603440c88604817f05d432885f70dea0d9439882a70f5e11dc05f81e983fe1232068c1a301f6003c29880d10c9d055641d87c2800b001417740d18c4a17bc3a286ad0f121dcc067833b083a106c0aa844909d20ac415b82a30f22130406841e792ae1cfa0f2c33b082d077647f8afc81a315b406841db834614bc10b85c902e207b40a081e6836306c438a4179855a11dc19e848f0a0205e20e1c2d312b507061ec8b868377120c0ee41b987d610ba0dac5430b8d06c639081350d3d06be2d2870a835712e440b41a388e605fe297828b001e2ce20b5cafd05be2d0a045caef15b62bf40458aac82ab033c446843a82870a043f5814280431154010842a8287093400c86d8822b15340f2411389861602083c37707d60e2a075c32b0921039e096812b010500b610b843502e216ac2e9802d16c208641b981aa805b02245b081e4801f003c06f802c819b085c15680cd0da9037e4988104819b2d840b6810680f7045c066807b0a060202066c11700ed016e268882c809f05f4156817b028602cc128400f81d600b4027832b1702003c06f404f819a15ac075802d009e0f6c0d7859b10ba06d4009845d08e20de4100854f0346069c090811f023a070c27b8082809f0334016856b027a217400d83910c42072400180eb022a013c089805b088e158415781751702123418b84ff09e6039c07d80030a6a19442fc87d30c5a156c0d4857f077a21cc12188a681cf039c2318422822b0334016811510ba18840e4811384720b5c0898066822b00b4066856b027a013c29f885d003606c41c882af0aa2111c02dc3f708c2245a027c0cd005a15ac09e804f053e139408b8446809f00b4066856b027a000c075891901f6016c02785350ca217e42f68295079e0d641fd81550d41013e2b5813d0a7e050c174804f088e118444884f3091a122c0bf816b048e0c7c19683910229013e2b5813d05a214fc0a182ab05d22e44162881105ea111c0bf80c309ea047400d804e827b0f5c23c8329070e04f40f18483075d06be1ed845903d20484100415185ae226207dc50901f5050e280822d045e1a1202dc0eb005a000c02d40cd805a03ac49080cc81bf12440af800301bd003e1eb81c1088a0c9c186800e826708e40dc40cd805a033401a8600819b054409980cd000603ac322802d0a6a193c3e9814316d221743108239035e17b40dcc2a702ea188c04f87ae835f000c0ed82b70ba2125c0dd4133819a0a942bb81b904360b2417b813307120dc2066c1510c0205440d7800301d6191429a864f0fa617bc066820b0b02130c24b82590e65082e00181db8e3212e439241b1845e0c2a0a8c02d006b0f5c42e8329003600d202dc05b050a05420d7c0eb0c79054610d81b102a206ba027c5770722013c091838283731adc01641a98ab62e742fc411591b60454407804e805b00b410581b90352076a105c1b9005a09240d4c00302830ab436a816d042e2d840f681ab03520a0401840fb8a16143443b402d805a097407d81ef06fa00b2066c20b028212e43f488c5019a227a07dc02d01f609764428104832315d41ec832f067e16d45c340fb805a06e425688390c420fb40a185db005b00b43a5825d005a06e4001852f0ea2142410b861d0b5217242d581710a02174c18b81ed16c203f401e81a903562f244238211051603ec0e78191179a0cda016c25d005a08262ba894a805b12b40dc870d037212b43b481b904ba12b400187230a1a00b45de82a90c3a156c2d482170b5605c42e98501062e07b45b0853b0afe101401e81a903561aac3bc80a9108e084407d82bc805b000c256872303a21cc43c08789005a08243a1425d83b6092625681b90dea12ec3c4420f90c212ec3d6420d91be12ec3e8420b910612ec3db42098c42086c2bc82071166057c1428193035107be0f787d909721f7a0f7c4bb097a)))) (q (q (ReplayFast.packedGroup 6 0x74420980ef00931434299864f0bde19440b780490ce619c403c8734809317dc28682250526012412d809b07c60352046c04f012901ae07b80bf006600dc03580930196003c08484bb011a1b82084c4d70976025c07fc6f50dc21a5c3784097887e025a065c55d0c11025e039845f004d01ae01b803301ee150c28680bf001e14cc3278b690b920e6c46180ff00d6031c046883f0ba2130c41e85270956159c2408323066605a40da406b801e00dc01980f7017e03fc1cd850d0a66193c5b480c7011a1c4415b85990ffe1124384802707de01aa046c50d0a6619445df86931756057c054856701961a4c10e850d0a66196c0ae864f0bde2da415b86cf11c617445cf8113011a132426381490cf6025a065c15f0ace08743c6857307c6032c3bf40ff873602562ae841301de031c28685330cb6057432785ef16d219445df86770e0a1db45d582b70d9e238c2e8809505e5032e06e803a817f003c2868037006603dc05f8109026604f410a85330ca212ec2fb87bd044a050426b80cb01fd050625d87bd0f521f5c5b784b1052104f601b8093017d04ce01b80f7017e172408b80b901660cf41918142822f05ec12881170a02192a098c0a9017202cc0aa8404822f05ec12884a50a0216ca065c43f01950426222893c817f02fc10c40ff801e12ec10685970f9d02fe1048037006603dc2ae850d001e03fc06387470a6619443278bbf0ab618ac5b480bf022e151c2248131092612ac0848317098904c6498884d0b5616a4191834f09fe13cc45c81fe822f130c2578109103e10b440e40bf9196233405f806881ff00cc2e480f7087e1584007850d0a6619443278bbf0bee2da43a380ff022e05bc2ac41178962130c44a8109102503fe21f83ef022e03fc2a341178982130c08488210a4e12ac2408487066620da084c4b502be159c3a140bf9032235405f88ce81ff112407dc02700d903de0828604805b172401640bd817a03ea019c03301d7013c01b409382ea055a024c50d115e12cc30c403381d600dc084803302820124286800f0a6619442ad84bb0c1a1e7407b892f17390126286800f0a6619442ad869302be124418b84bb02661bb2019c10901d600cc0078049012610d42d485ab02e2252c2e4821708fa15ac0f6837f01fa2d5430384af104e210415188348127050401b40498a1a14cc3288bbf0d262eac017815f08f2159c28685330c9e17bc10e804903a219445df85a90b56172410b81b708fa07e40f68b61007614e45a6837f161a024c1818b55029e019407f4109821204142f6410981d6143400785330ca21a4c0af84bb09721244082831703521f9207bc50d001e14cc32786250cae04ec25d860d0f4603dc3cb40eb806e03ac084832f0382223c0838bdc81d703ac019800f02120cbc25584450a1a14cc3278b690e161c1c386862908fe1c442b5856111421c0425d82a30dc212c412f88af0dfd04262f480eb8a1a003c2998651177e1a4c5d5815f015203ac2c284ff091903ae007869302be14342998651177e2eac05482ef09721d6428684b9001e1a4c0af856701d614cc3288bbf175602a4177821d02121d243ae875f0eb611fc09841098a1a00cc007869302be14cc3288bbf175602a4177843d1086022c08481170a1a14cc32885f7052612e43964117887a045c04541078dba0c82027c30b02ea21fa019c04f0066143400785310cae193c09d8625020e04f40f384bb0f961f1c2c680f7062e12ac1064155862e0cf209ec16b006503ee192817b02f20c2442183350fd5013e0198037009e050407d40338066003c09e850d0a62193c3128657027619442ad81551036205440c8b9d01ee0c5c255882082ab1434298864f0c4a195c09d8651177e12d40af85670e6e1cf439d80f70e8504f609e84b9102e12ec19785ab0f2904f6007850d0a6219445df8bab096a02a40af82ef09721ce2019c037001e00cc09e814187ae24d209ec50d0a6219440d5850d043a17ac09e873c806718c4019401d803a085c0b182a9038904f62ad83e1173a0584324408b87d21fea01bc037027a1c9201bc00f0a1a04f4298865b02ba193c2f78b690ca2156c2fb8037082605fc0c881410346069c5c08317011606bc1ad81550bf208941598293048615fc04cc09904b5022e0ba848d090618845c082710116216c3d741af8aea110c1ec84df03f61e420d3c17f027a05040c8800f0a1a14c432d815d11fe051412182e305621ccc2c9858f02b2049412b41a3827a003c01b81c703b906460bf800f0a1a04f42988651177e1c3c5d581db110105fe0bf816b88e603e20a0c745027b05fc0ba848d08e603e401b8483097612e437580cf069e13cc27f841e820f11cc07c8175000a03ee25d87c881f3037c0a040bf8bf612d201bc0370ee605fc0ba8037017e1dac333858c806f02fc01b810702fe11cc07c800f01f614c4328855b17020c5c3818b4d041e04f425d8b9d0f6504f6435833b10d903de1f0850d01ed041e0838b650ca2156c0bf80f917020c5c25d8133973a1bba086c6110e01041e0bf8473017e00dc00780f917021c0c5a684bb0fb61fbc19d87f481f305fc2398141006f05fc01b80cf82ea11e201bc037019e12e443240cf801e05fc23980f901f614c4328855b019d03e601b80bf0e3500de0bf803701be05d423c84bb09721f92045c13310b9) (ReplayFast.packedGroup 6 0x29c493847f098616ec05a849d08920ac419c84fd01a6171405940d38d161fcc49185cb053604640be88f0814f000c32a82310d161fcc15485430a52159c2558481078205a41e1804307ee248c35e8924805b029c06988cd125224ac001802d125a173425880d4805b021406988cd1256130406a892d125212e448a84d7124e03b4478802d043e248a06ac2b50169034e2bb868b12961fca053c0051055007e09480a7003d034624083668147031406080a3081100ae2ca859d0055033e086874a814f13fc28080a681570d5c1a94097812e02aa00ac0150d4d033625380108197087415b83be818702b41728bbf0ab608fc27683fe817b14cc32a80bc817f244c46082b5113902f6284890c8163242c48984c3121d025609084f0807702541a84039807600e405840bb88f200ca02dc27902b6016a05cc2ef006502d60018b6e8117230446988dd11c2235c04588e481131f9c00f83f1023608d4044405b859a016a059c621109a0842052c5290956063c05a40438916123402183f0813b0c8c19987e6812f2abc13181d915a902560eb830e812718cc412407d83ae06e202dc21b00fa016c34c408d86260e52045c50f0676113c44b401d803a007a044c3f3128d01f6005811f0bb901e6327865b16d2057449f4073887a022a00dc01b014901c61f388d880af00140444033820a00cc028c4bb0be5013e13e8b38808b05640224041891a13e42a840338c061bda011c0510301005e0ff891c80270f8c3cd4005800a0a9c1158013117a015c0f84013802e025a002c013000a005c1a48096802f135c0024013800a09d404b826901b215ac26784cc800b00145dc80050316025a002c033000a008c04b822904ea01cc0ba8017091a213404985490906121405980130185008e0ba8033012e07c4020800500e609d445e8269019e12345c0884d04c201c402784ff0a9e094c06188fb0f26051404e802300fa1ca2020c033012e09d4049400580e605d400240338066013c0398041170100ce027803300e605d4067884d012900ce0ba807910fe00ca03cc073019e148c2468b8109fe2df420f403380e6033c24681f9011a0a040678005109a09d42b5848d09e6039c5c08793090a22ac27f853f01721d540f480d3014e00cc122818680e702ec05e8073177201e205ec18b00f302ec04685f102da0ab403c40bb817609d406640bb850602342f840b9824e04a404140b381661ee40c680b8816f2f74165404182ea09d417380410452149400280b68157098c568405782ca015a046c08d0156000c59c40b98a5608a40b982c101c604bc1f885d5003e0c44213402388ca008a03ec127025e01f2009c013014603a414c8347025e0bf2058c071007502ae13482750021025e0b58073050609a400885f104d201cc14180ab02ea004428e848d090611cc24882db0502033c1a7827f16862cf404b836301c22a8a055c47301f208ac153862100af072402b409b921e23b41c0890080af015c09382a0812705d42468501049d01ce1348093054e0b6c04d8072812b188402e80948137153429e4099802217c204bcb3d167e0d7c5a140318062034a04ac1930359024e0ba824a811b09a40084073802201ca03cc2170bc501ce28e8b2a80d70d3c0fb40598c4e231c05d844b1275012e322853280532ab45748afd158e03d4014404996861f141a04045824a02c201dc445076500de57e8aad01ea2ba2019c3a903e500be22688f9115a241a016c50b0c3500862928226802300bc392802f09761b8c1048037009e00bc3908049005e1bf4007802f006600ec02285c90a6e193c5b486510ab62efc297871b079e19b433780af015600b438b804b07fa0c5c18c84ab0e4611fc2b98221002216fc2ec8617004214240884021801e14dc32b813b0ca218e4315855b03a21c4c02c871f004205443934059873210a404b8727079a130c24f818516de07f45ea85b880970f7c27683e3047a1c7c0af843f0ace15843918727098616ec5b7844901f605ba022c03b005e003c0228049897600bc37140458e3a14dc328855b0e3614545ce403b86fa00ce017810501a100be0758033001e1c3c01d87450e6614342998651177e12d432d815d0bee2114017403b806e00cc022870f0a1a003c299821d178602a43288bbf096a057c2ad86f7097a1d84177876b00b21dec024803b01ba1dca022c0330a1a00dc0078105008a0ab40bd80bd022e0e6c05480b301720cf418b804b0a66194432d85f70ab605740d984051149012e05e800f11a215a40984045820a0744019800f0e1e01ac0228443005e1704399402f8a1a14cc32d815d0ca217dc349821d178600bc1598b6302960b82022c50d0066003c03585330c9e17bc328855b0bee1c3c349815f043a2f0c01b8105020e1dac022873305660a4c121804900b20262022c033006e041438781070ed61e0c10e800f0a1a01ac5e180ab0cfe14cc32d815d0cb2051c32785ef16d219442ad80a90d26057c077804900b21dcc3bd80450f22174436782f30bae07d402583c480d700cc3a2404987c201245ce405987c6197c024c539062e253a022c52307de10fc06e80730c6a0e3400f806f066601640224033806e013c05f800f006e00cc07b855d00d601e425d86ed082603bc157804909ae158421f80fe80f300dc07b80bf001e01ac019808d018e)) (q (ReplayFast.packedGroup 6 0x5c0f6802101fa11a4007808b00b22012013c50100520aa406380e1020a005c3bb87850f0e0afc3b840158a02120427984ff004e00a42a1861d018e1a3c01c854b0ae201b426882d301a6064c00a40398902179c014c56b0b521404279802905ae020a014c2a901010096001804a8043047404a401f8ad6252c00880138ad6147c29282d9004204b400988230336217c35c401385b20084096812908c200940cc86210a4a15ac0e58005018e087c01c80a5005213843fb81bb109a1f9c429826d0922123413e83170dae007c41480a900261abc3ea88070f4e030c3fc4013801e00fc1468013080100e601281990052031c292823310ba039416c802110a6118423c806680530df4019400b818e040a000c0010656031c19781028003187c16885bd000200e44a840018bca15ac063804705f62f2c26a83dd0052002c248848b176e0004053403f8ece1fbc3fa87db03ca1fc2001c0030a6d00ee0c180098012042a01bc00900a500c600485b0805f12ec43e402b8aa614643bf402981da0b442b7854f088e0bdc14e84f3008d009616a85250386008200dc02b004900060b88001050a026200ac05909321e2a000c1a5048e075c06b81df007e031c00080c506fa00541f6848b0c3e028c2a5854f0036120427983770846048c038819704e618fc018401b862a120427981a500d6190c352801b008200dc0078754803700bc2328b5b16a6003c04d4001834a000412380c5080e122400a80c7007e030404f81df03ae02a4050801b065612241978171034a0fb41fc81a1032e012429085250ad6158401d803109b60bac16e855f0052003c35787750f161d5419d805d051201f2024c3ed00aa1394018814504a6021c2c180490bc2000c03b808900b2119442a405587da01cc02a840b020600c202ac465007614b41298279010e0514024880d001e13ec42a80be80370cac1978527003600c40f581be805b114426585ae801319fc047800f001218ec3298536801301d4042867b0012023c02a82dd002214a4007806500be018c2b380610a8608c4016808d16362b0c0f08b9680c3023c007806500c62ffc2f08b1a805b1504240807b0956159c047805505ba0044294800f00ca018c118819f123a0e440a98b1a8013023c02a82dd002201d4042867b00c20194031809308fa138c27484eb005a19445df85f70c56159c004815f00f606ec21887e3052e08f404b801711b61a1a04bc0050d11024e03a80850cf6019403184b70982023c02a82dd0199021603280630b721a0a03ac08f00aa0b74008800500ea19442fb863909ae19ec05582d50126025c26080848157135c33d80750ca218e4047805505ba004443384c10cfe025e0328063012d01d6047800f0a6d015633a857700ca017c031894b1796188402a81c9156e01d458d4055801e023a011c0550045025e23f84b681271c3c1098690811f024c047866a81270384340400982360022047c4bb0cfd0226003882480cf15ac002853f088e019a03ec33b01562b944448ad880bb2a6c5558415154d0106090804680630014145402d800614ca00cc005001e00c45df84bb003203c434e86b1191a08140af80a901721a6a00cc0050066005c01884bb0ab6006401680410d661a6c22a4041802e111403e8951065e02da00cc2a90066085c0b885ab01be159c0f683230d4a0d3c07e80188063141c5de402d89761ad2011c0d5072100661ab8030801b0034176400781de001c5dc802d0082006421a81710552085c0f683ab0b6d006618b8041065e0ccc191827f0462150c0638411002e0354059875700ba006406880a480331d5c00c80e901b6008a02ec0eb0c9e2da4328855b177e000c054847508062cd447888f301ce23ba00cc003017a193c5b480c9018e14243ab801909861d4a00cc0190aae11240178b8b011100b60168041820a07ba016c0ef000e08c424584810906124442680d50b5600b40d0819503c621a41d981250a9e2e62016c7bb17a5008e11d874d0046000c05e8659028e19442ad86a50a2e00b445f813505f1008e4828913118223d436380930b59001e5dc80f1000e12ac248815f0082008c3f04041801e02f43288bbf191a226c25d87be800f001c0af80f10eae1ba4011800f0f3212ec44d40239772023a003c621177203c40e680c70476159c33282af03de0e64426832f0eae03d410180f707560ea402084d3000e09f437481d303aa000c0584007819e03140a286c900ba2b5c5578097152e0994003802281ef159c2db40f58ea21cdc3aa872b0a1e0ad4007858a81e318840e781b681df083c07080e30022218a05ac13f016903ae001865481cf12bc03440e38aee252a070c1711065037630987a081b30e6401940d5802e0e5a069c2c905a6004204cc27d0131031e23d803280f703c4246406f800a0e3a033c2af0aa1005e21f80170bbe02ca00bc06f002e059c0e481bb002e05dc11b80b30232019a00bc06f087e1234426850109e612140e480170232177c033c12f00cd01be21f82a900f60aa421f85410aa2085c063838d02c60aa40f6811500de167a063c0c7055208e404040c7818e10fc154807a818f001401340b584360b440054091826e024423740a789fe1224207402d805a24b434580c70fe500b601688a30d161fcc494892b0006141c32a86570c9e12e409d8b69122a) (q (ReplayFast.packedGroup 5 0xc25d8005002e000437c40038f1e0006019837d0052000400a8253000e057c1034001801e005400680030ca22efc2ad860b0002057c0058009062e08f427683fc8017000c3288bbf0002057c00a8005071e0902004c00d000619445df80150002057c64681770036031c305827d047a09041108223015e002c59784ab0a0e196c0ae8659028e00840118b35073a0bfc00884bb00a21e0c33e87890e8a1eec004802d00f2024400940118a0e195c09d86f70dea1bac33486e7093e1eec01d82b900f1002e002801080031244305801b000619442ad8015062e14ec18e8001009e00643694001806602ec30583170016000404e83330ace03cc5be885903fd006e00f801b09761bea00dc01f002a182c1ac804f0dbd003637184bd001a1c62003c0bb000d005601480050c29004e15c80308023038c010838f077617d4163827b0089003601a800680170d842bf4007803e001c240863d0021001e063800b000e003c29b864f16d2195c09c86510ab60044002801700f61234245816717960bec0af831707962fe4260836b0026003400083cb001e14dc32c814708d611242378307062e005410385ed07ea0ea40364015801e14dc328855b00220404202838f00360a1455f40138a6e19445df80dd096a1c82006c01f0afe1d9c034819c801700441be800a8003031c0028709002a2ee400a802b004a000400a877f0eee1c7c354821d056e032c03f80a9002600343b740258312005600a800180021cfa00ac777004a001401380150bfa1dea013c8b1097603c43e04025800a1c24012815f0efa32340a6865b0002000c0084025804a00144a284bb002e2002012c0d9006611e42b3800f003e001c012877f079a196c15a846d037a1a340ae86790ef20b8409b84c303ea043c01b400180b60002009c0ad0ec90006000828701c60e92000c0010026038c007803d005e1ed2009c00501c6184c3cf4007803a00a40138253000a004c01c84bb000e1e5a01cc0070e1d009e01c800f004e004413480ef0dd212ec387803d90ea1a4a01cc27f0053001400b401f8002007a013c0010021008639984bb0dc900060008285016900060008021000a03140078ada80430004071806e800315bc4a58000803b00742b88345034214f200ec57109b6013428c84d0802f03c400ac0170552020400a40178a0216a200ac015002e187411885430086120c27f82a90b56085c0b881ed007a007407484be802f005430e80e3086a03842d581b7042e16a40b88b6109fe13cc2418057055207b41a7803d084e04ac28840158b52037c2808015090200a401382a901c6031c07085ab020a085c0b8831706fa) (ReplayFast.packedGroup 0 0x3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21631 : (runProg 6 (evenMask 217) (s21631,get4 s21631 0) p21631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h114 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s21631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5290,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1149 7),(R Z6364 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2160 u44 44) u58 58),Z3616⟩,⟨⟨(R u7 Z336 7),(R Z5490 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1434 84),(R Z6668 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 (R u114 Z2535 114) 121),(R (R Z4115 u14 14) u78 78)⟩,⟨⟨Z593,Z5685,Z593,Z593⟩,⟨(R u1 Z1672 1),(R Z7510 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2962 121),(R (R Z4940 u14 14) u78 78)⟩,⟨⟨Z917,Z6052,Z917,Z917⟩,Z1879,Z3321,(R (R Z5037 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,Z5347,Z35,Z35⟩,⟨(R u57 Z1244 57),Z6440,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2237 u108 108),Z3713⟩,⟨⟨(R u65 Z421 65),(R Z5538 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1498,Z1498⟩,Z2637,(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5753,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1743,(R (R (R Z7693 u28 28) u44 44) u108 108),Z1743,Z1743⟩,(R u121 Z3055 121),(R (R Z4959 u14 14) u78 78)⟩,⟨⟨(R u84 Z1007 84),Z6152,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1951,Z3376,Z5201⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5411,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6508,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2386 126),Z3821⟩,⟨⟨(R Z487 u78 78),Z5596,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1574 u15 15),(R Z7000 u28 28),(R Z1574 u15 15),(R Z1574 u15 15)⟩,Z2825,Z4828⟩,⟨⟨(R u79 Z791 79),Z5830,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1789,(R (R Z7791 u44 44) u108 108),Z1789,Z1789⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4984 u14 14) u78 78)⟩,⟨⟨Z1047,Z6232,Z1047,Z1047⟩,(R u7 Z1992 7),Z3469,Z5227⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5450 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1373,Z6584,Z1373,Z1373⟩,(R u79 Z2443 79),Z3875⟩,⟨⟨(R u79 Z526 79),Z5645,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z4921 u14 14) u78 78)⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5984,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z1825,Z3258,(R (R (R Z5008 u14 14) u78 78) u117 117)⟩,⟨⟨Z1108,Z6300,Z1108,Z1108⟩,(R u57 Z2086 57),Z3547,Z5256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5303 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1203 u20 20),Z6380,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2183 u108 108) u122 122),Z3642⟩,⟨⟨(R u7 Z340 7),Z5508,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1440 84),Z6688,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u114 Z2596 114),Z4283⟩,⟨⟨Z599,(R Z5698 u117 117),Z599,Z599⟩,⟨(R u65 Z1694 65),Z7615,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3020 57),(R (R Z4944 u14 14) u78 78)⟩,⟨⟨(R Z942 u20 20),Z6076,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1894,Z3328,(R (R (R Z5047 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5369 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1265 121),(R Z6456 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2295,Z3733⟩,⟨⟨Z440,Z5552,Z440,Z440⟩,⟨(R u126 Z1535 126),(R (R Z6874 u44 44) u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2663 u116 116),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5770 u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u114 Z1750 114),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u121 Z3059 121),(R (R Z4966 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6184,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z1961,Z3385,Z5208⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5423,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1331,(R Z6528 u116 116),Z1331,Z1331⟩,Z2401,Z3835⟩,⟨⟨(R Z491 u78 78),Z5608,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u79 Z1582 79),(R Z7043 u28 28),(R u79 Z1582 79),(R u79 Z1582 79)⟩,Z2840,Z4849⟩,⟨⟨(R u1 Z814 1),Z5837,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R (R Z7823 u44 44) u108 108),Z1799,Z1799⟩,(R u126 Z3199 126),(R (R Z4991 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6248,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u7 Z1997 7),Z3488,Z5236⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5463,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1388,Z6600,Z1388,Z1388⟩,Z2463,(R (R Z4053 u14 14) u78 78)⟩,⟨⟨Z535,Z5656,Z535,Z535⟩,⟨Z1643,(R (R (R Z7288 u44 44) u108 108) u116 116),Z1643,Z1643⟩,(R u57 Z2945 57),(R (R Z4925 u14 14) u78 78)⟩,⟨⟨(R u114 Z897 114),Z6000,(R u114 Z897 114),(R u114 Z897 114)⟩,(R Z1839 u44 44),(R u126 Z3291 126),(R (R Z5016 u14 14) u78 78)⟩,⟨⟨(R Z1126 u118 118),Z6316,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u121 Z2115 121),Z3564,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5323 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6408,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R (R Z2188 u108 108) u122 122),Z3651⟩,⟨⟨(R u7 Z344 7),Z5513,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6708,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R Z4407 u117 117)⟩,⟨⟨(R Z625 u15 15),(R Z5704 u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1701 65),Z7631,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3030 57),(R (R Z4951 u14 14) u78 78)⟩,⟨⟨Z958,(R Z6096 u116 116),Z958,Z958⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3341,(R (R (R Z5053 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5382,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1274 121),Z6472,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2320 u46 46) u61 61),Z3760⟩,⟨⟨(R Z461 u14 14),(R Z5562 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1553,(R (R Z6955 u44 44) u108 108),Z1553,Z1553⟩,(R u54 Z2723 54),Z4770⟩,⟨⟨(R u79 Z754 79),Z5794,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1756,(R (R (R Z7750 u28 28) u44 44) u108 108),Z1756,Z1756⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4974 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6200,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R Z1974 u118 118),Z3413,Z5212⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5430,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1339 u122 122),(R Z6548 u28 28),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2409,Z3859⟩,⟨⟨Z509,(R Z5613 u117 117),Z509,Z509⟩,⟨(R u79 Z1589 79),Z7083,(R u79 Z1589 79),(R u79 Z1589 79)⟩,(R (R (R Z2877 u87 87) u103 103) u117 117),Z4869⟩,⟨⟨(R u65 Z840 65),Z5868,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u67 67),Z7831,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u126 (R (R Z3210 u118 118) u122 122) 126),(R (R Z4997 u14 14) u78 78)⟩,⟨⟨Z1076,Z6264,Z1076,Z1076⟩,Z2052,Z3501,Z5242⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z5472,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1392,Z6632,Z1392,Z1392⟩,(R Z2501 u108 108),(R (R Z4065 u14 14) u78 78)⟩,⟨⟨Z547,Z5665,Z547,Z547⟩,⟨Z1653,(R (R Z7419 u44 44) u108 108),Z1653,Z1653⟩,(R u121 Z2954 121),(R (R Z4929 u14 14) u78 78)⟩,⟨⟨(R u114 (R u84 Z903 84) 114),(R (R Z6016 u44 44) u108 108),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,Z1851,(R u126 (R u120 Z3301 120) 126),(R (R Z5022 u14 14) u78 78)⟩,⟨⟨(R u7 Z1135 7),Z6332,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2123 121),Z3575,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5342,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1223 120),Z6424,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2212 u44 44),Z3689⟩,⟨⟨(R u1 Z398 1),Z5523,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1475,(R Z6754 u28 28),Z1475,Z1475⟩,Z2623,Z4595⟩,⟨⟨Z644,(R Z5734 u117 117),Z644,Z644⟩,⟨Z1714,(R Z7651 u28 28),Z1714,Z1714⟩,(R u121 Z3045 121),(R (R Z4955 u14 14) u78 78)⟩,⟨⟨(R u84 Z999 84),Z6120,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1924,Z3357,Z5197⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5393 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1280 121),(R Z6488 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2346,Z3803⟩,⟨⟨Z480,Z5580,Z480,Z480⟩,⟨Z1562,(R (R Z6988 u44 44) u108 108),Z1562,Z1562⟩,(R u62 (R u54 Z2780 54) 62),(R Z4795 u117 117)⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z5810,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1765,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z1765,Z1765⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z4980 u14 14) u78 78)⟩,⟨⟨Z1032,Z6216,Z1032,Z1032⟩,(R u7 Z1984 7),Z3428,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5438,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1363 u28 28),(R (R Z6564 u28 28) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2433,Z3863⟩,⟨⟨(R Z519 u15 15),(R Z5628 u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u79 Z1598 79),(R (R Z7154 u44 44) u108 108),(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z4879 u117 117)⟩,⟨⟨(R u65 Z849 65),Z5968,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R (R (R Z7844 u44 44) u108 108) u116 116),Z1819,Z1819⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5003 u14 14) u78 78)⟩,⟨⟨Z1088,Z6284,Z1088,Z1088⟩,(R u120 Z2070 120),Z3521,Z5247⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z5481,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u84 Z1425 84),Z6652,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2505 u108 108),(R (R Z4089 u14 14) u78 78)⟩,⟨⟨Z575,Z5672,Z575,Z575⟩,⟨Z1657,(R (R Z7470 u44 44) u108 108),Z1657,Z1657⟩,(R u121 Z2958 121),(R (R Z4935 u14 14) u78 78)⟩,⟨⟨Z907,Z6036,Z907,Z907⟩,(R (R Z1869 u108 108) u116 116),Z3317,(R (R Z5031 u14 14) u78 78)⟩,⟨⟨(R u7 Z1143 7),Z6348,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2136,Z3609,Z5275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5293,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,Z6368,Z1182,Z1182⟩,(R (R Z2161 u46 46) u58 58),Z3619⟩,⟨⟨(R u7 Z337 7),(R Z5499 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1435 84),Z6672,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 (R u114 Z2541 114) 121),(R (R Z4119 u14 14) u78 78)⟩,⟨⟨(R Z595 u108 108),Z5686,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u1 Z1674 1),(R (R Z7518 u44 44) u108 108),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2963 121),(R (R Z4941 u14 14) u78 78)⟩,⟨⟨(R Z938 u20 20),Z6056,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1885,Z3322,(R (R (R Z5038 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5348 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1245 57),(R Z6444 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2238 u108 108),Z3715⟩,⟨⟨(R u65 Z422 65),Z5544,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1499,(R (R Z6852 u44 44) u108 108),Z1499,Z1499⟩,Z2658,(R (R Z4738 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5754,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u114 Z1744 114),(R Z7696 u28 28),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u121 Z3056 121),(R (R Z4961 u14 14) u78 78)⟩,⟨⟨(R u84 Z1008 84),Z6172,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1954,Z3378,Z5203⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5418,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,Z6512,Z1322,Z1322⟩,(R u126 Z2388 126),Z3823⟩,⟨⟨(R Z488 u78 78),Z5598,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1577 u15 15),(R Z7025 u116 116),(R Z1577 u15 15),(R Z1577 u15 15)⟩,Z2836,Z4829⟩,⟨⟨(R u79 Z794 79),Z5831,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1790,(R (R (R Z7792 u44 44) u108 108) u116 116),Z1790,Z1790⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4986 u14 14) u78 78)⟩,⟨⟨Z1049,Z6236,Z1049,Z1049⟩,(R u7 Z1993 7),Z3470,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5452,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1374,(R (R Z6588 u44 44) u108 108),Z1374,Z1374⟩,(R u79 Z2446 79),Z3880⟩,⟨⟨Z529,(R Z5649 u117 117),Z529,Z529⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7261 u44 44) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2939 57),(R (R Z4922 u14 14) u78 78)⟩,⟨⟨(R u84 Z891 84),Z5988,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1828,Z3259,(R (R Z5011 u14 14) u78 78)⟩,⟨⟨Z1114,Z6304,Z1114,Z1114⟩,(R u57 Z2089 57),Z3548,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5306,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1204 u20 20) u56 56),Z6392,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,(R (R Z2185 u108 108) u122 122),Z3644⟩,⟨⟨(R u7 Z341 7),Z5509,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1443,(R (R Z6692 u44 44) u108 108),Z1443,Z1443⟩,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z4319⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5700,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1695 65),(R (R Z7627 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3021 57),(R (R Z4945 u14 14) u78 78)⟩,⟨⟨Z943,Z6080,Z943,Z943⟩,Z1895,Z3333,(R (R Z5049 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5375,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1268 121),Z6460,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,Z3735⟩,⟨⟨Z450,Z5558,Z450,Z450⟩,⟨(R u126 Z1539 126),(R (R Z6878 u44 44) u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2665,(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5772,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u114 Z1752 114),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u121 Z3060 121),(R (R Z4967 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6188,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z1963,Z3386,Z5209⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5426,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1336 u122 122),Z6532,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2402,Z3840⟩,⟨⟨(R Z492 u78 78),Z5609,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1583,(R (R Z7049 u44 44) u108 108),Z1583,Z1583⟩,Z2842,(R Z4864 u117 117)⟩,⟨⟨(R u1 Z817 1),Z5845,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R (R Z7827 u44 44) u108 108),Z1805,Z1805⟩,(R u126 Z3202 126),(R (R Z4992 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6252,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,Z2030,Z3491,Z5237⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5464,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1389,Z6604,Z1389,Z1389⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R u79 Z538 79),(R Z5659 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1644,(R (R (R Z7358 u28 28) u44 44) u108 108),Z1644,Z1644⟩,(R u57 Z2946 57),(R (R Z4926 u14 14) u78 78)⟩,⟨⟨(R u114 Z899 114),Z6004,(R u114 Z899 114),(R u114 Z899 114)⟩,(R Z1844 u44 44),(R u126 (R u120 Z3292 120) 126),(R (R (R Z5017 u14 14) u78 78) u117 117)⟩,⟨⟨(R Z1127 u118 118),Z6320,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u121 Z2117 121),Z3566,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z6412 u28 28),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,Z2189,Z3656⟩,⟨⟨Z387,(R Z5517 u117 117),Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6712 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2613,(R Z4453 u117 117)⟩,⟨⟨(R u79 Z637 79),Z5707,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1703 65),(R (R Z7639 u44 44) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3031 57),(R (R Z4952 u14 14) u78 78)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6100,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3351,(R (R Z5056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5383,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z6476,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2342,Z3762⟩,⟨⟨Z469,Z5565,Z469,Z469⟩,⟨Z1554,(R Z6957 u116 116),Z1554,Z1554⟩,(R u54 Z2726 54),Z4774⟩,⟨⟨Z758,Z5795,Z758,Z758⟩,⟨(R u114 Z1757 114),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4975 u14 14) u78 78) u117 117)⟩,⟨⟨Z1023,Z6204,Z1023,Z1023⟩,(R Z1975 u118 118),Z3422,Z5213⟩⟩,⟨⟨⟨Z163,Z5432,Z163,Z163⟩,⟨Z1341,(R Z6552 u28 28),Z1341,Z1341⟩,Z2413,Z3860⟩,⟨⟨(R Z514 u15 15),Z5615,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u79 Z1591 79),Z7084,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u120 Z2912 120),(R Z4872 u117 117)⟩,⟨⟨(R u65 Z843 65),Z5956,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z7837 u44 44) u108 108),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,Z3211,(R (R (R Z4998 u14 14) u78 78) u117 117)⟩,⟨⟨Z1077,Z6268,Z1077,Z1077⟩,(R Z2055 u56 56),Z3503,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z5473,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1393,Z6636,Z1393,Z1393⟩,(R Z2502 u108 108),(R (R Z4067 u14 14) u78 78)⟩,⟨⟨Z548,(R Z5668 u117 117),Z548,Z548⟩,⟨Z1654,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1654,Z1654⟩,(R u121 Z2955 121),(R (R Z4930 u14 14) u78 78)⟩,⟨⟨(R u84 Z904 84),Z6020,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1857,(R u126 Z3303 126),(R (R (R Z5025 u14 14) u78 78) u117 117)⟩,⟨⟨(R u7 Z1137 7),(R (R Z6336 u44 44) u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2125 121),Z3579,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5343,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6428,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R Z2213 u44 44),Z3707⟩,⟨⟨(R u1 Z405 1),(R Z5528 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1495,(R (R Z6760 u44 44) u108 108),Z1495,Z1495⟩,Z2632,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5743 u117 117),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1734,(R Z7676 u116 116),Z1734,Z1734⟩,(R u121 Z3046 121),(R (R Z4956 u14 14) u78 78)⟩,⟨⟨(R u84 Z1001 84),Z6124,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1928,Z3372,Z5198⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5396,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1288,Z6492,Z1288,Z1288⟩,Z2347,Z3805⟩,⟨⟨Z481,(R Z5583 u117 117),Z481,Z481⟩,⟨Z1564,(R Z6990 u116 116),Z1564,Z1564⟩,(R u62 (R u54 Z2781 54) 62),(R Z4809 u117 117)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5816,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1773,(R (R (R Z7765 u28 28) u44 44) u108 108),Z1773,Z1773⟩,(R (R Z3120 u108 108) u122 122),(R (R Z4981 u14 14) u78 78)⟩,⟨⟨Z1038,(R (R Z6220 u44 44) u108 108),Z1038,Z1038⟩,(R u7 Z1986 7),Z3441,Z5221⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5439 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1364 u28 28),(R Z6568 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u79 Z2434 79),Z3864⟩,⟨⟨Z522,Z5631,Z522,Z522⟩,⟨(R Z1601 u87 87),(R (R (R Z7168 u44 44) u108 108) u116 116),(R Z1601 u87 87),(R Z1601 u87 87)⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),Z4882⟩,⟨⟨(R u65 Z856 65),Z5972,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R (R (R Z7849 u44 44) u108 108) u116 116),Z1821,Z1821⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5004 u14 14) u78 78)⟩,⟨⟨(R u54 Z1089 54),(R Z6288 u116 116),(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R u120 Z2073 120),Z3524,Z5248⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5483,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1426,Z6656,Z1426,Z1426⟩,(R Z2506 u108 108),(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z580,Z5673,Z580,Z580⟩,⟨Z1658,(R (R Z7483 u44 44) u108 108),Z1658,Z1658⟩,(R u121 Z2959 121),(R (R Z4936 u14 14) u78 78)⟩,⟨⟨(R u114 Z908 114),Z6040,(R u114 Z908 114),(R u114 Z908 114)⟩,(R (R Z1870 u108 108) u116 116),Z3318,(R (R (R Z5032 u14 14) u78 78) u117 117)⟩,⟨⟨(R u7 Z1145 7),Z6352,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2145,Z3610,Z5277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5294 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1184,Z6372,Z1184,Z1184⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3620⟩,⟨⟨(R u7 Z338 7),Z5502,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1437 84),Z6680,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 (R u114 Z2542 114) 121),Z4197⟩,⟨⟨(R Z596 u108 108),Z5691,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1689 65),(R Z7520 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4942 u14 14) u78 78)⟩,⟨⟨(R Z940 u20 20),Z6060,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1888,Z3325,(R (R Z5040 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5361,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1248 57),Z6448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2239 u108 108),Z3716⟩,⟨⟨(R u65 Z424 65),(R Z5547 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),(R (R Z6859 u44 44) u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2660 u116 116),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5761,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u114 Z1746 114),(R (R Z7701 u44 44) u108 108),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u121 Z3057 121),(R (R (R Z4962 u14 14) u78 78) u117 117)⟩,⟨⟨(R u84 Z1010 84),Z6176,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1955,Z3382,(R Z5204 u117 117)⟩⟩,⟨⟨⟨Z87,Z5420,Z87,Z87⟩,⟨Z1326,(R (R Z6520 u44 44) u108 108),Z1326,Z1326⟩,(R u126 Z2391 126),Z3830⟩,⟨⟨(R Z489 u78 78),Z5603,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1578 u15 15),(R (R Z7031 u44 44) u108 108),(R Z1578 u15 15),(R Z1578 u15 15)⟩,Z2837,Z4833⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z5833 u117 117),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1791,(R (R Z7799 u44 44) u108 108),Z1791,Z1791⟩,(R u126 Z3195 126),(R (R (R Z4987 u14 14) u78 78) u117 117)⟩,⟨⟨Z1054,Z6240,Z1054,Z1054⟩,(R u7 Z1995 7),Z3471,Z5234⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5455,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,Z6592,Z1375,Z1375⟩,(R Z2448 u103 103),Z3881⟩,⟨⟨(R u79 Z531 79),Z5652,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7274 u44 44) u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2940 57),(R (R Z4923 u14 14) u78 78)⟩,⟨⟨(R u84 Z892 84),(R Z5992 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1834,Z3260,(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R Z1124 u118 118),Z6308,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u57 Z2095 57),Z3550,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5308 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6400,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R Z2186 u108 108) u122 122),Z3645⟩,⟨⟨(R u7 Z342 7),Z5510,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R (R Z6700 u44 44) u108 108),Z1461,Z1461⟩,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),Z4371⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5701,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),(R (R (R Z7628 u44 44) u108 108) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3022 57),(R (R Z4947 u14 14) u78 78)⟩,⟨⟨(R u84 Z945 84),Z6084,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1902,Z3337,(R (R Z5050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5378 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1270 121),Z6464,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2316 u46 46) u61 61),Z3756⟩,⟨⟨Z456,Z5559,Z456,Z456⟩,⟨(R u126 Z1544 126),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2674,(R (R (R Z4747 u14 14) u78 78) u117 117)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5773,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u114 Z1754 114),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u114 Z1754 114),(R u114 Z1754 114)⟩,Z3069,(R (R Z4968 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6192,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z1971 u118 118),Z3388,Z5210⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5427 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1337 u122 122),(R Z6536 u28 28),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2404,Z3854⟩,⟨⟨Z493,Z5610,Z493,Z493⟩,⟨(R u79 Z1585 79),(R Z7072 u28 28),(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R Z2848 u56 56),Z4867⟩,⟨⟨(R u1 Z823 1),Z5846,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R (R Z7828 u44 44) u108 108) u116 116),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u126 Z3203 126),(R (R Z4993 u14 14) u78 78)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6256 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2035,Z3498,Z5238⟩⟩,⟨⟨⟨Z270,Z5468,Z270,Z270⟩,⟨Z1390,Z6620,Z1390,Z1390⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4061 u14 14) u78 78)⟩,⟨⟨(R Z543 u67 67),Z5661,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1649,(R (R Z7392 u44 44) u108 108),Z1649,Z1649⟩,(R u57 Z2947 57),(R (R Z4927 u14 14) u78 78)⟩,⟨⟨(R u84 Z901 84),Z6008,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1845,(R u126 Z3293 126),(R (R Z5020 u14 14) u78 78)⟩,⟨⟨(R Z1128 u118 118),Z6324,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u121 Z2119 121),Z3570,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5340,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1219 84),Z6416,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2207,Z3663⟩,⟨⟨(R u1 Z389 1),Z5519,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6738 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2619,(R Z4455 u117 117)⟩,⟨⟨(R u79 Z638 79),Z5710,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1704 65),(R Z7641 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3032 57),(R (R Z4953 u14 14) u78 78)⟩,⟨⟨(R u84 Z997 84),Z6104,(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z1922 u69 69) u117 117),Z3352,Z5195⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5389,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R (R Z6480 u44 44) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2344,Z3763⟩,⟨⟨Z470,Z5571,Z470,Z470⟩,⟨Z1557,(R (R Z6978 u44 44) u108 108),Z1557,Z1557⟩,Z2735,Z4776⟩,⟨⟨Z777,Z5800,Z777,Z777⟩,⟨(R u114 Z1758 114),(R (R Z7757 u28 28) u116 116),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4978 u14 14) u78 78)⟩,⟨⟨Z1025,Z6208,Z1025,Z1025⟩,(R Z1976 u118 118),Z3425,Z5214⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5434,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1355,(R (R (R Z6556 u28 28) u44 44) u108 108),Z1355,Z1355⟩,Z2415,Z3861⟩,⟨⟨(R Z515 u15 15),Z5616,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1592,Z7107,Z1592,Z1592⟩,(R u120 Z2914 120),Z4875⟩,⟨⟨(R u65 Z845 65),Z5960,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R (R Z7838 u44 44) u108 108) u116 116),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z3231,(R (R Z5000 u14 14) u78 78)⟩,⟨⟨Z1079,Z6272,Z1079,Z1079⟩,Z2067,Z3505,Z5245⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5474,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u84 Z1422 84),Z6644,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2503 u108 108),(R (R Z4071 u14 14) u78 78)⟩,⟨⟨Z551,Z5670,Z551,Z551⟩,⟨Z1655,(R (R Z7451 u28 28) u116 116),Z1655,Z1655⟩,(R u121 Z2956 121),(R (R Z4932 u14 14) u78 78)⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R Z6024 u116 116),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,(R Z1867 u116 116),(R u126 (R u120 Z3304 120) 126),(R (R Z5027 u14 14) u78 78)⟩,⟨⟨(R u7 Z1139 7),Z6340,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2126 121),Z3589,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5344,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z6432,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2214 u44 44),Z3708⟩,⟨⟨(R u65 Z415 65),Z5530,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1496,(R Z6783 u28 28),Z1496,Z1496⟩,Z2634,(R (R Z4735 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5748 u117 117),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1739,(R (R Z7682 u44 44) u108 108),Z1739,Z1739⟩,(R u121 Z3047 121),(R (R Z4957 u14 14) u78 78)⟩,⟨⟨(R u84 Z1002 84),Z6128,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u54 Z1930 54),Z3373,Z5199⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5398,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6496 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2380 126),Z3817⟩,⟨⟨Z482,Z5586,Z482,Z482⟩,⟨Z1566,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1566,Z1566⟩,(R u62 (R u54 Z2792 54) 62),(R Z4822 u117 117)⟩,⟨⟨(R Z783 u15 15),Z5821,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1787,(R (R Z7778 u44 44) u108 108),Z1787,Z1787⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z4982 u14 14) u78 78)⟩,⟨⟨Z1044,Z6224,Z1044,Z1044⟩,(R u7 Z1987 7),Z3443,Z5222⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5441,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1365 u28 28),Z6576,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u79 Z2437 79),Z3866⟩,⟨⟨Z523,Z5636,Z523,Z523⟩,⟨Z1606,(R Z7192 u28 28),Z1606,Z1606⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),Z4888⟩,⟨⟨Z859,Z5976,Z859,Z859⟩,⟨Z1822,(R (R Z7850 u44 44) u108 108),Z1822,Z1822⟩,(R (R Z3235 u61 61) u64 64),(R (R Z5005 u14 14) u78 78)⟩,⟨⟨Z1103,Z6292,Z1103,Z1103⟩,(R (R Z2078 u72 72) u103 103),Z3545,Z5253⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5484 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1428 84),(R (R Z6660 u44 44) u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2507,(R (R (R Z4105 u14 14) u78 78) u117 117)⟩,⟨⟨Z584,Z5679,Z584,Z584⟩,⟨Z1659,(R (R (R Z7484 u44 44) u108 108) u116 116),Z1659,Z1659⟩,(R u121 Z2960 121),(R (R Z4937 u14 14) u78 78)⟩,⟨⟨(R u114 Z909 114),Z6044,(R u114 Z909 114),(R u114 Z909 114)⟩,Z1871,Z3319,(R (R Z5034 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),Z6356,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3613,Z5280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5296,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1196,Z6376,Z1196,Z1196⟩,Z2180,Z3632⟩,⟨⟨(R u7 Z339 7),(R Z5505 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1438 84),(R Z6684 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2547 121),Z4259⟩,⟨⟨(R Z597 u108 108),Z5692,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1692 65),(R (R Z7601 u44 44) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3019 57),(R (R Z4943 u14 14) u78 78)⟩,⟨⟨(R Z941 u20 20),Z6068,(R Z941 u20 20),(R Z941 u20 20)⟩,Z1893,Z3326,(R (R Z5041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1254 57),Z6452,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2241,Z3722⟩,⟨⟨Z436,Z5551,Z436,Z436⟩,⟨(R u126 Z1533 126),(R (R Z6865 u44 44) u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2661 u116 116),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5769,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1749,(R (R Z7727 u44 44) u108 108),Z1749,Z1749⟩,(R u121 Z3058 121),(R (R Z4965 u14 14) u78 78)⟩,⟨⟨(R u84 Z1013 84),Z6180,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1957,Z3384,Z5206⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1328,Z6524,Z1328,Z1328⟩,(R Z2396 u78 78),Z3833⟩,⟨⟨Z490,(R Z5604 u117 117),Z490,Z490⟩,⟨Z1580,(R (R (R Z7032 u44 44) u108 108) u116 116),Z1580,Z1580⟩,Z2839,Z4847⟩,⟨⟨Z811,(R Z5834 u117 117),Z811,Z811⟩,⟨Z1793,(R (R (R Z7813 u44 44) u108 108) u116 116),Z1793,Z1793⟩,(R u126 Z3198 126),(R (R Z4990 u14 14) u78 78)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6244,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u7 Z1996 7),Z3472,Z5235⟩⟩,⟨⟨⟨Z247,(R Z5460 u117 117),Z247,Z247⟩,⟨Z1384,(R Z6596 u116 116),Z1384,Z1384⟩,Z2454,Z3883⟩,⟨⟨(R u79 Z532 79),Z5654,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1637,(R (R Z7287 u44 44) u108 108),Z1637,Z1637⟩,(R u57 Z2941 57),(R (R Z4924 u14 14) u78 78)⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5996,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,Z1837,Z3261,(R (R Z5014 u14 14) u78 78)⟩,⟨⟨(R Z1125 u118 118),(R Z6312 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u121 Z2112 121),Z3563,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5309 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1206 u56 56),Z6404,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2187 u122 122),Z3647⟩,⟨⟨(R u7 Z343 7),Z5512,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,(R Z6704 u116 116),Z1464,Z1464⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z4405 u117 117)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5703 u117 117),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),(R Z7630 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3029 57),(R (R (R Z4948 u14 14) u78 78) u117 117)⟩,⟨⟨(R u84 Z952 84),Z6092,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z1919 u69 69) u103 103),Z3339,(R (R (R Z5052 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5381,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1271 121),Z6468,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2318 u46 46) u61 61),Z3759⟩,⟨⟨Z460,Z5561,Z460,Z460⟩,⟨(R Z1547 u78 78),(R (R Z6897 u44 44) u108 108),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u54 Z2722 54),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5792 u117 117),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u114 Z1755 114),(R (R Z7746 u28 28) u116 116),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z3071,(R (R Z4971 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6196 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R Z1973 u118 118),Z3390,Z5211⟩⟩,⟨⟨⟨Z141,Z5429,Z141,Z141⟩,⟨(R Z1338 u122 122),(R Z6544 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2407,Z3858⟩,⟨⟨Z503,Z5612,Z503,Z503⟩,⟨Z1586,(R (R Z7078 u44 44) u108 108),Z1586,Z1586⟩,(R u120 Z2856 120),Z4868⟩,⟨⟨(R u1 Z825 1),Z5852,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z7830 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u126 Z3209 126),(R (R Z4995 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6260,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,Z2041,Z3500,Z5239⟩⟩,⟨⟨⟨Z292,(R Z5469 u117 117),Z292,Z292⟩,⟨Z1391,Z6628,Z1391,Z1391⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4063 u14 14) u78 78)⟩,⟨⟨Z546,Z5664,Z546,Z546⟩,⟨Z1650,(R (R (R Z7393 u44 44) u108 108) u116 116),Z1650,Z1650⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4928 u14 14) u78 78)⟩,⟨⟨(R u84 Z902 84),Z6012,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1848,(R u126 Z3294 126),(R (R Z5021 u14 14) u78 78)⟩,⟨⟨(R u7 Z1132 7),Z6328,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2121 121),Z3572,Z5268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6420,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,(R Z2210 u44 44),Z3665⟩,⟨⟨(R u1 Z392 1),Z5520,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6744 u44 44) u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2620,Z4467⟩,⟨⟨(R u79 Z641 79),(R Z5713 u117 117),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1712,(R (R (R Z7648 u28 28) u44 44) u108 108),Z1712,Z1712⟩,(R u57 Z3034 57),(R (R Z4954 u14 14) u78 78)⟩,⟨⟨(R u84 Z998 84),Z6112,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3353,Z5196⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5390,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1279 121),Z6484,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2345,Z3789⟩,⟨⟨Z476,(R Z5577 u117 117),Z476,Z476⟩,⟨Z1560,(R Z6980 u116 116),Z1560,Z1560⟩,(R Z2745 u61 61),(R Z4780 u117 117)⟩,⟨⟨Z778,Z5801,Z778,Z778⟩,⟨Z1760,(R (R (R Z7759 u28 28) u44 44) u108 108),Z1760,Z1760⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4979 u14 14) u78 78)⟩,⟨⟨Z1027,Z6212,Z1027,Z1027⟩,(R u7 Z1981 7),Z3427,Z5217⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5435,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1358,(R Z6560 u28 28),Z1358,Z1358⟩,Z2418,Z3862⟩,⟨⟨(R Z516 u15 15),Z5623,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R u79 Z1595 79),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u120 Z2924 120),Z4876⟩,⟨⟨(R u65 Z847 65),Z5964,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R (R Z7843 u44 44) u108 108),Z1818,Z1818⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5001 u14 14) u78 78)⟩,⟨⟨Z1082,Z6276,Z1082,Z1082⟩,(R u120 Z2068 120),Z3519,Z5246⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z5476,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1423,(R Z6648 u116 116),Z1423,Z1423⟩,Z2504,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z557,Z5671,Z557,Z557⟩,⟨Z1656,(R (R Z7457 u44 44) u108 108),Z1656,Z1656⟩,(R u121 Z2957 121),(R (R (R Z4933 u14 14) u78 78) u117 117)⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z6028,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R (R Z1868 u108 108) u116 116),(R u126 (R u120 Z3305 120) 126),(R (R Z5029 u14 14) u78 78)⟩,⟨⟨(R u7 Z1141 7),(R Z6344 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2128 121),Z3591,(R Z5273 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5345,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1242 57),(R (R Z6436 u44 44) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2236 u108 108),Z3710⟩,⟨⟨(R u65 Z418 65),Z5537,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1497,(R (R Z6789 u44 44) u108 108),Z1497,Z1497⟩,Z2635,(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5749 u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u114 Z1741 114),(R (R (R Z7683 u44 44) u108 108) u116 116),(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u121 Z3048 121),(R (R Z4958 u14 14) u78 78)⟩,⟨⟨(R u84 Z1004 84),Z6136,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u54 Z1934 54),Z3375,Z5200⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5402,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6500,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 Z2382 126),Z3820⟩,⟨⟨Z486,Z5588,Z486,Z486⟩,⟨Z1568,(R (R Z6999 u28 28) u116 116),Z1568,Z1568⟩,(R (R u54 (R Z2795 u50 50) 54) u56 56),Z4826⟩,⟨⟨(R u79 Z790 79),Z5822,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1788,(R (R Z7787 u44 44) u108 108),Z1788,Z1788⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4983 u14 14) u78 78)⟩,⟨⟨Z1046,(R Z6228 u116 116),Z1046,Z1046⟩,(R u7 Z1990 7),Z3445,Z5223⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5447,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1372,Z6580,Z1372,Z1372⟩,Z2439,Z3868⟩,⟨⟨(R u79 Z525 79),(R Z5643 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1614,(R (R Z7198 u44 44) u108 108),Z1614,Z1614⟩,(R u120 (R Z2928 u118 118) 120),(R Z4900 u117 117)⟩,⟨⟨Z864,Z5980,Z864,Z864⟩,⟨Z1824,(R Z7852 u116 116),Z1824,Z1824⟩,Z3254,(R (R Z5007 u14 14) u78 78)⟩,⟨⟨Z1105,Z6296,Z1105,Z1105⟩,Z2083,Z3546,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5487,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1431 84),Z6664,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2518 57),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨Z589,Z5680,Z589,Z589⟩,⟨(R u1 Z1666 1),(R (R Z7508 u44 44) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2961 121),(R (R Z4938 u14 14) u78 78)⟩,⟨⟨(R u114 Z910 114),Z6048,(R u114 Z910 114),(R u114 Z910 114)⟩,Z1876,Z3320,(R (R Z5035 u14 14) u78 78)⟩,⟨⟨(R u7 Z1148 7),Z6360,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3615,Z5284⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21631 ok21631)
