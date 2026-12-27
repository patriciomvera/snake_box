import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s23463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905281033994292) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1130496974890811412) (lf 11476983971) (lf 11476983971)) (node (lf 123159128408208) (lf 7305766414088694906892) (lf 123159128408208) (lf 123159128408208)) (lf 3391835)) (node (node (lf 352267) (lf 963882476215304250) (lf 352267) (lf 352267)) (node (lf 103365704237220) (lf 138001058676774) (lf 103365704237220) (lf 103365704237220)) (node (lf 1843297) (lf 891813891356016662) (lf 1843297) (lf 1843297)) (lf 954875280248963148)) (node (node (lf 7748434236364146507923) (lf 8456536136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 5682227753418909384712) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523800631) (lf 891813892429758502) (lf 8523800631) (lf 8523800631)) (lf 864776897073512476)) (node (node (lf 18143888236565) (lf 7114375268) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 74774173057032) (lf 46734412161093) (lf 46734412161093)) (lf 3490077) (lf 981879284820557868))) (node (node (node (lf 1335429) (lf 100063611666486) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1103490770423824406) (lf 1368103) (lf 1368103)) (node (lf 186922681647172) (lf 720657311621971988) (lf 186922681647172) (lf 186922681647172)) (lf 3359091)) (node (node (lf 6346382602072256233604) (lf 123152013983802) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1130514568553513002) (lf 11745452199) (lf 11745452199)) (node (lf 1603336999258325028) (lf 7305649328194964455450) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 8053882891)) (node (node (lf 14295670933) (lf 1008918475173527628) (lf 14295670933) (lf 14295670933)) (node (lf 12953559221) (lf 7305577260705321746440) (lf 12953559221) (lf 12953559221)) (node (lf 1720444884563640382) (lf 14899675184) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 8265123215508996046876)) (node (node (lf 121506840682637) (lf 1103469878763061256) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834058006599) (lf 909801898902110216) (lf 47834058006599) (lf 47834058006599)) (lf 3211569) (lf 8043600170231632674868))) (node (node (node (lf 1409392645) (lf 954863183272247350) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 1103490770692259866) (lf 12416491657) (lf 12416491657)) (node (lf 1843413) (lf 909828289731313684) (lf 1843413) (lf 1843413)) (lf 3408255)) (node (node (lf 1433739) (lf 918839884214009920) (lf 1433739) (lf 1433739)) (node (lf 3959840787) (lf 134703329247300) (lf 3959840787) (lf 3959840787)) (node (lf 630829) (lf 7305649331493499338784) (lf 630829) (lf 630829)) (lf 774704904660156444)) (node (node (lf 10134659209) (lf 1008922871877861460) (lf 10134659209) (lf 10134659209)) (node (lf 106115691372719) (lf 828747002958528520) (lf 106115691372719) (lf 106115691372719)) (lf 3211529) (lf 85770363666460)) (node (node (lf 14966595743) (lf 1130514566271811592) (lf 14966595743) (lf 14966595743)) (node (lf 58829979607107) (lf 6051207673089068548108) (lf 58829979607107) (lf 58829979607107)) (lf 3522875) (lf 7527136372163099492404))) (node (node (node (lf 188423) (lf 100064014712886) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 134705073881120) (lf 95669055742090) (lf 95669055742090)) (node (lf 14832853197) (lf 999887088273063958) (lf 14832853197) (lf 14832853197)) (lf 94567060504620)) (node (node (lf 9731940489) (lf 105560230625344) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 134703328641092) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 882793495277371424) (lf 2023635) (lf 2023635)) (lf 819740900799725596)) (node (node (lf 1269787) (lf 117656200724566) (lf 1269787) (lf 1269787)) (node (lf 869299194305118368) (lf 828753600028393480) (lf 869299194305118368) (lf 869299194305118368)) (lf 3178773) (lf 864785693569187884)) (node (node (lf 12953329823) (lf 137998104920076) (lf 12953329823) (lf 12953329823)) (node (lf 13758931085) (lf 7453205258689818394636) (lf 13758931085) (lf 13758931085)) (lf 3342663) (lf 918833288083767348)))) (node (node (node (node (lf 286727) (lf 98964503035956) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 1130514567077117972) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 7453160227091591118868) (lf 6107619411) (lf 6107619411)) (lf 3408225)) (node (node (lf 1400971) (lf 981901273039798330) (lf 1400971) (lf 1400971)) (node (lf 103365704188044) (lf 1130511269750145062) (lf 103365704188044) (lf 103365704188044)) (node (lf 15101321437) (lf 999903580947726358) (lf 15101321437) (lf 15101321437)) (lf 116557293060180)) (node (node (lf 10182836931262867980292) (lf 954875277900152908) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 630578717843881992) (lf 12953526455) (lf 12953526455)) (node (lf 25233924214) (lf 7453367402570055188518) (lf 25233924214) (lf 25233924214)) (lf 85768618442780)) (node (node (lf 1279039888305635348) (lf 8456700004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 909828288926007304) (lf 55531042086981) (lf 55531042086981)) (lf 3277089) (lf 1008900882987483180))) (node (node (node (lf 1597575) (lf 8043645207327418089526) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 134705073799190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916741) (lf 828753600833699860) (lf 14295916741) (lf 14295916741)) (lf 3375481)) (node (node (lf 647185) (lf 7114358842) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 138001460478000) (lf 35737416622125) (lf 35737416622125)) (node (lf 13208400238163494748198) (lf 828755800259641370) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9329000550)) (node (node (lf 7822230220957683957892) (lf 112157300408396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 5682272789415183171592) (lf 12685058205) (lf 12685058205)) (node (lf 3195139) (lf 107759522054192) (lf 3195139) (lf 3195139)) (lf 981870488727535644)) (node (node (lf 8117414155484147122316) (lf 1103473177297993736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 6051198665889813790732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3375413) (lf 819754096281436212))) (node (node (node (lf 4630683653) (lf 963870384271835190) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 138003608715290) (lf 101166211170440) (lf 101166211170440)) (node (lf 190221619183642) (lf 882786898207604756) (lf 190221619183642) (lf 190221619183642)) (lf 112159246352395)) (node (node (lf 1695879) (lf 954868681233039424) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 138002266783818) (lf 12282388643) (lf 12282388643)) (node (lf 69826438324303) (lf 7305658338692754096160) (lf 69826438324303) (lf 69826438324303)) (lf 7084360458003596869660)) (node (node (lf 12416376969) (lf 116556286427220) (lf 12416376969) (lf 12416376969)) (node (lf 105565935550622) (lf 6125039683181291503624) (lf 105565935550622) (lf 105565935550622)) (lf 3326217) (lf 819749696892747820)) (node (node (lf 12819095703) (lf 137997836992520) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 7305586270103599759372) (lf 120410282221763) (lf 120410282221763)) (lf 3375425) (lf 864790091615698996))) (node (node (node (lf 1237127) (lf 954868679756480570) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1130496975964553252) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101304989) (lf 7305649325995941199894) (lf 15101304989) (lf 15101304989)) (lf 94567329103916)) (node (node (lf 1319057) (lf 105561170198592) (lf 1319057) (lf 1319057)) (node (lf 11437512784544503578646) (lf 134705074192454) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056371) (lf 828755800930730020) (lf 2056371) (lf 2056371)) (lf 819740902544556060)) (node (node (lf 50031738740763) (lf 119853881786458) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 7453232278088559411208) (lf 1597507) (lf 1597507)) (lf 3211543) (lf 94566456295468)) (node (node (lf 123708011454621) (lf 1103490769752735756) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302214727) (lf 7231871351402665394188) (lf 5302214727) (lf 5302214727)) (lf 3195211) (lf 954862084163272756)))) (node (node (node (node (lf 548875) (lf 864791188308705334) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 1130493676490096662) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14295916739) (lf 828747003763834900) (lf 14295916739) (lf 14295916739)) (lf 3391845)) (node (node (lf 81000833945388945089052676) (lf 116556286296122) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 134705073930278) (lf 4228259887) (lf 4228259887)) (node (lf 1843421) (lf 882787997719232534) (lf 1843421) (lf 1843421)) (lf 123154362826848)) (node (node (lf 12147925139) (lf 963882477154910284) (lf 12147925139) (lf 12147925139)) (node (lf 1515701) (lf 7453115184498247565320) (lf 1515701) (lf 1515701)) (node (lf 2056411) (lf 891803993067012134) (lf 2056411) (lf 2056411)) (lf 918820093944234012)) (node (node (lf 88521223397525) (lf 1103458883646619656) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924366530) (lf 7305766411889671651336) (lf 116561924366530) (lf 116561924366530)) (lf 3227943) (lf 94566456524844))) (node (node (node (lf 1597587) (lf 864791192469504054) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 1130493676758532122) (lf 12282355879) (lf 12282355879)) (node (lf 1540295949585891398) (lf 765693303735009300) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3473785)) (node (node (lf 647215) (lf 8053932090) (lf 647215) (lf 647215)) (node (lf 1369121227842879504) (lf 134703730999344) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7181459499) (lf 909828290133966874) (lf 7181459499) (lf 7181459499)) (lf 8456585223)) (node (node (lf 10256777044238822162438) (lf 963886875604074580) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356244535) (lf 675614714117668872) (lf 35738356244535) (lf 35738356244535)) (node (lf 3285391) (lf 107764488454212) (lf 3285391) (lf 3285391)) (lf 1008892086894460956)) (node (node (lf 2214846487) (lf 137997836484616) (lf 2214846487) (lf 2214846487)) (node (lf 117661570228358) (lf 828743704692031500) (lf 117661570228358) (lf 117661570228358)) (lf 3522869) (lf 918833285130829876))) (node (node (node (lf 10000375941) (lf 981884782781349942) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 1130496975696117792) (lf 58827831894059) (lf 58827831894059)) (node (lf 122610245066907) (lf 7231817313704694988822) (lf 122610245066907) (lf 122610245066907)) (lf 85770967482396)) (node (node (lf 7600842271574581133446) (lf 963875880487796800) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 169328347856916) (lf 1130511271360757822) (lf 169328347856916) (lf 169328347856916)) (node (lf 811091) (lf 891800691847594016) (lf 811091) (lf 811091)) (lf 810733701544968220)) (node (node (lf 12416458901) (lf 116556689244244) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 7305631303900850290696) (lf 1581121) (lf 1581121)) (lf 3260685) (lf 981879282807029804)) (node (node (lf 1318945) (lf 1130485979237498892) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 828747003226963980) (lf 981897982089117834) (lf 981897982089117834)) (lf 3522881) (lf 98963160629300))) (node (node (node (lf 1188959098322862084) (lf 105561169854522) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3020251173) (lf 1103489671851704356) (lf 3020251173) (lf 3020251173)) (node (lf 123710025195735) (lf 7305658333195195957270) (lf 123710025195735) (lf 123710025195735)) (lf 6711361547)) (node (node (lf 5570207763) (lf 112157300195400) (lf 5570207763) (lf 5570207763)) (node (lf 105015642742935) (lf 134705074225226) (lf 105015642742935) (lf 105015642742935)) (node (lf 2007253) (lf 882806693040783396) (lf 2007253) (lf 2007253)) (lf 981870486714007580)) (node (node (lf 120407194837147) (lf 119854821359706) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 828755799051681800) (lf 13356277955) (lf 13356277955)) (lf 3326231) (lf 954857685714108460)) (node (node (lf 1335331) (lf 134705073717260) (lf 1335331) (lf 1335331)) (node (lf 1695943) (lf 828755799320117260) (lf 1695943) (lf 1695943)) (lf 3342667) (lf 963869283418030132)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884780365168694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 138001058545686) (lf 12148121765) (lf 12148121765)) (node (lf 14430134419) (lf 720657307461222420) (lf 14430134419) (lf 14430134419)) (lf 3244399)) (node (node (lf 95118293049477) (lf 119853479051322) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 138001058709546) (lf 7449468971) (lf 7449468971)) (node (lf 15235301538) (lf 828750302701420570) (lf 15235301538) (lf 15235301538)) (lf 9328967780)) (node (node (lf 12147990677) (lf 981896875664425036) (lf 12147990677) (lf 12147990677)) (node (lf 1414164371814629418) (lf 5903624711100845686792) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2007229) (lf 909828291207708714) (lf 2007229) (lf 2007229)) (lf 954848890963263516)) (node (node (lf 103914386186389) (lf 1103464381204840456) (lf 103914386186389) (lf 103914386186389)) (node (lf 116561924366468) (lf 7453367386077380771848) (lf 116561924366468) (lf 116561924366468)) (lf 3162411) (lf 94566456573996))) (node (node (node (lf 872488965) (lf 918834386253217846) (lf 872488965) (lf 872488965)) (node (lf 1368229) (lf 138001058578458) (lf 1368229) (lf 1368229)) (node (lf 122609976533143) (lf 909808493555744788) (lf 122609976533143) (lf 122609976533143)) (lf 3219847)) (node (node (lf 1302673) (lf 105561572573248) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 16442572848) (lf 3959857203) (lf 3959857203)) (node (lf 876621) (lf 738678303040503840) (lf 876621) (lf 876621)) (lf 7084324429206577840156)) (node (node (lf 14429905047) (lf 981901274113589332) (lf 14429905047) (lf 14429905047)) (node (lf 69823350956087) (lf 7453160220494521352200) (lf 69823350956087) (lf 69823350956087)) (node (lf 3514795) (lf 7305793463174249873470) (lf 3514795) (lf 3514795)) (lf 85770363502620)) (node (node (lf 4228112407) (lf 1103489669972656136) (lf 4228112407) (lf 4228112407)) (node (lf 180324806459400) (lf 7453151215494289850380) (lf 180324806459400) (lf 180324806459400)) (lf 3359035) (lf 98962757861428))) (node (node (node (lf 13221798021) (lf 100062672486454) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 1103489671583268896) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9224371956933029609626) (lf 720658406972850198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 918828891312324652)) (node (node (lf 3288473613) (lf 981890280339488832) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 138001460871230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056437) (lf 101165808074784) (lf 2056437) (lf 2056437)) (lf 819740897981153308)) (node (node (lf 1319049) (lf 117654858530902) (lf 1319049) (lf 1319049)) (node (lf 106115691421881) (lf 738665108900970504) (lf 106115691421881) (lf 106115691421881)) (lf 3244303) (lf 94566456180780)) (node (node (lf 10625612834976808796176) (lf 1130493675819008012) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13758980293) (lf 720652909414711308) (lf 13758980293) (lf 13758980293)) (lf 3211591) (lf 8043699249423435006004))) (node (node (node (lf 1188989885118226438) (lf 6711476282) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 103915460059301) (lf 137999716040740) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008928926708973726) (lf 101165136478230) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 105560230330375)) (node (node (lf 10403094675) (lf 123152013983816) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 16443490414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8121147479) (lf 882796790993518630) (lf 8121147479) (lf 8121147479)) (lf 85770363158556)) (node (node (lf 981871590655615114) (lf 123153758847072) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 855758700152225800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3277083) (lf 963864885371519020)) (node (node (lf 3422871587) (lf 1130488178797658132) (lf 3422871587) (lf 3422871587)) (node (lf 14966972615) (lf 122055186317324) (lf 14966972615) (lf 14966972615)) (lf 3490133) (lf 981883683269722164))))) (node (node (node (node (node (lf 155653) (lf 98962892423220) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 137998641790996) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 7305793435686459179020) (lf 1728595) (lf 1728595)) (lf 3440987)) (node (node (lf 614411) (lf 1008918473160097850) (lf 614411) (lf 614411)) (node (lf 95119165653132) (lf 1103486373450989606) (lf 95119165653132) (lf 95119165653132)) (node (lf 2883681) (lf 909828289865531414) (lf 2883681) (lf 2883681)) (lf 112159246549068)) (node (node (lf 1220629) (lf 8053932104) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 5903588682303826657288) (lf 12416639157) (lf 12416639157)) (node (lf 7986798679) (lf 909828290939273254) (lf 7986798679) (lf 7986798679)) (lf 864776897476165660)) (node (node (lf 18143888236557) (lf 8456552548) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 855785093397463048) (lf 55530505183301) (lf 55530505183301)) (lf 3178785) (lf 981879285223211052))) (node (node (node (lf 1597573) (lf 100064014319670) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 1130512368188047382) (lf 30239724199971) (lf 30239724199971)) (node (lf 186922681647124) (lf 7305649324896429572116) (lf 186922681647124) (lf 186922681647124)) (lf 3391859)) (node (node (lf 7526974222789667537028) (lf 123152416636986) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 138003608846378) (lf 12819226795) (lf 12819226795)) (node (lf 61029808136231) (lf 828753601236353050) (lf 61029808136231) (lf 61029808136231)) (lf 8456536075)) (node (node (lf 117108525670533) (lf 112157300392012) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559213) (lf 7453151213295266594824) (lf 12953559213) (lf 12953559213)) (node (lf 210015244697662) (lf 891820483057057840) (lf 210015244697662) (lf 210015244697662)) (lf 981870487385358364)) (node (node (lf 103914386137229) (lf 1130491476527284232) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630151028807) (lf 5534689831825006821388) (lf 56630151028807) (lf 56630151028807)) (lf 3244337) (lf 8264961099116549947444))) (node (node (node (lf 2483134469) (lf 954863183674900534) (lf 2483134469) (lf 2483134469)) (node (lf 1515685) (lf 1130512368456482842) (lf 1515685) (lf 1515685)) (node (lf 15034138836) (lf 101165002768404) (lf 15034138836) (lf 15034138836)) (lf 3441023)) (node (node (lf 1695883) (lf 918839885153534016) (lf 1695883) (lf 1695883)) (node (lf 12282405043) (lf 138001864130628) (lf 12282405043) (lf 12282405043)) (node (lf 69826438324327) (lf 747685502295261216) (lf 69826438324327) (lf 69826438324327)) (lf 774704904928591900)) (node (node (lf 1237141) (lf 1008922872817385556) (lf 1237141) (lf 1237141)) (node (lf 106115691372703) (lf 7305604282303086018568) (lf 106115691372703) (lf 106115691372703)) (lf 3227913) (lf 8043591158634331406380)) (node (node (lf 10671579287) (lf 134705073684488) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 6124994649384040972300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3244351) (lf 7822284277342989189172))) (node (node (node (lf 319495) (lf 100064014827574) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 138003608764448) (lf 94569476931722) (lf 94569476931722)) (node (lf 14832853149) (lf 6125057705276382412822) (lf 14832853149) (lf 14832853149)) (lf 94567328956460)) (node (node (lf 10805715085) (lf 105561170149440) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 138001863524420) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023603) (lf 7453376406470775062560) (lf 2023603) (lf 2023603)) (lf 819740900933943324)) (node (node (lf 32437673631771) (lf 117655798104150) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115624304800) (lf 7010510420318724866056) (lf 106115624304800) (lf 106115624304800)) (lf 3195157) (lf 864785694911365164)) (node (node (lf 10805813393) (lf 138001058463756) (lf 10805813393) (lf 10805813393)) (node (lf 14832738445) (lf 828752500785184780) (lf 14832738445) (lf 14832738445)) (lf 3424585) (lf 918833288486420532)))) (node (node (node (node (lf 548871) (lf 98964100431924) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 137998642298900) (lf 55528894275619) (lf 55528894275619)) (node (lf 5839151171) (lf 675621315348185108) (lf 5839151171) (lf 5839151171)) (lf 3440993)) (node (node (lf 1663115) (lf 1008922871206674490) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 1103490771497566246) (lf 1433647) (lf 1433647)) (node (lf 1843423) (lf 7305793441184017317910) (lf 1843423) (lf 1843423)) (lf 1008923973335646294)) (node (node (lf 10182981046450943836164) (lf 954875278302806092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 828739306377019400) (lf 1515703) (lf 1515703)) (node (lf 25233924214) (lf 999906880556400678) (lf 25233924214) (lf 25233924214)) (lf 85770363273244)) (node (node (lf 1279039888305635340) (lf 8456585318) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926090784102505085681668) (lf 122058139828232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3309861) (lf 94564845912108))) (node (node (node (lf 1204363) (lf 864791190724673590) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 138003608682518) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295802005) (lf 7231871355800711905300) (lf 14295802005) (lf 14295802005)) (lf 3408249)) (node (node (lf 253963) (lf 8053882938) (lf 253963) (lf 253963)) (node (lf 35737416605713) (lf 134703328297008) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449960523) (lf 7305676349792728727578) (lf 7449960523) (lf 7449960523)) (lf 9060679782)) (node (node (lf 1237015) (lf 112158642585676) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 5903633718300100444168) (lf 12684992669) (lf 12684992669)) (node (lf 3219847) (lf 909835981346619440) (lf 3219847) (lf 3219847)) (lf 981870489130188828)) (node (node (lf 8117414157133615890572) (lf 1130494775062216712) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768159698950) (lf 6124985642184786214924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3391797) (lf 819754096684089396))) (node (node (node (lf 4630814725) (lf 981884781036519478) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 137999044952090) (lf 1400875) (lf 1400875)) (node (lf 1558295504352788506) (lf 999907978860085268) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 116557292929035)) (node (node (lf 1433759) (lf 954868682172563520) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 16443490488) (lf 12282388627) (lf 12282388627)) (node (lf 13503516619794991923246) (lf 828755800662294560) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 7527082315773431414812)) (node (node (lf 1237129) (lf 116556689080404) (lf 1237129) (lf 1237129)) (node (lf 105565935485086) (lf 828750301493461000) (lf 105565935485086) (lf 105565935485086)) (lf 3178765) (lf 819749697295401004)) (node (node (lf 14966579351) (lf 1103463281961631756) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 999881590043754508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3408193) (lf 864790092555223092))) (node (node (node (lf 1368199) (lf 981890277923356730) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 137999715532836) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832804045) (lf 999889287296352278) (lf 14832804045) (lf 14832804045)) (lf 94567329153068)) (node (node (lf 1204243) (lf 105561572851776) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 138003609075782) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859795) (lf 7305676355290286866468) (lf 1859795) (lf 1859795)) (lf 864776894657544220)) (node (node (lf 85231410240267290920763402) (lf 119854821310554) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 999890385868472328) (lf 4765294659) (lf 4765294659)) (lf 3227927) (lf 918828888695078956)) (node (node (lf 12953329809) (lf 1130512367516958732) (lf 12953329809) (lf 12953329809)) (node (lf 7449731147) (lf 7305658327697637818380) (lf 7449731147) (lf 7449731147)) (lf 3244363) (lf 954862085102796852)))) (node (node (node (node (lf 286739) (lf 100060390441014) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 1130494776001740822) (lf 11611185315) (lf 11611185315)) (node (lf 14295916691) (lf 999883789603913748) (lf 14295916691) (lf 14295916691)) (lf 3359079)) (node (node (lf 81000834017446539126980612) (lf 116556688949306) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 138003608813606) (lf 7449485359) (lf 7449485359)) (node (lf 1843361) (lf 999907978994302998) (lf 1843361) (lf 1843361)) (lf 123154362843232)) (node (node (lf 14295408787) (lf 963882477557563468) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 999876092217098248) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 909818391576526886) (lf 2056413) (lf 2056413)) (lf 8265096193911231774748)) (node (node (lf 88521223397517) (lf 1130480481410842632) (lf 88521223397517) (lf 88521223397517)) (node (lf 954875284410613892) (lf 7453340364479616499720) (lf 954875284410613892) (lf 954875284410613892)) (lf 3260711) (lf 94565114363948))) (node (node (node (lf 1597603) (lf 100062269603894) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 1130494776270176282) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14967038151) (lf 828755799856988180) (lf 14967038151) (lf 14967038151)) (lf 3506553)) (node (node (lf 81605370723245044590002182) (lf 8456585274) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369129474381430800) (lf 138002265882672) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7181262891) (lf 7305793443383040573466) (lf 7181262891) (lf 7181262891)) (lf 8456585227)) (node (node (lf 10256777044239291965446) (lf 963886876946251860) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356244527) (lf 828744803935240200) (lf 35738356244527) (lf 35738356244527)) (node (lf 3293443) (lf 909835988728627270) (lf 3293443) (lf 3293443)) (lf 85768752889884)) (node (node (lf 4228128799) (lf 134702523547656) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 7010429357724455305228) (lf 40136939708425) (lf 40136939708425)) (lf 3359031) (lf 954862082686664756))) (node (node (node (lf 11074117765) (lf 1008906378800791606) (lf 11074117765) (lf 11074117765)) (node (lf 58827831861283) (lf 137999447097376) (lf 58827831861283) (lf 58827831861283)) (node (lf 122610245001371) (lf 7305604289999667413014) (lf 122610245001371) (lf 122610245001371)) (lf 85771235967004)) (node (node (lf 1187857) (lf 981890278594658368) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 1130512370872401982) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 811059) (lf 855785095008075808) (lf 811059) (lf 811059)) (lf 810733701679185948)) (node (node (lf 1319061) (lf 981902374564741206) (lf 1319061) (lf 1319061)) (node (lf 35738356162593) (lf 7453205256490795139080) (lf 35738356162593) (lf 35738356162593)) (lf 3293453) (lf 94564711350316)) (node (node (lf 53328528793629) (lf 1130488178260787212) (lf 53328528793629) (lf 53328528793629)) (node (lf 1679437) (lf 7305604284502109274124) (lf 1679437) (lf 1679437)) (lf 3547567) (lf 98964502806580))) (node (node (node (lf 9740205138888510980100) (lf 112155286896698) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1103490771363348516) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245099679) (lf 999890386807996438) (lf 122610245099679) (lf 122610245099679)) (lf 7114014727)) (node (node (lf 1812127763) (lf 112158239719496) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 138003609108554) (lf 135802505322647) (lf 135802505322647)) (node (lf 2007221) (lf 828755801064947750) (lf 2007221) (lf 2007221)) (lf 85768618328092)) (node (node (lf 120407060603027) (lf 119855224012890) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 7305676339897124077576) (lf 13624713411) (lf 13624713411)) (lf 3162395) (lf 954857686116761644)) (node (node (lf 2617548835) (lf 138003608600588) (lf 2617548835) (lf 2617548835)) (node (lf 1827023) (lf 101164465389580) (lf 1827023) (lf 1827023)) (lf 3375445) (lf 8265123228703135580212)))) (node (node (node (node (lf 1106053) (lf 100062269489206) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1130507970141470742) (lf 11611185285) (lf 11611185285)) (node (lf 14698569923) (lf 828750302298767380) (lf 14698569923) (lf 14698569923)) (lf 3285391)) (node (node (lf 112710479093893) (lf 119853881704506) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 1130507971483648042) (lf 4228243495) (lf 4228243495)) (node (lf 6778806341) (lf 7231844337501482516506) (lf 6778806341) (lf 6778806341)) (lf 9060565092)) (node (node (lf 14295474325) (lf 1008918473428697164) (lf 14295474325) (lf 14295474325)) (node (lf 1414164371814629402) (lf 6124985639985762959368) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810621) (lf 7305766430581369323562) (lf 1810621) (lf 1810621)) (lf 954848891365916700)) (node (node (lf 103914386186381) (lf 1130485978969063432) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 999906878543134728) (lf 1630279) (lf 1630279)) (lf 3195179) (lf 819754092120686644))) (node (node (node (lf 1409359877) (lf 918834386655871030) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 1130507970409906202) (lf 12416508041) (lf 12416508041)) (node (lf 9076798001593970114710) (lf 81371242823700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3416479)) (node (node (lf 1433745) (lf 8265060184905422045248) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 16845226032) (lf 3557187603) (lf 3557187603)) (node (lf 876589) (lf 828752502127362080) (lf 876589) (lf 876589)) (lf 8043555121041219354652)) (node (node (lf 118209782145171) (lf 981901275053113428) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576148527) (lf 999881589775319048) (lf 34638576148527) (lf 34638576148527)) (lf 3547567) (lf 85769021341724)) (node (node (lf 10805829787) (lf 1103490769484300296) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 999880490532110348) (lf 1663051) (lf 1663051)) (lf 3391803) (lf 98963160514612))) (node (node (node (lf 7231862348606289805445) (lf 100063612010550) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 1103490771094913056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9224362949183415074970) (lf 828750302432985110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 954857688331354156)) (node (node (lf 2214731785) (lf 1008911876358930496) (lf 2214731785) (lf 2214731785)) (node (lf 9002839869819446395028) (lf 1103490773510832196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2007251) (lf 7305793446681575456800) (lf 2007251) (lf 2007251)) (lf 7084369465202851627036)) (node (node (lf 1515681) (lf 117655798054998) (lf 1515681) (lf 1515681)) (node (lf 106115691421857) (lf 7010501413119470108680) (lf 106115691421857) (lf 106115691421857)) (lf 3260687) (lf 8043645201829859950636)) (node (node (lf 10625756950164884652048) (lf 1130494775330652172) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14832738507) (lf 828750301761896460) (lf 14832738507) (lf 14832738507)) (lf 3227975) (lf 8265060178308352278580))) (node (node (node (lf 1122437) (lf 7114129466) (lf 1122437) (lf 1122437)) (node (lf 95119232770189) (lf 1130496976098770982) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008928926708908190) (lf 882787994900496406) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 112159246352456)) (node (node (lf 14161191059) (lf 123152416637000) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 16846143598) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8121147447) (lf 891803990382477350) (lf 8121147447) (lf 8121147447)) (lf 864776895194464284)) (node (node (lf 981870491076804746) (lf 123153356243040) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1613893) (lf 882780298319101960) (lf 1613893) (lf 1613893)) (lf 3375389) (lf 981879283478380588)) (node (node (lf 11208532131) (lf 1130491477332590612) (lf 11208532131) (lf 11208532131)) (node (lf 1695949) (lf 882806691430170636) (lf 1695949) (lf 1695949)) (lf 3539285) (lf 1008905279289163828))))) (node (node (node (node (node (lf 286725) (lf 98963160858676) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1130507970007253012) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 6124994653782087483412) (lf 5839167571) (lf 5839167571)) (lf 3490139)) (node (node (lf 1155211) (lf 112156897542202) (lf 1155211) (lf 1155211)) (node (lf 103365704237196) (lf 1130507971215212582) (lf 103365704237196) (lf 103365704237196)) (node (lf 23623114784) (lf 101165136986134) (lf 23623114784) (lf 23623114784)) (lf 112158642372615)) (node (node (lf 29139004465171) (lf 8456585288) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639157) (lf 6124949611188743929864) (lf 12416639157) (lf 12416639157)) (node (lf 7986798647) (lf 122058140074022) (lf 7986798647) (lf 7986798647)) (lf 864776898415689756)) (node (node (lf 15944730714125) (lf 8053932132) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 882806691161735176) (lf 55531042054213) (lf 55531042054213)) (lf 3211553) (lf 1008900881242652716))) (node (node (node (lf 1204359) (lf 864791188845625398) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 1103492969447112726) (lf 56628540137507) (lf 56628540137507)) (node (lf 1531270608053633044) (lf 6272640663966070390804) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3473779)) (node (node (lf 7527046280383705464964) (lf 123153356161082) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 138000118693930) (lf 12819226791) (lf 12819226791)) (node (lf 13208400242012121219142) (lf 7231871359099246788634) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9329164388)) (node (node (lf 117110136348821) (lf 112158239916108) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559197) (lf 999880490263674888) (lf 12953559197) (lf 12953559197)) (node (lf 3162371) (lf 909834881834975280) (lf 3162371) (lf 3162371)) (lf 981870487519576092)) (node (node (lf 8117414157133615939732) (lf 1103472077786349576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687899719) (lf 5682263784414951669772) (lf 56630687899719) (lf 56630687899719)) (lf 3260721) (lf 819754094939258932))) (node (node (node (lf 4630618117) (lf 954863185017077814) (lf 4630618117) (lf 4630618117)) (node (lf 1351817) (lf 1103492969715548186) (lf 1351817) (lf 1351817)) (node (lf 1794139) (lf 7453367392674450538516) (lf 1794139) (lf 1794139)) (lf 3506559)) (node (node (lf 1302663) (lf 918839885556187200) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 134703463465030) (lf 12148170915) (lf 12148170915)) (node (lf 61030076833871) (lf 828753601639006240) (lf 61030076833871) (lf 61030076833871)) (lf 6715425576528734748700)) (node (node (lf 10805764233) (lf 1008922873220038740) (lf 10805764233) (lf 10805764233)) (node (lf 864796144030826654) (lf 7453178234893030866952) (lf 864796144030826654) (lf 864796144030826654)) (lf 3260681) (lf 810742497637990444)) (node (node (lf 12819095707) (lf 138003608567816) (lf 12819095707) (lf 12819095707)) (node (lf 99740291179273090748661770) (lf 828744804203675660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3277119) (lf 8043645206227906461748))) (node (node (node (lf 581639) (lf 105557948629050) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 137999447605280) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101305045) (lf 738672805482364950) (lf 15101305045) (lf 15101305045)) (lf 94567060553772)) (node (node (lf 1187981) (lf 105561572802624) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 1103492972668338246) (lf 34638307581975) (lf 34638307581975)) (node (lf 2056419) (lf 828753601907441700) (lf 2056419) (lf 2056419)) (lf 819740901202378780)) (node (node (lf 32437539397651) (lf 117656200757334) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115624272032) (lf 7231871349203642138632) (lf 106115624272032) (lf 106115624272032)) (lf 3227925) (lf 94564711465004)) (node (node (lf 12953329821) (lf 1130507969470382092) (lf 12953329821) (lf 12953329821)) (node (lf 990904631520952460) (lf 747674507178983436) (lf 990904631520952460) (lf 990904631520952460)) (lf 3457353) (lf 8265096207105371308084)))) (node (node (node (node (lf 155659) (lf 98964503085108) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 1130488178931875862) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430150867) (lf 6125012668180596998164) (lf 14430150867) (lf 14430150867)) (lf 3490145)) (node (node (lf 1155085) (lf 116554944118842) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1130512369261789222) (lf 3288719403) (lf 3288719403)) (node (lf 15101321377) (lf 7453367393773962166294) (lf 15101321377) (lf 15101321377)) (lf 117657073123414)) (node (node (lf 10182981059645553156114) (lf 954875279242330188) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12953526453) (lf 7231754255613330292744) (lf 12953526453) (lf 12953526453)) (node (lf 25233924214) (lf 882796793812254758) (lf 25233924214) (lf 25233924214)) (lf 918820092602056732)) (node (node (lf 1279038238836817932) (lf 8456700006) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 101164197462024) (lf 117111747289283) (lf 117111747289283)) (lf 3162407) (lf 94565114347564))) (node (node (node (lf 1597579) (lf 864791191127326774) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 137998776516630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9003002017000365523092) (lf 7453232284685629177876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3424633)) (node (node (lf 385055) (lf 8456536122) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 134703462531120) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449960491) (lf 882790193923751962) (lf 7449960491) (lf 7449960491)) (lf 8053932043)) (node (node (lf 10256632915856606773254) (lf 112158239965260) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864795044384964764) (lf 6124994647185017716744) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907)) (lf 1008892085149630492)) (node (node (lf 1302559) (lf 1130496974085505032) (lf 1302559) (lf 1302559)) (node (lf 963883583311200390) (lf 6272559594774731063308) (lf 963883583311200390) (lf 963883583311200390)) (lf 3424565) (lf 864790088797077556))) (node (node (node (lf 9463472261) (lf 981884781170737206) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 1130493677161185312) (lf 32438747504683) (lf 32438747504683)) (node (lf 122610379350171) (lf 909808495971876884) (lf 122610379350171) (lf 122610379350171)) (lf 774704907143184412)) (node (node (lf 1695903) (lf 954868682575216704) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 16846143672) (lf 1482805) (lf 1482805)) (node (lf 974931) (lf 101165807566880) (lf 974931) (lf 974931)) (lf 7822230220953321111580)) (node (node (lf 1515671) (lf 116556286476372) (lf 1515671) (lf 1515671)) (node (lf 864796144030826654) (lf 7010483398720960593928) (lf 864796144030826654) (lf 864796144030826654)) (lf 3195149) (lf 864785690750566444)) (node (node (lf 14966841503) (lf 1130484879725854732) (lf 14966841503) (lf 14966841503)) (node (lf 927853687049044106) (lf 675616917301673996) (lf 927853687049044106) (lf 927853687049044106)) (lf 3440961) (lf 864790092957876276))) (node (node (node (lf 1630343) (lf 105559827677242) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 138001058660388) (lf 3288703019) (lf 3288703019)) (node (lf 14832803997) (lf 828753600967917590) (lf 14832803997) (lf 14832803997)) (lf 1008905281637974068)) (node (node (lf 1543675923) (lf 105561572966464) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 134703462858822) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728691) (lf 101166076002340) (lf 1728691) (lf 1728691)) (lf 918820090991296540)) (node (node (lf 85232590831888008332066826) (lf 119855223963738) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 747672312316477448) (lf 5033730115) (lf 5033730115)) (lf 3277079) (lf 918828889097732140)) (node (node (lf 15101075617) (lf 1103492968776024076) (lf 15101075617) (lf 15101075617)) (node (lf 7449731143) (lf 7453232280287582666764) (lf 7449731143) (lf 7449731143)) (lf 3260747) (lf 954862085505450036)))) (node (node (node (node (lf 548883) (lf 918834384642457654) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 1130496975025029142) (lf 12148056227) (lf 12148056227)) (node (lf 14698602707) (lf 6125039689778361270292) (lf 14698602707) (lf 14698602707)) (lf 3457383)) (node (node (lf 95118293082253) (lf 117654455763002) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 137999850258470) (lf 3154468903) (lf 3154468903)) (node (lf 6913040483) (lf 6051252716781923729434) (lf 6913040483) (lf 6913040483)) (lf 123154362990688)) (node (node (lf 117108525670547) (lf 963882478899740748) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576115755) (lf 630578722004631560) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056381) (lf 101166478655530) (lf 2056381) (lf 2056381)) (lf 954848889621086236)) (node (node (lf 103914654638235) (lf 1103463281693196296) (lf 103914654638235) (lf 103914654638235)) (node (lf 112163408068740) (lf 855758703373565960) (lf 112163408068740) (lf 112163408068740)) (lf 3309863) (lf 94566456541228))) (node (node (node (lf 7158066364012550996100) (lf 100062672257078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 1130496975293464602) (lf 12416508069) (lf 12416508069)) (node (lf 14967038103) (lf 7231889370199221420052) (lf 14967038103) (lf 14967038103)) (lf 3539321)) (node (node (lf 1187979) (lf 8456699962) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 16443490352) (lf 1466419) (lf 1466419)) (node (lf 61030076604459) (lf 7453376403172240179226) (lf 61030076604459) (lf 61030076604459)) (lf 9329164394)) (node (node (lf 84023517546408279781031942) (lf 8265123246295321624660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 7231799291609604079624) (lf 69823350956091) (lf 69823350956091)) (node (lf 3318163) (lf 122059079745606) (lf 3318163) (lf 3318163)) (lf 85769021325340)) (node (node (lf 2080595991) (lf 138001058430984) (lf 2080595991) (lf 2080595991)) (node (lf 180324806475844) (lf 7231790286609372577804) (lf 180324806475844) (lf 180324806475844)) (lf 3424567) (lf 981883680853540916))) (node (node (node (lf 13221601413) (lf 1008906379203444790) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 138001058627616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9224371956933029675210) (lf 6051252714582900473878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 819749699509993516)) (node (node (lf 1140957193) (lf 981890278997311552) (lf 1140957193) (lf 1140957193)) (node (lf 169328347742228) (lf 1130514569895690302) (lf 169328347742228) (lf 169328347742228)) (node (lf 679987) (lf 882806692772347936) (lf 679987) (lf 679987)) (lf 810733702887145500)) (node (node (lf 1220745) (lf 1008923970986836054) (lf 1220745) (lf 1220745)) (node (lf 175926223028272) (lf 999887087333539848) (lf 175926223028272) (lf 175926223028272)) (lf 3162383) (lf 94564845568044)) (node (node (lf 53330676293661) (lf 1103469879031496716) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 6051252709085342334988) (lf 42336231399437) (lf 42336231399437)) (lf 3195205) (lf 7822338320538517733428))) (node (node (node (lf 9740205138888510980100) (lf 116553870278714) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288703013) (lf 1130514568150859812) (lf 3288703013) (lf 3288703013)) (node (lf 1008928926708973774) (lf 828755799991205910) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 7114014731)) (node (node (lf 3422740499) (lf 112158642372680) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 134703731294282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523817079) (lf 765703203500408870) (lf 8523817079) (lf 8523817079)) (lf 85769020981276)) (node (node (lf 711654513434574986) (lf 123152416669792) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 7453250292487068925960) (lf 13624729795) (lf 13624729795)) (lf 3195163) (lf 8043744281021662281772)) (node (node (lf 2885984291) (lf 137998105427980) (lf 2885984291) (lf 2885984291)) (node (lf 13893198023) (lf 882782497342357516) (lf 13893198023) (lf 13893198023)) (lf 3391829) (lf 981883681524891700)))) (node (node (node (node (lf 1138821) (lf 100062403706934) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 1103489670912180246) (lf 12148056197) (lf 12148056197)) (node (lf 14698569875) (lf 7453205263087864905748) (lf 14698569875) (lf 14698569875)) (lf 3309935)) (node (node (lf 112711552835717) (lf 119854821228602) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 1130511270018580522) (lf 7449468967) (lf 7449468967)) (node (lf 6778806309) (lf 7305631313796454940698) (lf 6778806309) (lf 6778806309)) (lf 9329000548)) (node (node (lf 12147925125) (lf 1008918473831350348) (lf 12147925125) (lf 12147925125)) (node (lf 1414164371814563866) (lf 666607514862911496) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 137455329837244) (lf 107764488110128) (lf 137455329837244) (lf 137455329837244)) (lf 963856088875843612)) (node (node (lf 88521223348365) (lf 1103466580228128776) (lf 88521223348365) (lf 88521223348365)) (node (lf 47833655337027) (lf 7453376393276635529224) (lf 47833655337027) (lf 47833655337027)) (lf 3244331) (lf 7084369478396991160372))) (node (node (node (lf 2483101701) (lf 918834387998048310) (lf 2483101701) (lf 2483101701)) (node (lf 1515687) (lf 1103489671180615706) (lf 1515687) (lf 1515687)) (node (lf 1761493) (lf 882806691967041556) (lf 1761493) (lf 1761493)) (lf 3359103)) (node (node (lf 1695889) (lf 918839883811356736) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 134702926594110) (lf 3959873587) (lf 3959873587)) (node (lf 827469) (lf 7010501426313609642016) (lf 827469) (lf 827469)) (lf 8264916049926136627228)) (node (node (lf 7896026205551422750854) (lf 981901275455766612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 675614718278418440) (lf 69823216705591) (lf 69823216705591)) (lf 3383707) (lf 85769960898588)) (node (node (lf 10805829783) (lf 1130512367248523272) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 666609718046916620) (lf 58829979623499) (lf 58829979623499)) (lf 3440955) (lf 98964100038708))) (node (node (node (lf 1105927) (lf 100064014663734) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 1130512368859136032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101305051) (lf 7231844335302459260950) (lf 15101305051) (lf 15101305051)) (lf 963864887586111532)) (node (node (lf 3288473609) (lf 1008911876761583680) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 134705074176068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2007219) (lf 7453367399271520305184) (lf 2007219) (lf 2007219)) (lf 7822239228152575868956)) (node (node (lf 1515657) (lf 117656200708182) (lf 1515657) (lf 1515657)) (node (lf 106115691389089) (lf 7453223270889304653832) (lf 106115691389089) (lf 106115691389089)) (lf 3293455) (lf 8265006130714777223212)) (node (node (lf 87046201075363972919820304) (lf 1130496974353940492) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758980237) (lf 7231844329804901122060) (lf 13758980237) (lf 13758980237)) (lf 3260743) (lf 918833286741590068))) (node (node (node (lf 106507) (lf 8456306746) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 137999849750566) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008928926440472734) (lf 891795194289455126) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 9060515912)) (node (node (lf 10403111059) (lf 7114358856) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 5460866824533992112136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523800679) (lf 855785095410728998) (lf 8523800679) (lf 8523800679)) (lf 7527136358968959959068)) (node (node (lf 981871590588432522) (lf 123153758896224) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734143692867) (lf 891787497708060680) (lf 46734143692867) (lf 46734143692867)) (lf 3391773) (lf 981879283612598316)) (node (node (lf 11476967587) (lf 1130493676355878932) (lf 11476967587) (lf 11476967587)) (node (lf 1843405) (lf 891813890684928012) (lf 1843405) (lf 1843405)) (lf 3359063) (lf 1008905279691817012))))) (node (node (node (node (node (lf 548869) (lf 98964100382772) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1103489670777962516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 6272568606372032331796) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 1269899) (lf 112157300195386) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 1103489671985922086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 23623114784) (lf 7305766419586253045782) (lf 23623114784) (lf 23623114784)) (lf 1008922873824018516)) (node (node (lf 46732801187861) (lf 8265096220299510841420) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 6272523563778688778248) (lf 12953526455) (lf 12953526455)) (node (lf 16577650871) (lf 101166210727974) (lf 16577650871) (lf 16577650871)) (lf 864776898818342940)) (node (node (lf 18143888187405) (lf 8456585316) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530236715013) (lf 891813890416492552) (lf 55530236715013) (lf 55530236715013)) (lf 3244321) (lf 1008900881376870444))) (node (node (node (lf 1335431) (lf 7822284278442500816950) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 1130514567211335702) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 186922681532436) (lf 747678905225494548) (lf 186922681532436) (lf 186922681532436)) (lf 3252619)) (node (node (lf 253969) (lf 6845923386) (lf 253969) (lf 253969)) (node (lf 104465350082726) (lf 16845832240) (lf 104465350082726) (lf 104465350082726)) (node (lf 13208400242012121219110) (lf 7305658335394219212826) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 7114375179)) (node (node (lf 117110136283269) (lf 112158642569292) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 666607519023661064) (lf 12685058221) (lf 12685058221)) (node (lf 3187075) (lf 122058944577584) (lf 3187075) (lf 3187075)) (lf 981870487788011548)) (node (node (lf 8117414157133615939724) (lf 1130493675550572552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 5903624713299868942348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3309873) (lf 819754095341912116))) (node (node (node (lf 2483200005) (lf 963870382929657910) (lf 2483200005) (lf 2483200005)) (node (lf 1515657) (lf 1130514567479771162) (lf 1515657) (lf 1515657)) (node (lf 190221619183690) (lf 999906879348441108) (lf 190221619183690) (lf 190221619183690)) (lf 3539327)) (node (node (lf 1433735) (lf 954868680830386240) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 138001998348358) (lf 12148170899) (lf 12148170899)) (node (lf 61030076833839) (lf 7231871362397781671968) (lf 61030076833839) (lf 61030076833839)) (lf 810733698726395932)) (node (node (lf 1319063) (lf 116555346903124) (lf 1319063) (lf 1319063)) (node (lf 105565935550638) (lf 6051252706886319079432) (lf 105565935550638) (lf 105565935550638)) (lf 3293449) (lf 810742498040643628)) (node (node (lf 14966579355) (lf 134699302109192) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 7231799293808627335180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3350935) (lf 864790091213045812))) (node (node (node (lf 1122439) (lf 918839882200645690) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1130494776941264932) (lf 1417261) (lf 1417261)) (node (lf 15101305037) (lf 7231862349700968775702) (lf 15101305037) (lf 15101305037)) (lf 94567328989228)) (node (node (lf 1187977) (lf 105560230641728) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578662) (lf 1130514570432561222) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056403) (lf 7305658340891777351716) (lf 2056403) (lf 2056403)) (lf 819740902141902876)) (node (node (lf 50031738724379) (lf 1008926171352268890) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115490054304) (lf 7305658325498614562824) (lf 106115490054304) (lf 106115490054304)) (lf 3162391) (lf 94565114118188)) (node (node (lf 15100813469) (lf 1103489670241091596) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 828753600296828940) (lf 1695823) (lf 1695823)) (lf 3162443) (lf 954862083760619572)))) (node (node (node (node (lf 286731) (lf 98964503199796) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 1130491477466808342) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698586323) (lf 693635709696950292) (lf 14698586323) (lf 14698586323)) (lf 3514795)) (node (node (lf 80999653353768227677749252) (lf 116555346772026) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1130514568285077542) (lf 3288719399) (lf 3288719399)) (node (lf 15101321377) (lf 999906879482658838) (lf 15101321377) (lf 15101321377)) (lf 1008926172627337306)) (node (node (lf 10182981059645083369476) (lf 954875279644983372) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 7305541231908302716936) (lf 12953526453) (lf 12953526453)) (node (lf 3080313) (lf 7453376409769309945894) (lf 3080313) (lf 3080313)) (lf 918820093004709916)) (node (node (lf 1279039888305586188) (lf 8456700010) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 7231979435594699227144) (lf 117111747289221) (lf 117111747289221)) (lf 3211559) (lf 94566053871660))) (node (node (node (lf 1335443) (lf 864791192066850870) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 1130491477735243802) (lf 12282290339) (lf 12282290339)) (node (lf 1761367) (lf 747678909386244116) (lf 1761367) (lf 1761367)) (lf 3449251)) (node (node (lf 647199) (lf 7114375226) (lf 647199) (lf 647199)) (node (lf 1369129474381430828) (lf 138001997414448) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7181459531) (lf 891813891624452122) (lf 7181459531) (lf 7181459531)) (lf 9329115242)) (node (node (lf 10256777031044682629126) (lf 112158642618444) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 6272568599774962565128) (lf 1564735) (lf 1564735)) (node (lf 3252619) (lf 122058945527876) (lf 3252619) (lf 3252619)) (lf 1008892085552283676)) (node (node (lf 2214846491) (lf 134699301601288) (lf 2214846491) (lf 2214846491)) (node (lf 113263053914246) (lf 666609713886167052) (lf 113263053914246) (lf 113263053914246)) (lf 3506485) (lf 98960878813236))) (node (node (node (lf 11074084997) (lf 981884781439172662) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 1130494776672829472) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510733373595) (lf 828747003898052630) (lf 121510733373595) (lf 121510733373595)) (lf 954848891969896476)) (node (node (lf 1695919) (lf 963875880085143616) (lf 1695919) (lf 1695919)) (node (lf 169328347856932) (lf 16845832302) (lf 169328347856932) (lf 169328347856932)) (node (lf 974899) (lf 882793492458635296) (lf 974899) (lf 974899)) (lf 8043591149838238384156)) (node (node (lf 10805747849) (lf 116556689129556) (lf 10805747849) (lf 10805747849)) (node (lf 105015575691422) (lf 7231844327605877866504) (lf 105015575691422) (lf 105015575691422)) (lf 3244301) (lf 94562832302124)) (node (node (lf 8191210140627843104918) (lf 1103464381473275916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 981897982156300426) (lf 6125012663782550487052) (lf 981897982156300426) (lf 981897982156300426)) (lf 3506497) (lf 98962757976116))) (node (node (node (lf 1122313) (lf 105560230330426) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1130507971080994852) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738461) (lf 7231871356900223533078) (lf 14832738461) (lf 14832738461)) (lf 98962757812235)) (node (node (lf 1812111379) (lf 112156897542216) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 138001997742150) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224480056518695862450) (lf 891802890870849572) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954848888547131420)) (node (node (lf 85232590957989897410068490) (lf 119853881802842) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 765686706665242632) (lf 5033746499) (lf 5033746499)) (lf 3293463) (lf 918828890037256236)) (node (node (lf 8265006124671624773776) (lf 1130514566540247052) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695947) (lf 999890386136907788) (lf 1695947) (lf 1695947)) (lf 3293515) (lf 963869283015376948)))) (node (node (node (node (lf 548899) (lf 954863182198292534) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 137998776008726) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430134467) (lf 6272613642368306118676) (lf 14430134467) (lf 14430134467)) (lf 3162479)) (node (node (lf 112711552868493) (lf 117654858416186) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 138000118186026) (lf 4228243499) (lf 4228243499)) (node (lf 7181492323) (lf 6125039693076896153626) (lf 7181492323) (lf 7181492323)) (lf 6845923339)) (node (node (lf 117110136283283) (lf 8265123241897275113548) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 5534689829625983565832) (lf 34638576050203) (lf 34638576050203)) (node (lf 2007261) (lf 882806693443436586) (lf 2007261) (lf 2007261)) (lf 954848890023739420)) (node (node (lf 86322065875085) (lf 1130484879457419272) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 7305793433487435923464) (lf 116561454579844) (lf 116561454579844)) (lf 3326247) (lf 94566053920812))) (node (node (node (lf 1089541) (lf 100064014434358) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 137999044444186) (lf 11208532105) (lf 11208532105)) (node (lf 14430036119) (lf 882786895388868628) (lf 14430036119) (lf 14430036119)) (lf 3187075)) (node (node (lf 1187975) (lf 105559827742784) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 16846143536) (lf 3691421747) (lf 3691421747)) (node (lf 876645) (lf 6125057710773940551712) (lf 876645) (lf 876645)) (lf 774704901707366428)) (node (node (lf 12282159251) (lf 981901273710936148) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 7305586267904576503816) (lf 35738356211759) (lf 35738356211759)) (node (lf 3449251) (lf 108864000081990) (lf 3449251) (lf 3449251)) (lf 85769960849436)) (node (node (lf 4228112411) (lf 1130507969201946632) (lf 4228112411) (lf 4228112411)) (node (lf 1477220814650114056) (lf 7305577262904345001996) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3522871) (lf 1008905279020417076))) (node (node (node (lf 13221666949) (lf 1008906380142968886) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1130507970812559392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675162) (lf 6125039690877872898070) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 94567328596012)) (node (node (lf 2214731789) (lf 981890279936835648) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 138003609010238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1666396739890462770) (lf 891813892027105312) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 810733703289798684)) (node (node (lf 1515669) (lf 117654590095446) (lf 1515669) (lf 1515669)) (node (lf 175926223028256) (lf 720650714552205320) (lf 175926223028256) (lf 175926223028256)) (lf 3211535) (lf 94565114003500)) (node (node (lf 53330676293649) (lf 1130491476795719692) (lf 53330676293649) (lf 53330676293649)) (node (lf 5167996941) (lf 6125039685380314759180) (lf 5167996941) (lf 5167996941)) (lf 3162439) (lf 7896125296833490157620))) (node (node (node (lf 1188989884648439812) (lf 117653516124218) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3288702989) (lf 138003608797220) (lf 3288702989) (lf 3288702989)) (node (lf 8265145767599913156766) (lf 7231889371298733047830) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9329000506)) (node (node (lf 5570224147) (lf 116554944118856) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 138002266177610) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8121147495) (lf 101166210220070) (lf 8121147495) (lf 8121147495)) (lf 85769960505372)) (node (node (lf 8043492070650799079562) (lf 123153356193888) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 101164196954120) (lf 15235342531) (lf 15235342531)) (lf 3244315) (lf 963864884968865836)) (node (node (lf 2886000675) (lf 1130485979774369812) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 891789696731316236) (lf 14966972619) (lf 14966972619)) (lf 3424597) (lf 981883682867068980)))) (node (node (node (node (lf 1204357) (lf 100062672142390) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 1130511268676403222) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1744981) (lf 999887088138846228) (lf 1744981) (lf 1744981)) (lf 3482023)) (node (node (lf 112711552966797) (lf 119855223881786) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 1130512369530224682) (lf 7449600047) (lf 7449600047)) (node (lf 6778560549) (lf 828752501724708890) (lf 6778560549) (lf 6778560549)) (lf 9060679780)) (node (node (lf 14295408773) (lf 1008918474770874444) (lf 14295408773) (lf 14295408773)) (node (lf 1414162721943142426) (lf 828743704423596040) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 210015244697710) (lf 108863999754288) (lf 210015244697710) (lf 210015244697710)) (lf 963856089278496796)) (node (node (lf 103914654638221) (lf 1130488177992351752) (lf 103914654638221) (lf 103914654638221)) (node (lf 56629748359235) (lf 999907978054778888) (lf 56629748359235) (lf 56629748359235)) (lf 3178801) (lf 7822239241346715402292))) (node (node (node (lf 4630585349) (lf 8265096208204882935862) (lf 4630585349) (lf 4630585349)) (node (lf 1368201) (lf 1130511268944838682) (lf 1368201) (lf 1368201)) (node (lf 1843415) (lf 891813891221798932) (lf 1843415) (lf 1843415)) (lf 3383707)) (node (node (lf 1302667) (lf 918839883945574464) (lf 1302667) (lf 1302667)) (node (lf 3959840803) (lf 138001461477438) (lf 3959840803) (lf 3959840803)) (node (lf 827437) (lf 7231862355198526914592) (lf 827437) (lf 827437)) (lf 774704904525938716)) (node (node (lf 10805764245) (lf 1008922871475208276) (lf 10805764245) (lf 10805764245)) (node (lf 96111964126363120197550110) (lf 5903651732698609958920) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 3178761) (lf 85770363551772)) (node (node (lf 12819112095) (lf 1103492968507588616) (lf 12819112095) (lf 12819112095)) (node (lf 58829979639883) (lf 5903633720499123699724) (lf 58829979639883) (lf 58829979639883)) (lf 3506491) (lf 98964502691892))) (node (node (node (lf 73735) (lf 100063612059702) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 1130514567882424352) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832853205) (lf 7305631311597431685142) (lf 14832853205) (lf 14832853205)) (lf 981879286095626284)) (node (node (lf 3288604689) (lf 105559962189888) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 138003609059396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056439) (lf 999906880153747488) (lf 2056439) (lf 2056439)) (lf 8264961085922410414108)) (node (node (lf 828750302433935496) (lf 117654858547286) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115624304824) (lf 747672308155727880) (lf 106115624304824) (lf 106115624304824)) (lf 3326223) (lf 864785693166534700)) (node (node (lf 10625756967207516225552) (lf 134699570036748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14832738501) (lf 7305631306099873546252) (lf 14832738501) (lf 14832738501)) (lf 3293511) (lf 918833287144243252))) (node (node (node (lf 221195) (lf 954875276826345530) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 134702523793446) (lf 103915460010125) (lf 103915460010125)) (node (lf 1004422578034032798) (lf 882806692101259286) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 9060565064)) (node (node (lf 12013756563) (lf 8053882952) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 5534653800828964536328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523800663) (lf 882806693175001126) (lf 8523800663) (lf 8523800663)) (lf 8043645193033766928412)) (node (node (lf 1286173) (lf 123153759010912) (lf 1286173) (lf 1286173)) (node (lf 55530236715075) (lf 909801896485978120) (lf 55530236715075) (lf 55530236715075)) (lf 3440925) (lf 981879283881033772)) (node (node (lf 15235063971) (lf 1130494775867523092) (lf 15235063971) (lf 15235063971)) (node (lf 1679505) (lf 122058139861004) (lf 1679505) (lf 1679505)) (lf 3359067) (lf 1008905280631341108))))))
set_option maxRecDepth 524288 in
private def p23463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145414082a304ca00bc6fc8a4b00fe02d450580df14ca27d456740b5854638140428265004e02d41f38dc901a1282e1478063016637342ac83510a5e0d1c2c882e1044d04fe6e4813e8d77374c1a882e1068d04fe28a813f054a0d3c1a582eb14160d9a09fcacf027e056c532413f9c0a058c55d8e0b1392037413d8aa5152a07dc031813f02fe37ec5258053016a0214051828d0102099c35d834706a20ab42cf852707c20f74292859915c62bdc12a803f06da059400c4dbd9bc61632505c5111b9d04fe7028df514ca381c5258dc705c2382c4e4805f02c62aec13d8aa5051a04fc29385670b1a374c54a82f1145a36f40a8c1b5025904fe6e38e0502c62aec70589c901ba017c6fa8a6504f62a94146826709d2137c29f859f00e204fc156803b06a2282c1a58151054a0bea703c1931bf5371e6fa8a651b8e0d1a09fc05f027e37de038803b141537d66fa8e0b139137d6702816304f62a9470382a5152a2aec14686bb1bee0d1a35dce0502c62aec13d8aa503ee0a341708df50d75382e1208ace9ad30ab46b482269c1318dc2c64e0783a214541a7834b060e0d9a702c1631c071454142828901120a8c6ff40b582c6145405a80bb01ca0a14700c2891bff07f413245ed8c6e175a298c6390aad002e0b685750af214ac29885570bda02cc00583c282c7058c5674dfd83b202cc6e585829bf714446f9c08702f137b628a8dd786ce0d1a6e1c4e909be01a403582fb1b85058e6f689f502c62aea6e0c5270a7e01c24fac1bf06ba0d2a0b1c349154a058c1348a7904d627d40298085051a37b42888a651bae37ec0bf80a1017237040bc82e105da0bac5258a2d152a03cc0fb8df29bf73724146834b1bef0d446fb4df9838a36ea6f6c16306922a9405d80c105162aec134826b14f227d402980a102fe37b41a3835106ba29946fbc0df1bae07642c485310b4a0aca6f6c0bb01820d245528163157609a453c826b13ea014c05082a5152a07dc14582e105da28b412089c91bea29940c9819d1bd937d603182270b1a149c29f80dd1bae37cc00180709be7018c0968df1844e37be2b6861b0b2537b652580f3036a018c5058241139200ec06e8deb825a01c46f3c5671bc718dc29f4ddb8c72158a6e3c35d159d058e1a4816315490d260448dda82c70d241a88de31b92058c2888afb1b8e0d441a782e105da0bc454a806303ee0a54113858d0a4e167c55d8de7055937a61f980d09bcf145455d836701ba05144e44de587ba0f3a1a4c3491bc737240b18511145a2bec6f2834b019e0a8c23f8aa5085e378c6dec0eb01e636f26f2cafb1b92058c28883511bca371e05d80c1019e0a2c55d8dc71a9e29926f2cdc9069e0c1c5674de380c20d1c1a582e105160a9409a8a951bc315bc0fb82271bbf14d42ca4ddd8b2a02cc29a855c86930d241a34dd18a2237426edc2a304c1058e6eb8a6502c6292c0da8a2d159e3766176835d068d058e6eb8a65035a02ac0538511010e05e40c8817f0326282c4fa8041011e153429585a1035a02b4053816306960d441568aba9baf06b428881af0362292c5168dd5810e37426e9c1f7044d058e0d685110182033c15282a3152a2aec5528afb03ee11ec0b183471ba6292c0be80fd145a06c42468a649ba706d435dc3491459058e0d680ad0156029c28883511ba60ab4525859f035e149c532859903d209540b481630d75374e288817902fa07a407e8a65036228b26e8c0fd02f9373e6a78afa9b9b0ab4059859f1b9718dc2aa4dc78a22037c15685a50a62162457d847b090207740bf8dc702f2292a6e4c1cd15f5371e0bf81810306282c4fa8dc580a202826e1c0c5018e0d3a6e0c0b901760d3a6dfc367069536f65258dbb8a223526043817c8b6f13d46a4434985da2b3a1a3c34901960d1a29dc53b0b6d360e6c185b89b73108c6dbc5f90a1a14e629c86329b47368c6c64db589ea36a46d1cda30c7936ce18d84d5089136c609c82fa9b5f13dc2844dad82ce06226d5c5f9057214e42d782d09b5313d42914d7d9afa16e26d3c2d11b4b18ac2d5c63b0b5536762798d9c8a6f18b429b85cd06a9368e29e86290a19368620284229b3f140c1d284309b3b0b0c16c4d9b8c7a14f42d482d09b3313541684d9789ea14326cac1d50909364e2fb84229b2314e430684849b1f101c2244d8d8a02148a2e4c35705d217242d9c63f0b65362e2fa863b0c1136260ea83569b0f102422445ad8b5a0d5c29b85cc9b0b18f46c1c63f0b51360615b82d08bef18bc2fb4d7f8be617fe31f85fe9afb18fc31445b58a6e16d417445fd8c7e17f26bdc57f1af318bc2d64d77805e00c424c425d854609726bac4831ae718b4317860a9ae310142104d6f83fa09e412e4d5186ea35421fac08b07ea0dd41e84d6d89e60c3419082d69ad70ac46b4c58d0c6e167a6b3c3230a3935962ee8d638c3615b26b0c06d07ea0eba6afc0c3019200d26aec06d07ea0eb26adc3f31ab3070423b4d57888a353c4e24d55816e03140f74d538222085c01a4d5181160fd41e54489891214726a6c08b06e6353223cc3f100da0dc41d7447588f2033423a4d4f8382123c1f9847a9a9b0f641f783ca9a970cac28e46118c7618426a4c50b0a4218a46a3c63f0c79351627c850c9a8713ec2864d418822104c01a4d3f857a0cc418c4d3d8812111a69dc3a50769) (q (ReplayFast.packedGroup 6 0x14441f383ed1c5e2bac04583cf0e4b0ff423d45d7852614443be8dd90ea90bb60b18ded0392139c05a813f052614441768e2514f62a7c4d683ed01ba38a44ee80390bae0ecc54e8d4d1542051c4ee8a35033a14542898511034e29440c18e370e760ef43924e37835e060c05980911c5b155431b854a9c5338a417681631c4a26b454f80851c5a0ecc54e80e507c201540524e2985da058c71289ad153e072427385150a26380c14080851c5a014c1d98a9d01ca0f8471483990146033c215840109260692712c089054609847128e0285db072428a8e3705460d2c1a782ed028a0d9a71bc1631bda072427380b5027e0a4c28a8a7b01ce38cc122828114d207cc114858d0a4e167c02689dd1c6b036413982b0809b021402680a09c6714542898145028206922ebc03906f201d4114853f002e149c2eb83a89baf0fbc6eb4e2f87d60fb457343798b1a165429385350a7e177c1bc4e2d82c638940428ded016a04fc1498a7b153e26b41f680dd01ca38a40678dd715420dbc1d485d70bbe149c29a853f0b2a01d400282289c53072403480d107e62a8a713c5590165389604281c9054609841a7827b05da092270ec0b30aaa1564293852f0a7e176c1bcc37900e9382e31385da9bb30724273834b069e0d4417082b30b3e149c2aa858d016608ac6ec4ded80c601945464dd982d228ca6e8c1f104c92b8e5318dd9159906460fb8228827f058c05a8a7d032204fc6e88ae3048e07240428ded0b2a14d42ef8ab707e6388c03185111bae2acc23f8dc3085e2abc251836f075537b614e8e2705c205146f64ae38a2226c406d8ae29bcb10dc1d84dd7810a14446f24dd1827e029c0c880b502c629f414e8063142e374471a8a9703ee375c4d880db14a6381c7128a37044e28660798a190b25375e1238aa69ba3073455b42f18a2a13a426f82fb1bad04fe05a8e2302c629f414e813f035a07240e281bf146e01fc70e413f832202140b18a7d016a38cc71a8a97027e033c1788e0b1c510bc60fb829d00c60bc411484a31c5e2aba6e1c5111c590bc6711829d00c6164429785590166374452982f1156d04fe0b18a7d016a064471a8a9703ee02147198e23053a018c28884e909be0d2c1a7830705c2370c09f82fb044e03442738591146e14bc2ac80b3156e0fe41fb8aaf1566128c25a88af02d225ba71ac0850a2a13a426f82a304c209ec1a5834f060e0bec1b38145049138ce03f8081146e2a5c6dd82a31c5700bc1324e299c460a7403180b30ab214bc2c88e271c4a38765538243048e3872713c063044e374c0f88a9705460992712c2e11c4e0d1a705c0851ba2382c70fce0714a5064605a8e2302c629f414e80631c0627841a4807d152e06447148e2b1c4a02cc1a780c11ba2387a718c1e908f537460d781b1146e374450b4e2f8a222adc716c43908fd38ae0fb807d053a018c28885570ab214ac297859b0b2208a42518aaf07ea2acc25a825704de29ac1218aa69c5306441a389e101ae294c713c35d154d06460b18a7d1c060d2454b81f713c202d4711829d00c60b8411385910a5e15640c88e2580fa06b40df80b301ae294a0c8ca7d1c060d2454b81f7053a018c17082270b2214bc2ac89e100fa388c0c880b301ae387e70f8a529c4714441f583ed1c432acc1fa8aae9c3f14446a78ab6832314440c884e7146e06bc571cab71a9e294a273c0871ba10bc628882eb891a11ea0c8c4e909be0c2c17d4163816a0a940b18e0315c60bac0d6834b069e0c1c1788aa70a2a0d9c1a881ad014e0a64040806b0a22278c135866b055a167c2d085270a5616642a68d4f01d2139c0688dfb03220fbc0bf808f000a010412b84b514110bae05a8ae302c6380c1a482a500d60bac0df89f506960d3c1788aa713c60d44135800907ce19ac07480d08cd719ac33384c30cc50bae152851505d60d9c1a581cd1599386e05985550a4e167c15842eb853202047018349054a08d4175823b068e0d3c1a881cd0392386c70e800913ae27444ec8dcb132538765298a6b1362372c50b4009810209ac06c80089c37144470cc3eb07da385e57983f515d52b8e0b18e0306920a9454c82eb15c60d3a70ac071000604b2709c54d1c2318e42d04dc79b8e02ca707c6270ad538362b58df58c4e15626e3c55b1433358c09641638472058a2d3c5350b4d139e52484e5836a28aa1bcc007075100261498511055a37342cf800900c201942938a15144616641fa8257096a289a0cec07f010228d20b1c2a5010a29e403580b50a2a13a4273828102c6371c1a5834f06a20bac178813f06ce0344703819d020237d454c8a19154e28e414c81b500fe0f9c04284e709ca01846e680dd136a01341f783f1014a357c1f083789c1728dc0da8a169c0b28d40da8a149beb2a9c6f1cde314d90676042819d1b89378e1348a989b9f18dc2b349fd810a05fc0c080a100a227f26e5c061007a036c6e4c0710166372c29f4dc7854a058c0e6806b159a0bac1194d69896a2bca571c1cd15452b3e1a38351056515e630d857882c71454152822f068e0d3c0df823d06cd04fe28a80b901c636fa05ac51502c63814042813f016a0a941408a798402099205ac13f14f22a540f9806302c6099c28a80b5014e02b40d68abb05020a8c1a7834b05c20d446b440b5957604fc53c8a9503e63814042816304ce) (ReplayFast.packedGroup 6 0x2814030812d0ace15b431b861b0ac2164c7028dd3008e2a1411b8a6e8ac7002451d8e2514ae06ec70389e501aa158a712c0db0ac5139e0e184e68ac7380c02f826700e2150431c85631c0a2794708c26b1551381604385111bf22814084817f02f205ec05c801f014137e604385111bf1380e0438511007200ec4f28a051bf303e40cb817a9beb0c1c18687a69bdb0af419e831a9bcb158c31c85409b8b28d425a8a469b870a341478a7a9b0703840264ac7817202fc6e249f9958e27e44e6818113a527e60c3818313f12b1e4fd8a2f030a275a4f5c2b91b0514c605985310b351df63be89eb13b9287e01c809093eb07dc251822c9303189c2c84783825a28523bec27304d629a2297c5870a57189c2a1435d83020762178c0631355074e28883eb07da2a3c1fa8a8c82d301840598e0d026904fe28887828013058c05a8511027e0a4c0b4852b00122a3c50981d301160fd40308a8d07da0bc46e18a7b01020d741a382e10efa293c0df89f5019e0f440188df9146606d407980b30ab214bc2b581350f0710bc23f8a928efb02041f6878286bb00240b1852b151e02d409f816905e2370c53d80810a220fd454683ed14260a4c1ae877d149d0bc628883f5151a0fb4509806103a60a4c27484df05f60bc41a381bf0c7a0d4406782a3130229ec04085358166149e2aa81918a4e167c159400982d202d409f829302c6144427484df00c624a417d82f1068e18f406080cf054637941fa83d100620da41b98df90012288c50f8a1507da128c0c885950a6a177c1d483b302b2266a004c51107ea0d4454c8ac714720fb40da80091bae278a6f2c9290a562b226c1c2cf1b060c6a6ecc63f0b71370e04585110546099401983d1019a369e1a58307069d2a762d1896f8a5e150c0384787819a0d3a30cc0df01ba268a295c13f153a186406f80dd0a560d746e1452b8f0e25bc0fb80b5096a018c041813f05260d1c1708dd30b1e14ac2cd86bb84da095a30cc0b512de12d46d38a9d0f0e0fac041813f052618640d681b1036a1aec134826b1bb2090c5188e0713b137661218a4c8d7707dc03182570b32166c293852b0b3e163c35d82ac92530c4c494461980c60a4c05985550ab2149c297859f0b2218646e94dbf859e282e6d2850a92df369c54e80b507d6020c09f829314160d244b78a511b7e091c4d64dbf8362372c1218a6892df25bc54e4a9f953e1532505cda7153a1e1c03180b507d6020c0b4813f052614541338e0314160a0412089ad01ba386c0d681b11c0a381c5284a0b9c0602141338da7153a1e1c05a83eb010605a409f81630546099431e802f03e237e46df8a0b01be03746e1c247134536fe0d881b5145d369e54e8787016a0fac0418169027e058c6d38a1501120a8c13082650c7a099c01781f1141e37e406f8a0d035e282a6d3c083052612d40fb82470486266c50880dd04d2095c567c59b153f38441584a9d82c605a417885111513353c56649eb84d227623c3c1630f0e2a024d5c03b00e1260628881b514662a4c7188dfa8f0f058c3c38a4f12df0d74494c30b068d22be6d3850a8f0f02d40b1813f02d2284c1f580830f070a4c3bec1b1048e090c4d58dcb14cd1d6606f8e1a8c7b13a426f81bf13ea0bec1a7416982c61df40b442ed951e128c57341698392139c05a813f0526058c288819d0f0e18f40b48a8f0116074c6eb83ef1a9a276c1e78a8904d601141e982b11c26024a157c6390a99074e06c8dd713b505a605a81630392139c0e9863d0f2a1e1c0ce82ed016a128c0fb8063027e0a4c57388af055e02d4251813f0a2213142618dd71c0627ac3c1875901b205a450548af816a128c09f826b1bae27aa3cac5111466291c25183f5148518f60e484e703a6058c05a863d1466128c5218069115d18f605a8787096a0fac0e484e7033a04fc14981630c7a2a4c1298ded151a0dbc13689290562167c29385e70f2a0f1a494c51101be353c52748af87e237923cac5550b32095c12c81f502d2299c059824501ba26aa31ec0b50f0e0724273819d027e09b43ca453d8a7a18f4291479583ee018c25a8293055f095c2cc859b0a4e14ac2cf858f1ba60b841a38351055d1e1e0e481d3016a058c53d84a30f0e2a7a30cc2e1159d074e0e4816303a6094c30c877d15451e1e1298aa28efb022415182611c4a072428a8245048e0a040a282a31b7d18660e481d3016a04fc0b186188eab163c39dc6390b350bb60e482ec8d8337d42c8466b83d20d9a30cc25305260bb41f584b50996186429785911526175e031819085db094c28883f515e5094e1fc8dc283a704fc176826d03a60bb404081631bda072427380b5027e0a4c1298a3303ee06442c7852b0b36095c25a8dd7148d094e176825303a6058c6f680b5027e375c28a824b05020a4c28882450bae12d4457896f1302059c39d809f097a24a22ebca8f1382064406e8d6a84a7074c176808102c60724273813f016a14443be87550f261e5412984b50992375c5478a4702d2059c50586c101be03747198d5714bd074e176808102c637b40e484e7016a04fc14985150a2614447018147034e2a746ec826b01b21df43aa87930bae1b0412980cf02ce19ac5198a2f0f0e074c5054dd98102276c4e989d70322037c0d78ddc8cd71444335877d0eaa1e4c36084b507fa059c1e78a46953b))) (q (ReplayFast.packedGroup 6 0x139c3d38a2a9ba3032c05f8dd3044e374450a47a7837601bc3d380db0c32294a3d3ce3f035a1e9c70ac29b10a137ae06580bf1ba6089c6e88a5090a3017c42886070b2a089c00980051bd5214602f85470ade3852360c6c1045520662888851066a206252eca5f07ea297271ec1ad017e017c288812d03b203ac71e4e3f9c7e39026e0cdc10aa9390627381c7145538fe17287a69c7b05fc0bd47a7838a1e9a719caa905ca285a718ce0f0aed38b6154886e9bff29ac54b80891bfd17862e385e09c5338b40594e258aae02ca708ca97062e2aa2702c08913c5380e29781d89beb017c06a808f00e63796295854e9b7703cc09647598eb202ca6d2c33506a916ee31d85ba9adb017c06d81b103b204b4707858694f3181c2a94a6d8a9a17324f1c201054209924e9c6070a6525be0a3843a8eb3186c2ad45398a7217e235acd73090918b632086018c7618022face0f0b391536317862c86c3157405942ab9476139c50d42218c7617d20c8c2b905a105e60c8800904420aac3d384e70556286c1b08a570362018455486b50a2a144c288817d02f200bc01880f90356153454d8ad90eb20f9c1f583d115a91d6614680810eb115362738a1b0362037c03085110582099404f80cf05160f3c56c8ad501060fac70d43618d6a0aac5548511037605f40bc8e07005e03e40bf89e5140a01f406c8041011e15342a586390c6e16842cc836104ca0a2c158436193ca01f45548a9b051a095c0fb81f5150a29bc11a8abe857f099454d42ab89ce14541558361057e16e41af83630376381c121828886c31ad428a84e909be0bfc17c823114f208d418382810e490aae35a851509d2137c1a8872505520bfc17c823114f20d82110c009147608844b782a986a20aac15488b292df14540048a3b04420c542dc42218442002427484df0462158a392c7570f320cd43b0422180120644392822114651c9651d86b50a2a29e44b787250eae1e6419a8761060e0d7a392c5150e4925be51d8515057e1c961408235147116e6155886e857f0afc3ab42218012145411083150b711ad628a8089010a0a1433345b9801228ec2dc88b310de0ce4718881e8b73002451d84e909be0aac2b1c30b05ed0d8611a8280857f1e6419e874a85570aac198833d11d50aae430833510590aa619c881e8323064445984e909be002415f84e706c20aa45548563055621ba2b1c26705822a5c2738a1715520d8428a830706c6207c0dd8a6d05ca08d453e42a986c2099c1608515055221bc183830d06c6207c45887bb03760adc703877d041238f218ecda5059d0aa61b084e7116613a426f82a905570ce418e881e85530aac1548267058219d43398a9b13c609a45428a6f03ee090412d89b70b3a380c4b7436189ce22cc28a84e909be0d7c17c886f103e0ce455f42bf947228dc0c88009147619dc133851106c202ec06580cf057e28c41348273146a274c1318021014a1c9452442bf8322002451b867704ce08d4120899f01ba1ad45198a3b146e0a4433a867311660afc51a43618522064433a86770ce622cc1338261146a09a47148a31133e08d406e8a33057f07dc12d859d0b36189c31c85910b42374c19c82b2832300240c8424d89fe148a0c8c19115520d840c88a3b09ce286c13382c11536093415f85b90c7e16a4134826b13ca37e450280ed0ac6136615c82ce86c3064415f85b90c7e16a413382bd06c200241608a9b09b22a1455f89e3846a278c53744d98012099c1608a9b09b2278e1348aa88f4f071c56b42c1810e0b0226ccabf010e099c53782cf048226dc55484d913ca09ac54d86b583fa098a26cc0dd1c06139c50d8df9140a03b41788de51c090d860c88a3b125228e20c8c515065e064419e833111d60c56189835e8583098c130802f019636ea0c8c191065e0afc2dc863f0c52145427484df09b20cd4160831509ce38ca18ac267146a0c54044836089b3064419782670d6a38442738a35062a0d860f8826285830b0418388eb1b2e23a2160c8611b2e217a15fc4e909be0b041978191063e0afc15e82b9062a139c708833513c60d8411a8df505fe20b21b0c4e7010e145426c851109d2137c17c882d0f4e0d8416c81bb01f205f24f1c4e909be278c6fa8d6d05f21e9a4f1c51509b213a43e4882d06060b5a18ac2670a2228d4044826304c2008401981fd040202ec067828b07a228c45198a371496291c1398063044e020c1f589d30b2a029430383d30bde0f141b683e1147d0646126831513c638fc19a8e25147238a411a899f146628dc02f80dd1ba606442c64e3f90c238c61858a3893c70c5419e833111d60c4c51c4315862a0cbc718833d066223ac71f831313c529b61258e070efa27841378a6a93c714541b081bb1c0e278c1378a6c9c7f14541af8209061a263c4068e3d859e38e62d885d30c6a350a718c4e7062a0cbc27484df1c220cd471882091c7208d417f882d1bea217c1678e3b89ea282a71cc4e70a2a13a426f8e329c63139c28a84e909be38c4719c2f906be20b2718c4e91c620c0c6b6882c9c63139c7088e310f4e217c27a8dbf041a2162718c4e909be0c72708c4e909be218417c831d847a0bfa160c31b063a0b0415e82b9049a158e2b180091c2138a61208e25946e09a45184e1184ce28ec4db8e1113ca139c50d80e1009a064c52b81b11bf2) (q (ReplayFast.packedGroup 6 0x286c50f81831be91d8e1a985770e4a37343b184c914950afe28a851303a21e9c04681a70396014470281ad00be28d454d8a1503060d4c07982bf1ada0cf4383474d80be00f403885430c4e168c1588e3f04d22a6a31ec0511c0a1e9c0d680b900be170c0e5863d142229bc51889d913fa29a418b82be8c7b08e402845c3847229da2c9c555016515de1a983170e99149e7228291153513160fb833e8393032c05f81f103ee227a095c0b306a6149a028c051039204ac1d4c3a9053a0a7c54243a9952a0a6c56c412b82562bec2628051039204ac3d3851115262b5c524857715460c5c70c8577154607dc3d38a4900fe06b406680bf00be144405985570ab218e4313859b0bb6096c25a8af307ea0f44575836906e6128c1d48ade8aef1e9c524807f035a033406580c5017e017c2888265006607c41e88af307d60cfc25183af15d514d613382b0898b01440de812b01b6298a028c12b00a228aa19fcddd045104ae02881cb039a286c0e08a0f02560d4c50b412b80a2072c509833f039a286c14d81c109d2137c17f805f025608a450b87a7141a01fc50d81ad0a2a0d8c2dc8a2d098a14d219fc0cb017e07c40fb8265142904ae02f80510396073450d87a7141a284c0e08a0f01b604ac14d858d0c6e167c1598e3282570a6c0d680cb017e37442c685910c6e189c2cf85c3067e0c5c50a826104ce0ab450b405180a215dc494812b0b262ada2d2c51107d60fb452e412b80a215dc31e892905ca04ac27484df065e0bfc2d2805f01ba164c4148afa8b27164c2d2482980fe0a6c4f28aa3062e208c414881e93cb06b406680cb017e144413282610066099c1e88dcd07d62bca2d2c7a70b4924a6028812b019628644944535853a017c06e8534913f0994528463d80a204ac3d380cb113e279451d863d145d28660e081cd14ad2796028889f06a227944ffca5702b62afa311c63b0c46135a4f2c57700a204ac065863d068e0b844f2828f14a5279602f81ad143237aa494cad70c7a298a44fc57700a21e9c0d6829b05ca16942c98ab701ba2142414c1ad105208ac2ca86070aba02cc2648afa9053130c57d481994f216522c9c2e50536070407981ad00be14442458475085e04d42b6861b0b2637aa2d2ca49038228ba2bbc051149e0704549433b8a2220641988339113d074e288882911b20cf4435405180a2074c0e68a9283a737fc17083470a2a07444948366839f017c7244051835a01440e78e3d155206b402881cf01b638520e7c05103a204ac3d381cf03a6036c0d6805f14662a140798dbb0aee35b42b589db02fe060431389ff0b862b1c2d28a7b052e0cce18b833e80a3074409587a7039e01445198a8515020ccc19d45a584ce017c13d8a7d14ce0a4401e8a9d05590cee3d38a3303a6036c0d680cb017e017c0ec82bf0b120cec18b861b14f616941308267055a29f22bbc7a7146601fc0e980db035a032c05f805f0306076415f8589062e186c53d855104c2099c01c808e857f03cc03f857702d501460e8851500a20d8c725405185ca01420e9c35103a60b841a38dc305ca392c028c2bf143e1e9c51d80f300fe074409581cf01b606b406680bf00be14444f280730a7e18dc2928567003204bc1b4842f07a211d456a848100a1279605c80bf006e00e401f89e51ca22b42028c7a7147601fc06d81ad00be01cc29f85430c6e189c29285870032076c1b6805115a10afe06580bf03e207dc15f4a1f83a204ac3d381cf0a22287c56883b315a610cc7264a1f8f4e28ec079807f03a204ac0e780db035a033405c805f1c9e04bc2b386370a96160c02881db090210041e983e1143e2792028c0b9017e06040c18a0513ca0144728c3e10145393e2888e4e9c971e9c170834705ca28ec07981d10256073c06d81ad00be14440bf8e4b03b6161c313856b025e393e2178e4d891611d2725c5150a2607443d381a705c20d1c1728a3b01e604ac0e781ad019a02e402f8511090211d4217812f0ace18dc29f8e4b08662b4c1d98ad107c21002725c0db00f3017c03c45778a2215dc2ba86270c7215ac2c2812f03b610bc24084749b870d440e982e1068e07443d385150a262a1419883391502370c0ab81a49b871e9c51986f9066706040ab89fe83a7036c3d381ad00be0ccc6ff8a3300fe36ec2b3856d0c6e186c29f855b03a602cc6e18a671c9300f40384dc381b602e405f805f00e200dc01c89db014229f413d8dc283a7074c54a4e3d81b60a3c4284333866637fe02f81ad1c7a36ec2b386370a7e036c0d680cb00be2144038828f052a00f46ff4e3d81b61e9c0d68851051e28da199c5150a2607443d381a702fe036c09581ad00be28cc03f80f31b7615b42b5861b0c4e156c2bb816b02da0ccc6eb8a8e866701fc0d684e909be2a4c0e682ff150a0aa419983bf01651e9e0e387a71c7a2a4a723c05f1b91391614b828d1551370602f8dc09c83275c6fc89fa9c7b38147238e410376071c0e281ad00be2b5c5318aa301b6020414b8e45016615542ac86370c4e160c2b58e3d06a62ada722c1c70a22391457983f515d60fb457d4e479c821e9c0dd81c7038a06b406680cb018a02fc28882e115262b5c5318e0515462b340408297046a29dc6e58e4515e60f4401982329c8b0fac57d4d699ad22bea721c29f154938fe1a982b287530ecc1d447a7838e) (ReplayFast.packedGroup 6 0x67452580dd07da02cc2ac86270bb60fbc2ba836906e628fc1d983a7085e11fc52440758a2200dc0b1805100ea04fe19d83f708fe10d4175407584b6144401b83f50776058c03a89e514862a3406e84e7144501d601b85110116014403a80c382fa00c450f407584b60eec0b1805f149628dc519879507da03741f7857506e628fc1d9807506f2003c114403782c605e401b8e050e9a139c54e80371c0a1d34288808700a205f407c89f70b4a04fc02f80c315ce2824550803b0102370405983e70f4e2bca061c0371c0a1d34288808700a205f407c89f70b4a017c04180c301660f9c2e183eb0f4e2bea061c16302f2381402f85550c6e14fc06184b513562802061c5550c6e14fc02f8df6806f04fc0b18511075200dc27380c3037206cc19d8d4f141d030e09f83a9006e27dc2738a19075204fc01b808709ce27dc288805102fa00bc07580c304c615b41f58a5c8adb0b040418511010e01440be80eb13ee139c02f80b30ab2189c2b5856d010616422b6c05f142e29bc53e42638a22021c028817d01d6139c2b68782806f058c0288a4b0e9a28dc5238a4301060fac01b81b90676094c506403781ba017c05985550c6e14fc2cf80dd011200dc0178262806f01b4044816300be073c0388a31006e00fc0fe803506e228fa09fc13f1c0a1444028834f02c62b1c0bc4a2d94f228b214bcab3152e12d455d413f82c60ea453d84e7027e0cec1f982ea827f0ea453d8511010e01440be80eb005e139c4fb80c304b20ea453d808709ce27dc288805102fa00bc07580c30736170c02f8ad301661564313856b027e0ea453d8ad313ee0e6c2e18297156e0b042c8c2670b212b4e0418af28b23017c70d429794f6021c27389f70a2201440be802f01d6030c1cd85c300be16445518afb01020a5a061c0cf04ca030a53dc39b0b86058c2888a4b148e28cc56984a30106058c51b80dd00be0cfc0f98a31048628e2511c299144528665478299144d0bae0b180510a2206e40d9833b05d6283a4fbc05101b6037470f8a188b230dbc1f4808304b61444043805102fa03ac273805f016615542ab85590c6e18e4313853f0a5215ac2c88a7b13ee04fe509813f025d27de288808700a205f407c80eb09ce017c0fb8019007627dc1728dd294f71444043805102fa03e450082f114f52b4e0d9833b1a9e28ba414ce4510512b4650f8ad48f07017c5168aa5152a06e41728de10f0515b6288808700a205f407584e702c605e402f808307d612d453d8a1505ca04b42b6861b0ab602cc06d80d514a2381c4ee4ac79ad22a8a3a6c1630e9928ae1728dc681870f9c0b1817900be030c04080b30ab2189c2b58783096a2a3c5378a268f07017c5168a6f1529030e1f380cf0186017c5158a7b142a020c17280b31c1a1e0a54ec1b9145a289c53cc4b5142929be172812c94d317b429f4a2b82c601442888a47154238ac0be433b837228ac2738a4883a70cec0e94a6786a6074a52ec0510a22096457d4a57800627ce02f807093cb1444710463d86de18f2360c6c10165276614a8dd28bb317642f4c6390bd10f3e04583ce80eb017c05985550c6e14fc03a8005067d227e0598e0d025d214605985550ab218dc313853f0bb6227c1d345758a220f4604583d0898b12d440f416f8aea166c2f4816e85db0d4c43741f1836e01fc0f8429785da13120b7c317052e06dc03f816e84c714d413147a7886611fa293c3f308fd058e0b1805109cb14441a7c3f304b10a66172885084b70a4414d8a7c84b3122c23d41f181e60b940b441638a2209641fa8aeb03e20d3c12d8ad702c613940d78ae282c72bec0b1829907da01fc02f81f709460cfa12dc34f00fe06dc12d434f81aa276212dcafb053214441fa8aeb07da022c02f80b30aaa18dc2a58ab71bae0fbc3d389f283e32bec288825907ea2bac1f6808b00fe2a8c4f18a93053a128c4f281f115ae06dc12d851107ea149c575425b8a220fd457583b31a9a2b7a12cc9e515e609640048ad682c7058c54941f180a2017c04489e305460d245498265069e0d2c133829d03e20b841a882270b1a18dc2cf82ad156d096657d83eb00fe017c0db829f0166155c31c85750b3617a412d8e0504b22a8a12dcafb07d601fc0db805f053e02cc2ab86390b362a4c52b8aa3096a0c5c0fb825a94af2bec1f5807f036e017c55b8a3581120a7c70d826704c607f413a8a768f4f09ac3d38a1a816b02d456c4a1f87de0f4250dc0390125286606e80d513c127f64f78285125309ac2bb40519252070402889e581ba2ada4eccdd713e524a602880dd01b6294a44fc00700e5157e2af80b284b30c5c0b7c4b502de0962414c5a515351e9e1e983ce8ec7017c097474d82f23714525463d896a0f1a2d2c2971c850afe7118aba84b3096426083c482df0a5c18b8015002e05bc1e0825a80a30afc028823d154d149e02f8e1c857f0afc2938a6503822bea293c05f0f4e014415f81631c0a149c31e85a5095a1d322d2c19d02f216943a6ca5103822a8a2d2c1ad0a220c5c3b1874d0b3618e42ab80b30b4a0fb40e08e168ec70fac05985570c72166c3a6c26d04b118f650c8ad6857f07440288e050a2a058c1b18527057e08e414045c39c5e2bbc1f48af6857f07443d380511c0a06740d6805f0a2a144c3a685c30c7a072c0468039034e0afc13587631476)))) (q (q (ReplayFast.packedGroup 6 0x380c03841498a86189c2d182b282830374178412b891e356a070c53f0c6e166435d40b38b8e17c2028c6370ae501360598ac903ba02cc55f8051016604fc041816109d2137c27382f902f214541af81d3077e01347028237105203844148aa714aa06e403080df06a6378c6e640e18106139c5078a1702920d4c129404d80a202cc09f8245009902ce02884e7006e02cc4e08ad51566289c11d824104b601845478a7505ca07cc11385950c0e154c07081bb1c0e37ec4f7817f00fa03641398043011d038602880b3006e270411d8a8f048229d40f98ad504b6139c513806105ca089c2c686370b3e13a426f82ff156605840bc851506c6297c06f835310220ab4127826705822a82059c24701c1013628a836309ce04ac27484df05fe0384041816102f2096c0e983bf07820ef40a481b902fa032c05c804d14a6293c52682e5039237ac2ca86070aba14cc05980d91c8203b40de404d8372096c273812b028237e412a80df06a602cc6e6855504ce18dc026858302fe07620a0c14102de09641a9877d1b9909664f08a6b152e09bc02180c282fb139c095825b0292021c288817d01d603e412c8a4f149a27ec17281f3008e089c00c89d30b290966288808702fa03e46fd817f0372096c273812b04aa037c1a98dfc84ab04ac53e8a0314d638cc0f98df103e105262738a0f142e28440d980df06a63734133826905822852070c08302c205e42738087006e145427484df136e26c44cd8149052201840dc83630c32268c07083530582278c13382ff1b9a0efc53342539c0a28b433c40e189ce00dc4d886191336268c0dc835304a6265c07680e1006e139c4cd8061010614446fd817f03b2161c2c486270c3615ac2ad812f016610bc1f3847f1389094e01b89ad136214546fc8993050a09ac259872483e303b409641bd808e006209fc037136904ae0308063142503860e389c480a300dc02880e1133e08ec51c40e180a200dc09f812b00a21444070823b151103860de831702560144702803703e2038411a89b481c300dc4d885150a22269c14080e083e300dc6ab41bd80a2381401b89ad04762a620cec1bd01a104ae0958051006e04fe4db823b157d04ae28a836300a2381401b812b1382297c0f88e050a2a04fc11b8280825714540288363047e04aa0b1c1370201050606f80d713c104fe07385150a2601340aa81a48257381401b8253136101460958051006e05644cf412b80a228cc0318a47010628ec12d8a37145e06cc06f8a4b07d604aa028c051006e26dc1238abe80a314440288d4f006e27141238acc81c309a43a8405184b606dc03f851509d2137c1b180e1017e032c0288a8f15662bdc52f806306a6037c57981cb05fe289c2dc82e5102220c418b84c905562a82028c0e1019602fc28a8363006e01440e5814104c205bc09f89a3048e295209fc26709d2137c17f81d304b606dc03f813f06a6037c2dc83bf09562a540318dcc827f13a426f82ff14fa2aec71982eb055212e409f88151046027c261819c827f074c0b38335027e027c41e414189d2137c17f851506c6096c0a08255149e29445328a0f05ca058a12ac1d3036e01fc1a980df0b720efc51680610166156c30d85c5095606dc54a8aa505ca0cca0a0c2971c2238b2028c05104c62ada070c25b036e01fc2888141151e2acc52f835301be0384579825907ce0afa070ca5f006e2704033851506c60a9c0f8808501c237a4579414182820954272826285d712ac2dc42bf80c6022406782ab84c2099c6e6426394c62a4c57d80df07d6018c0db807f14690956288834f156d08a6031822882df022428a8e0104c1050628a8363054e05bc028825300ce050404280e11bd1050628a836302de144c14281a704c60954028851506c6096c28883f308f611fc240814084c714541428a5113ba0d4c0c186b909761c0a129c037139226b44d184b5062e0bb20b7c25b09d2137c14b8a7d152e384415f8abb0ce622cc437833902de0aa455b863905fe163c12989f5155d0956527892913b501460288a9283e32a84559851513f907760ac81498a22353c03a4141885e018c0db807f0a2a144c14281a702920c5c0fb81dd05d605044eb826b01b21d5c12a83bf0a610506131831705d6145428981a706a6037c2bb886f0dd609ac1df89f903e205044e84263806e268c494899283bb0c5c01b89b114a627840c186b704de0aac5354149836e01fc2888a9713ba29440c180d906a6077438186ff0b120efc3ac405180c614541b1825b036e01fc03a8aa3062e2adc0a48a6306a6037c43783bf0166155c31c859b00a209a453b82411599052628a836309d2137c13181d302920bfa175c51110d61d441a9826b13ad0aae1208aa684c7145427484df05ee0d7c0e9419d8a22207442681670dc5058e18b84c4827f1ba436c83350db5030e7148092816b1b6419c86ea80eb00dc4e2405184aa07dc54940378012058c0288511006e28ec043817d00622b440b1803702f201d45428e05153612d405a407582c600dc1558075036227fa03ac0371552058c1558a3b0a22021c028817d01f228144fb82f10a7e18dc2b38555051e020c075805f016604bc1f3842f08fe2b5a01bc16300a2144401b80751c0a20a409f851107ea022c0b18051033a030c521419d8a22022c02880c302c6014402f8511146e) (q (ReplayFast.packedGroup 6 0x11f22c9c0910b26042a4cdc06700d22ccc0da81b116822d2c0ca8d54932f0a745c6499388c2186a09ac22d1bde04d2494c5230c8b150c322489f867236341aa882388ae191a31fc32b0c7d0b6e064802907b6113c16d481d851e177a2e4c28f067d13ae0da81b70b91081e27584ed040d1aa60f98605853a08a22f7c29301b2389a1bcc3c509960de42f740e381c6064c050457d836a03cc0c0857c8b7f181428741998332189a1e5c5bf07961122266c4cd099e208a34ec3050d2d19de0df874c8cd30cac04f82848ccf0ce41ab465f9a622e341d98d368cb72d8467f83b31a0112be6798d03096a341a044c4af010a0224354465784320982257c4af0cee195a257c4af0cd212ec357465584e62fc2326c1ed06cd12be25784bb097e1a72257c3130caa193432d82bd09f612ba32ccc1b1822060c5d844af81160224286862b113e196432f86230cce12bc2588d188cbf022c0438403080e129c32f464d8c9a195232ec62b0b560642326c929010a021c32e864d064a046c0d4465d903a197c0b38d430c56180421e8d870cb924a62358659113f12e43334677897619da435ce3905a1213619e85b6907b18ac2d584d89063101c211481d8116021c22f881c905316bc1e08da09047108c168842d0bf5207620782aa8d530c9c40e46638d5212ec331481d84320a1a29dc4fb0a7516d62da86428a770ba4286853b0c69186e279861a902b1054155420586460d9a101c203040a13ba408c6010bb3182424240a5814a0cac05143c787d20dbc1d585d9078d1e9e246847c8f2b018c0f982ec8f070fac1b784a307551a0e07986c08cf707140ba4389871219ec1c2868287130e241c0867c8efb18146a145c78b8e0e9a316c62d08911d8e1478293185d15e62bc8551012105ae0da80f302d51d6667c8d0d01ba0fac360474d81120a8c068472581ba27ca371c2f10a811b06030889e8d770db41b58d2a8d7309cc54f80928d6f070c07e813c8d4f10cc1fc82588d2f0b0c19482628cf3071415183448b9b35e42e64673867a368a31fc46f013e06aa31ec24d0c7712141e686448c73046413146378432096a187c121061e098a317c415057d189e07c81748c2b180430a4399813e0a221c8c39100460e62052c0e50149189626884208c43103c14b461f861e098230ec5070875186e190851c8c330b0c16c45bd8b7a35e40c846178a0e04e417c46158c12120a301c4071b26180a309c2a306951536304860b0442153421184cd0a19048e09182968c1f108c08181ab0c1b07442434607881e0aa2302ca6d06ad15ee6ec857a8bf31a5c25b86a68be30ae418f45e783aa062a2f2c5bd0bc71534286444b880e112a2efc0630bbe382c6ef85db9c4e003c11445d581060fac23f44a788c20aaa1b8c37104a90bfe25383af05fd166e074859a8ba707040748de88ba3061c04745c794d201ca2e2c5c516a603545f045c581b6035c58845c3838603f40ba45c181fe05d2038c353036601c21a7c1b905ca04b2108c211069e15ba0d0c3e30342028a2dcc1f3039e36f411345b18586096a2d2cde501210676034819c8b3f035401c89f28b37123c0f7459988d614722cac36b074d0bce0ed8091055e1612177c2f305de13ba2c9c4b30a9d14be29781da8b230ae418c458d8ac2160c08481d9059e16ac2e583548b170fc4200458984fe14722c0c033072915f60978e3102d915de17083448ae703cc0d7854f0aa2383c19d812d03b20b842b6c351068915ae04785678a9e159629589f28abb03941f080a48ab70dc41cb45599bce27ca2a9c28d0aa5155e23381ee8aab0a34134855383ea2b3c12b4543879a120a17ec0e908010bd617a84e305f9002e041800a818701f4061433f80c60cfa299c0630d8114c606b8e368a5b06c46e5452986ea3582292c11d1aa5144e1488e3e89cf020c31e41f1836207c2272c1b10ec5137e0d88e3c89af01f450d407780be01da039c05f00e505ae03f816a844f018c113409380fa024a12bc08104ad05b603f816c811f01f404743c581060f121d3c065074d0eae03283aa845b018c116422b80c608aa09ac061026904be030812e82630184098413380c204ca096c06102590f0e04183c2812301f404843c781060f1a264c62f0bc5131631d857c8033189c00c44b38c4e159223fc6370b250bb631b82ec88b718dc30b44598c6e179a22bc5d30ba111562e985c0885b174c2d843cd8c1e18321e5c60f0c090f0630785f88763183c2c043af8c3e18521d6c61f0bc90bde31f82f6875318fc30943798c0e18721a7c6070b150cee30d858885e318e417843338c72175217fc62509ad0bde31084d6803314b400c42f18a520062176c525003101c606d805f00e10bae151826485bf018c4ec415181e601840a8425d8112097216ec0891add0b6e04583ca814b021405242d989e60b6a16bc4f305b90b0604583cc846701ac11942658112099212fc08904bd0afe2888456855b144422c42ab8a22116a154c51108a90a9e03683ae827b01a409e40a3810a028a050c08501410a5e278842c84c713cc16c426189e60b7a12dc4f305ad05de043817682eb021c0ba417b810e05ea12cc06d0761095603683ac84a70dd46ae41dd806e27020e9c0371379072601b899a837b00dc4cb417d806e264a0b7c037133d038606f81f700fe0a3c07082f080e3) (ReplayFast.packedGroup 6 0x2cdc03a8b870712056c5a881b101da04bc2b785a70ad2019c0368b51019202dc20089db13c201040248b0f07c22e5a4f0c3d3055e019c03684df161e02dc00d80a104ce01ac036806716ce2df414780df0561137e0c384de93b70f4c157806700da01a459b8b5101da01ac5b38103018e0174013817f0c7e1aac58783e107ba2e5c5ce804906da267c12f8b72933f02040fb82f08d57010426fc0d7012111960628025032a05d2201c0290036119426f434d80ce01b40348b37036203b40358b67018e031402e840303b6161c70781f1069e0b841a64403818a01b4033802502fe060420142f3830e0bca1c4c6ab0902019c0368069166e26ec0e98075019200a400d849316a206c4248844107fa0e4c1c48b97161e01240c380d703b6161416082af173a0f54048476381ae164a1a6c34d17211aae21780c9018a01b4033847d173d1a7e147829516dd14be29789f28d2b14fc4f9469384e6024a348c28f0a611a2e014801b0726032405b844108011a261278d3e8a7314e4287468781ba0a3c23f86c10a7e295a340c4a30d5119b60fb833e8c170a542eb458981ba01b40358ce717d600f42b3c2730ace135a26fc4670725100e0ba8b42871302dc00d8402833313ec5058d80818700a400d84f1072d01d603a80c300ce06642458157171506f61c4868107061a220ccc075018606641d9806d091606f20ccc0750186122c0cc4429941606420dec1571a69066622089e102ae34ba03ac0750d2a066434983a509ee1a2c284862b044210a41d9843d037910a6061815700ea1a4c0cc806b00ce2d842518b8c837b109c3434199818606f40368067033106f621480c300ea1a54036806b00d2055c0a9843d024234046408cd70d1619b427c8d1f0a1206f426f4429818601b4033869e8333055c221815303322e1a0dec62b0b563602061c06d0186312c24581bc881b0f84201c0a50a3906f603a80c3019202dc20086910d261a5427b85090c6218a41d685fd076a0dec1c2868708d60a5c201840d1b3e1a2a061c60b076601d4214858900ce06f403580c3188630a425186928853182c1d9848b188e124c2488c1f0ec60f643558c13135a0aa421489e08ec700a400d844107251aae06d83d307c22eec0c189d88c17019c3058b1f085e019c35587629033142417b86288ec7056c58c460b80ce2c942458067133e2c9203ac0c9018a02dc036806b00d2019c02e848100ea182c5908b1f162e2c9420083d302b62c640d88819088611dc2358445081e0a5c1ec83e116462bf404183e906de0f0c06b80b3163a1d8c2af4819885e1aae0348067162e06c40358b1b00da2c8402e8b1d164e1d8c06f83ed09461aac1d58011002a1b02355c5dd1c16358c713800d025d182e240807500da019c305869f82ae2e1a305c07500d6019c0ab8b61171a128c305429980fe14c20d1c29b053101d603a81570345182e40e86aa899316ac16a4075834601d440c881d0d3e120c30584c9093e0ed240cc06d13b501d60d180750766162406145a18aca168a2c4c029003613c41cb8a068187032405b8401018601ac6158c4909460a741f683d3018e009c2c48c4506de0de425a8265186916260358c2b186e0374624829d07a6031c01383db07ba14745da807d0b42097c61a826b0bae206426b40c387a60f641f083df0a3a030c4f18bb9189a01f41f6858893c7020c1f485898b42056c2c445a1818a02dc02e802504ce0cac191817503de168460c8baf1876303c01c829d0a611686034805d01ba0a3c70d82b10b420abc26b85ef974e06c45d140c3818a02dc035806900ba00946138c05185a2eac06e876307d200e42f7826706560c8c061817503de06d40d88c968bdf01ac6178c2d018e009c12f8c2504d612d4332458980d201742c48c0b187630846268bbd01ba0a3c0d8808307d2171601c8dc88b1301a4033805d07da17bc2e28c1d181230e45dc81b100fa00e42c445ef89460a741f680c700d20174013808306de0de425a825f180e2eb46188c17007203540d8858993e614ac2f741a38192031c05b806d00d6009c0d18c3f185210041d983d3187a0f646208c4307d20dbc14e84a306f212d41328c328347054c0d18588903b35d42874589888610ac033806d0cbe032405b8401018a162423e8d2e8b130f4c036806b00d201741d9803f1a02320466b8d1f053a036c0d889f30a7e15042a385d5055e169c69982b307ba07540488bfc834710f40cc83b300ea032405b840103460ecc217802900360e5c035806900ba33fc63f8cd501b606c46988d1d13e60fb414e84a30a56389c40e80110755068e05b801b007200f44f08ac117f633c41f185890a3a068c05049e18052006c1cb4199885e01d406480b700da01a46408cd70802036c0cc8caf01e613946b1854513e600e401f8bfd07c234b20ccc199135a032405b840100da2b14230851c833303140cc49dd8aca17aa4edc2431845276601c85670121164e0c3859293af05d44e9c9d3193a06145ef49d3830e06045e949d18a7235c24e4c4611359271627a851e8b9307cc2e449c18d6a143a4dec3351b5126de1ac834a936b0dbc1e149b1836a1a0a4d6c0c5004a35224d5c19b02e90d361ac834c80eb032406280670a2211ec03a49a78b560b3a32ec65d0a1d268e4d18b03030a2cfa4d1c18703022c024cfc0c9018a))) (q (ReplayFast.packedGroup 6 0x1ac206828d0911116e1f683e91a25103603e808317d90a36063806b004e0a4c146826519e9100e06480b708020f4c035805d17d201f426f8d0d19f2152c1f6829308fd0e7e06480b7080206c406d803b006e03b4035805d07c20f745438d090a3a020c1f48d0d19f2066c1498ca50eb238940c0842f1bb60d361a6810a86fb06c406d80ed02820a3c29f852b1b9e382427283a50742176a1a6c41f0885074e03e81f303a6073c1ce86e283a707cc03e80d5039e14fc6e78e090f2a04bc1cf80ad0451067e170836c821f0f74586409380ce01a408780750206074c04985710bc2057c0708067170a0dac0358b6101920314036865f07da128c1be83aa8127032405b834d09261004070806700da074c087834d0926197c1f680b716ee01ac5b0899700d22ccc03a80ed069e2e0c5c28049136604fc062805d07a6067c585807d012603641ed851d06b6266c0f7847f02fe152c048419f87c6124c28e819f06b63552049c0e100ce043c5c483e901060f4c03a81d3170a01241b58069166603b40358b61136604fc02e808d01260f9428d899702ee2ddc5a080d9036a38920e9c07500ce01a40878b3301da01ac5b089b3027e038402e81a1161601040e983d307b20f7c5c483e906de088c5a580930ad2100c0da8b4108ca1472049c06b00ce2d84063805d004e0abc4cf8b7104be099c04980d916ed100e087806700ba01d40358b6100d22ccc09f89b303422c2c0e983d301c20f645c483e906de088c5a580ed01920314097837d885e1e9c5c54223808201f407681b109be035c2a7854b1c1e006423f822302590896707812e83a7032405b840109260d320d0c0c9016e006c1f08401014a100c28e410f821e036c06e80d501c20ecc033813f1a3a2fcc0d08ccc821f01d401d89f303a60d342a082af0a7e116c03a803b01c2019c09f80c9018e02dc0358069004e06840878c6d178a124c20083d307b232140498c8318f20fb42518293099612d4133825f18e9043e06185411bb614fc6e7807500760384033813f019202dc076849308020f641ef851d021e04bc09880ab015e06d41128465196108961e9853f08b217b42a0806b00ba0dbc1e183ab05e2111411289ad1945043e03a80ed007601ac033801b004e10bc221841f0216043c0bf82cd1aaa0c8c10f8248869b019c03a810300d2057a0e9c0e1076601ac67f85470b4e14fc70480c700da019c013865f1a3a128c14982b10bae099c12f8d1681c301d406480c5016e01b4035806703a60d3401d80e10a6a2b14680849308020f4c69b8d1f052603740a085410a8e0abc2d382b306a207bc1be817f0a3a02440cf8bfc8343030c05b801b0342103229ac15b01c10df606280b708de155a070c06d01c2334403a806d01c2335c1a680c5004a0df40bf89d700ea0d34070806d19ae0df40bf806b199205042a385a7051e037405b801b0a6a02821bec06d00d2317c076806b1992050429f85411bb60abc06e803b0216107c2a28cdb07020df40488bdf048633043ca80830c920f74671454580da00a400d839307a60f840488bde8913036c01d805d1b910e2619a8db486db031c06283448337031401289aa81c3031c062806d00d203840d881b31902321c4db80e1036201a40368c93035e314c510806703a61224034806d1442019c0e980c9016e10040bbc9c90a3903861a6807501b600ec06480c5016e01b4012838908020f4c070819b0a8a15b41b6846b08de11841ef817713a6193c2b280c7018a01b40348c03191632cc26f80ed0ae6153c69c8e0f069d162626f8de5028115b6081806d00d2145c0618a2115b627a40d580ed030e164c2b2c3850ca1151606480b7080201b4034805d07ba0f8c1b684f114422b940418443085e2ab457683eb0d0d0db6036806703a614720cdc0c9016e10041a6806d00ce074c03a806b1516066c5f581f187c614720cdc06900da01ac63880ed019202dc20083d301b600ec0b5c4df0b26153c20f8e0f09ca10bc22140e1819202dc1c4840107a60d3403a806d00d603840b58d0119f6090c2c4416b81b600ec06380c500da01a402e89f30a7e15042a38dcf055e169c26f8bc917ee07c4289828f05660b842b68c0081c3032405b838908020d3403a80db0076006c01383e107ba0db44f9853f0a8a151c19d85a703b2038413f80a10652087a070c05106da036c01d806d00d601740b580e11a1e344414985d481c3036c06380b70036009c14782b104ce02840cd825f01c105ae0368d2b01061592070c35101b601b40348353051e0ac435d8ca118d233ac070816a8d770a3c06380c500da09a42dc85771a35038612780e08acb01b4035806919f631f46918cef01da1aec3ca4389869a01d406d803b0aca0e224f0c4910a3915962b28586871312041a6807501b60314036802503b605fc4eb818102fe031405b80250036028c23383e107ba0db41c48177016e006c05183dd08ce01b403381d313c2136c24582a893c302dc00d80a313b7119c28e438980da019c0e98a410a390db605b817f003602840c080db00760314036806b00d20174012827d04fe05d465a8ca1195632cc6538c5306da073c076899f0a810d36036806703a601d405b801b13762e1c0ad8b51071212441a680d7161e14741fe80a4869b1244240806700da26ec0e9834d0a390e26033806d00d2) (q (ReplayFast.packedGroup 6 0x30e03480c3143902b62458493018e0314035806902ee02b4053819f03663224639824306b20d140be8c6a833f01a4630417d85c216e20bbc48b092601a463083b3091601a40bb8c8f00d2019c0e481a1179505de06d803b0902061c297416b891601a40338019167500de063806900ce009c040807d165e00dc57f410f88d60a5a058c407084102a602082f2806f09f412f40298b1e089a00dc28f0d71006603a809301c200dc00c80a905b6056c014801b072e110421e80b102ee0e541e980ed01920314033805d03422c44581808307d20dbc0d88b0901be0a3c0b585e91626043c1e1417780d6019c0d08b048163006c014839507a60e5c20f80ed00d6019c02080b10ec62d22058c01b00520e541e980c9018a019c02e80b108fa2d52048c09102fe19ea058c04100fa03b40d880d70162137a087c44508ed02a605480188163153c1578e0f02d604bc058839d044502a61ec868a803300dc049815b00ea03b407080c9016e01ac033805d02fa05dc00c81bd0362074c20083d307ba02a45b28b7b161a0a3c06f81870d560abc0b540a9819202dc20083dd07a606c4076806700ba0dac024810f016202a41f6816b055e137c58a410f819202dc20083dd036203b4035806700ba09ec5828b0913220a3c06f810f1b8e0d640cf427b819202dc20083d3036201ac033805d030e035c111828d16be0a4c5b641d382b605f40de8481091609ec1b5804903a606c403383d307ba0d3c054834c869f01ac033805d069e2d7c1118b08869f06c403380df069b0bcc589427b80ce2e6a0e9c0c900520b020dec01900ce26840de810f805203242ba80b713c210041ed851c803303b4033805d021e0dac00c80b1015e02a41f681d3069a0d3c13d8b56869f019c5c0434d80ce2e5213dc0c9018a02dc033802506a6077c0ec848102fe061c0c0817508020f74580410f81da032405b806b00ce01745b28b4f16f62e3c14781b101be0d4c0e981df03b212040c3810f080105de070803702fa024c0ad807501da01ac033805d02ee09ec1f4836f00322d945a78b7b171e0a3c0d880df14550066076806b00ce0174024801916922d341a7856905e207cc1218b4680330124076806b00ce017400c8b7916be0d3c2b482f103e6090c5ac40198362012407681030192031405b806b00ce017406f801916c60d4c14882e303a610bc0ef81d916d612040c38401088611dc58283e30c41006606f81b101da019c02e828f1c4e371c00c82e503e6090c5ad427b80d6019c02e8b5316d22dfc5c981b101be0a3c1728dc707da2e820bbc0e1006e05f4049815b00ea03b4063806b00ce0174013817716a62da45cc8b7f03620dac02480df051e05ac15782f1133e07cc5ba8b5d04be099c13d85d1162105de04981bd02ed0b8e0d880df0d8106f61ac830b06d905de070836f07d2024c16d803702fa056c03a80c9016e019c0bb81bd08020f4c1f282e308de118423589ad1346159432741bd85b6124422081bd0a390b8e035806700ba2d945a78223161906f603389b907ca06f20bbc3e901da019c171834d019202dc033840107c60e4c0d8839f06fa037c4d78176873f01ac033851d13520a3c4d7439380ce26840bb437d819202dc20083e90d8210bc22184f102ed0b8e1718067069b122c4e189e085c7032405b806b00ce10041f1851d09e226844d489af133a110c0d880df051e10bc34142db818e03146d3804c82fb03240338029010605f42ba81dc82fb05f4171808300ce0b6c1f183dd137e147216dc2e3019202dc03384010c9211044f0864b070226e20bec2e300fe020c03e8067132205f45808b1105b61472171c07f00fa020406380c500ce009401382e316022c1c12f832b02e90b8e03f8083016e019c00d819b014a0f745a2416b8ad205ac712428d81da1b0423f842f0ac20d320e9c5870b06383c23f816b874204ba01bc09302b6038403a8037076605ac0e981a1199e01ac01b81a1198e296406480b700ba03740a0828f0a7e337c245840107c60f7428e8ce119ba066c2ea81b51935074e0b580e1076601d401d809302b601ac0e98cc717ae090c34580d5196e0f4c2b38cc283a705ac049815b01c201d414681d301aa03745ec41d38d160f641e9815b05c600ec076805d17b2074c1218cb885c700ec07681410a7e0b8c5f0824301060dbc3ca8bd485c703b40a0853f1b9e0d3c2a082af0076017401281d3012205fc0c28243197a19ec64a428d82d603841d980750076024c0ad80ed00ba2f7406a81d3048632fa0b5c0e1076601d401d80c9016e017406d81b102d6124420083d307be0f8c201837d073e2fd20b5c0db01c20ecc03a803b006e01740b5837d051a0e4c06480b708020f740d081b100ea03b4070805d1556349428e808307d20dbc694819b053a32b46e38e2508fe060417282e305e207cc2c6439f830e27621c9c0db0076156406480b708020f4c02e837d01da0314272842f073a0e84111847d17f10a360d880db007600a400d8481091611041468d2707260f4c1798bf8851b00dc69381a1818606820b5c0db01c20ecc03a803b006e01ac0b5848b08820a3454881a11a150a36245806b1a16122c24081b100ea01ac014801b07260f4c1798bee82d706c406d803b073e100c06480b708020f641e981b101b600ec076806b08b60a340b58be4851b) (ReplayFast.packedGroup 6 0x52c17a48f7839a0d2a3b6c8f711d9105e2838416816f02dc3b6498d88e218ba4b0c2690b21195668a865519d12476045891c83c70ca408c81e30355248e19a831a923b0dcc01a491981da04ba34fc69f055523de45a833110c520f619a83568583118c20e817305821dc635d82aa8583118c3b882bf058205cc6af481387de0f3a3cac7951079157619a881286fb141c1be40c7858a0b1c01a406b859223da034c06b018e01a202ac0550ab923de165803490d70fcc200485187e611f2343c0630d0d20f6438833d105d13be2838419059613ba41cc5071b61206608c82608f2f0cd418c40e180ca03823cac339066a20823c0c1bf06951dfe0d3815303511dc623182a88edf20f46cb40c5874a34d2034c069018a0d2c17a476d89ee2582033c27300cd1dae18683668c870e3414b4521849a14843214763842a087401a476186260d9a3acc4bb11c11d1e3c784bb13091d1625f84b70f2d192627d86488c5b13fc204862d0a45129625289868e4b05840d2463b8c76148a384c19f1b0a166a371c385016117362e682d083930c440e44417882e13ba35dc3f705811ae61c08d708d5713ec6db80b08d5335d428646398c7225c234fc3f708f91a7608d82968d27090c0af4691810e02140d445318a620f9230ac3730581164e30a8d3c8b1b16342c9468b89ea13ec4304683897e1d82340c339049919fe27a84f7125519ce21e895a8ce312e441c465f8972244229bc5370a1519466ba8d968c9f12f43ea464b8efe12fc4b44421870a108227ec4c309fa147a324c2b7103118e625d87808c1f12dc25d877a8c0b12e448c439383aa0e4a2f8c4bf0f31174625b85d08bcb12dc252c4bb0f210ebe1d283af0a190ea61d48628875f18c41d784a48bc712fc3a345db8bb6178c25f89468bc712ec2edc771096e1dca2eac5d5096e176a2eac5d50e69083610685458a8a350a2edc4bf0d85175e25b85d589761afa2e8c4bb0f1d171e26685b98b5a1d1c25f88048b5b12dc25d87448b370adc167458d897212ec3b744c18b1a130425f84bd0ed913063c684c11245164e3cb84c11259163625c84b709761daa2c4c053014515d625c84b71211133608382db899a0b6a1c9c339072515ce2b88975097a24722b8c4b9096e246a2b6c4b9096e24922b5c4b9096e22f22b3c7dd097220122b2cd990849155e25e892c8a8f12dc25c870c8a8b0adc18e453586460a22298c3fb07a114be2428d730a11048e235838f0245148627a85e28a270754281c3310ef9139e0ea84df86721df226bc00b0cfd05e60b381788997059c2f84491854607141a5448982c217c2232c09f06560f8c287445b882e00d2211c4b712d5100e28083390a410fe6081816103510f8e237862b0c6608841e6860e87b7125c27b881887430cd46cb8d7d0b210e7e71d819085b7143431585ab04420b6a1cac31d0a1d0e4e2d68d8086fb10642774359880a0d621bcc33511550dc60838da086db0e146b84359820e13e46dc434f856e041c435434d89ea17921a2c33513d506260ea8188861f12dc46440f981f204a20ddc1bb03dd0bce49f84b712810b763fd84b70ff90b6e6cc842285370fac1bc428d8a0219ca13dc059072902a606b80a88087010c349425f83821e9a111c0df0a25074e1f484e680bb071c02e41c9865218e20dec04109bd0686190830e833f0ce46c640a581ca02920cdc1c10b35033606a84d6809b14440bd80311be603341e881c5009905f608c869c82ef19c40b5c07f010217c20a0c3f908660dc2070c851000200442e340c989da0bea061c1cd08f502de28184f909fe2632056c7cf11ee041c38440678072019a049c1f30536089a03ac40f057d019e06a856a80bb0fdc229847a804f11a46a5401b80761c9200cc4a30c09002e03480670032024c07080ad0016006c013815b1655009e06480b708020ecc061806900ce072428e806902b60f7c62e401b801602b400c80e100ea006c01d83b30186009c0a0817d07a601a4035805d08c226b41ef83db18de2f1c6288c8d00fa0fa43488c7a8283009c1f183b3018605f2013c0c9016e100200dc0ad019202dc2008075003201a4033801b15fe010403e806b165a002c07080c700ba009c1e9814108c20f6c4d68b3916520fa429882650d3d05060338069133205da01bc46f0355006e00c800b015a019c03489990392032405b81f10801002e05680190126038403a80c9018a02dc035806900ce056c00d837b076601245968b2b08020f4c5988b3d01be0a3c1f6803703360f745948b3901de06040d7800b088a11ec59d403780ce01a40358b2d16620a3c59583d3006e146c02e8aff07ca14c459489ad08a62cea00dc093015a056c03480670032072407080750192031c05b806b00ba009c00d8b2d165600dc59a840103420f4c1ec8aff167201041f4836f09be152c22c83c3088a26b45948531052a0994597401b807601a403381c9019202dc035840102b60f4c0a081a102d6315c5df824301aa316400d8c5482d701a403381c90342032405b840107a6090c0b580db007601ac03489f30a7e150470482af09be2f0c3408bcc82d700ec03580691782318c2c48c64828301a4063806b18de31ec648828f0282128c29f8e090bae1aa463b82dd18cd02b600c809301c201d40b583b3015a030c248817d80d2019c0bbc1c90a39))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc5db8135174a003c1f383e904822eea007cbbd067e2edc0708bab09462eec00785df00c2290c5d1823b004a00ac00881b10ba62e9a007c06101c22eac19f8bb714862e8c11d80eb149a2ef4251800f17660a8c5d6860b0b2e17843c185bd177235345da40eb977a293409a8ba51776114c5dc844500c203845d5833f176e290c5d1823b0946003c1e38bb3096a0a8c5d64061949a290c5d1842f17760094015806103622e9c2e980cf04bd01860ef8a43174603ac170822717660cfc5db80610476389c29581d301c22eac09a8ba514862e8c030823b005e19b45d6825d0cf2099c1a88dcd175d074e1d28079045903ae5218ba3047603ac0e985c91361089e19f8bb714862e8c0708bab00c208ec17281d30b92389c2958981054a0e94049822705422ea2152c23b01c214cc5d542a1848a2bf20efcbbb026a2e94018808317720fdc0ef41d3977604d45d28031019e074c04182419772077e22983d083a703845d58a431746018411d8e2713022ef419f8bb70476128c11540e1977603841508bad177a020411d8baf046a290c5d18061054a2ecc0dc855f0166074c23f8583019e03ac0098241174e0d4c36081b9085e077c23b41d3826a2e9419f8bb7088a114c0e98bb8848303841508bad010208ec5d7823514862e8c03082a5176606e42af80b3177a033c5dd8135174a0cfc5db8241085e123413d8d59177211140e9424181c22ebc11a8a4317460a945d981b905422eb4040824084f70fdc50f40e19776177c09a8ba5067e2edc5218ba300c208ec01880250056004c2e983f3174e03440d880e715fa0384217848b08ee11142298bb901060dbc7128e470bd200fc01e83c3176a2ea41e9827a81c32eec09a8ba5067e2edc5218ba3047603ac36080e101060ecc5dc8bb508a635322efc0250056004c0698de88b9300bc04082651759090611d80eb0d8100462ef8011075504d65de8a471756290c5d181b5067e2edc11d84a307da04d45d7823514a60b942e48bb2826b294419f8bb707da291c5d58a43174606d403f806104760d846ef8baf0482006409a8afc94a70cfc5db83ed14862e8c0da823b00fe291c5d584a30a652946012802b0026034c06883f31775293611a8bae8d2b0fb45de45c985462ebc5d682350cd90cfe1f8803104aa10cc5dd422780e600141134241846a128c2e4824084772ef41498bae8027004c116c62715f9004e009822c839700fc6e4401380262e8c0e58bba8027004c5d581ad034603745d7422d845a2eca11ac0df01ba29345d341cf87da0fac5db8bbb14162ee2009c22d0026073c5d381c1177508b60e68bba839f2bf406d8bb3175e088c2d182350a56073c5d44169867e04d623f80050d29004e11d8bb0801f06e403082e5001e389c0b48981002608b2007c00d001e04d20efc48103bd09061208ba8949f05fc0ba429183660a4423f4a4d82b22bf2525c269056119b6040866c949306b40d88bbb17460fcc245843508f918561ec861487eb114c1fa424184822ec211ac2351761291e11e8bb0948705345d84627848e2ec22dec4a306d60fb41d541ab8b7a279204ac32b012a06aa254c11b0c4d0ea66d783a9095119662d8865894830de44714a3f918e0cd44464a3b90ba239419888ac946f28d4415833d10d928d619c833510351db63ca876c8953125425441d981b60762519c8cb0e0a041c3e54a318b62306a422c0df0aa904a602b81288abb0ce42ae4691908a224c19888cc806700cc1cb4125824a0ca4236869083df11040f74a2f9a8635f469f408986020222508ca11033d173615c85cc828b0d940a282f4945b06145eb4a2b8306076a40cc32306bd129e10c8818802f00c420d84a7002e0aa2513c38d07920f92511c32704320a02082c2bb020a0b424d3c33513de20f2066cde50199134e30889a709a6128250fc4531ab107e60f981f9059d286e53483a6853b0a741478ab883db07b43b04a19861a0d7a506cd3f04960a02505c43304a51606010858086fb0df401a491788de11a4231891693af13c428889d686330cf415e83188b6328645058a0c81b309cc06c8d6a86070c0c2d84a19830e283250bc18703022f3a50ac0d500e5284e1f882589423208c3334a0f975630340c18c14941b2f6c0c08bd09417061464c43a380ca0e8c23f408f8072023a504c0f3025d2816183836482df01340b7461587de185218dc2bd0635005e0e381748023004400b833e94070c8c140431586460c52500c1e5064a1d824ffc059043d1a5e09286968a3f13dc261851e83c307841a1836493fb0c844fe46bd897e1af2180c3011b3927f618085b093f70c8c1b149938a22264a4e8c9d11b2d16d628085b51b190e9e1f4836f074d0d6e1ad851c93f3039c245886a93df27bc2e5407588be01d2414c829032127de35a8d4493eb35d46a249ef8b7627924f5c1071b01279615c831a93c7041c21349e185720bda4ebc45f0a39274e15e833105cd272605182888407080c13249bf864e0b0c4dbc30504c5206619488188ed70c843b5404381b2010a4c6c45d131926c60308dc689d706bc27549ad836224624d5c07f136118de1938636935310240b384489347041c0c8499f9b5a35ec0c8499d8882210a2e6c5cd1079266e042808b07c9265e043808b05550df6035837c8cd70c9433542fb85f60be4118834a9323) (q (ReplayFast.packedGroup 6 0x67c19883350dd21a4408382db0279067e21f853308520c8c193832b087a0e4c0cf82a50b0620fc14689428b070cac21e84290a66067c1528323064e0e4c0ea86dd051a1c62152c94503aa1c6a0cfc533054610a41918327065610f41c98445085e067c152810703aa0b6c4bf42a585721d0437482db0a76350c2be82a4833f14cc151842906460c9c195843d07261114217858303aa067c6da86e68b071114217819f0dbe041c16d88568a670c8c193832b087a0e4c15182b90852111421783570b96173c2d585bb079a0b444f28161131a121429981070e62067c36f4533928a067c41f42a388520c8c193832b087a0e4c15187ab0d8a10fc3d181d504f61ea2151c42906460c9c195843d07260cc4151877d051a1b5c0ea843f10010a8e193880f08520c9c195843f0ffe0a8c36a442986460c9c21487cb064e0c8c214879d0f9a0cac21e828d0725139e25b88ea88530c8c193832b087a0e4c15c842911da20bc51987950a6510a61918327065610f41c984290db61334413442989f61434214862904660f466a383d087270e4c43487ad0dd6041c16d8870872710fc1c987bf0d8e1edc3cd833903aa1df43de439389ce0e4c083858287270b6c45283931169139e27388168b071bbc2c186d88727162c15b8501072622bc37b458b902e0b6c41044e79126224437784e71115160e08386f90dee15e619c8db483f715dc120419f86620af40fd819e8aef1bd4083888e8a67366c6c644b5911a27ac37944a78c26381417a44a39c0a0a0a1a2c209068912360c0883c886310f425e84b906560c9c21844798e02041c46344779b16278a22dc4350b8618ba227c94b099a1ce221cca37147510c639a8241130a13344a34427866a2792211c7b9111a1bcc26688aa8407138c26e84e909da080a0bac175055503fe07f817a87cf102421843e3867a09321e8c33d1b190f262118970878f13ec27a88488227044c08f803485b306bc16c43af836204ca160c45f144d005e1e48016805f00bc160437587d226d21a9c46b0c850cfe18884a683ff07fc4ff4301807228520f0c30903c10be622f86068387070c6ea42e589f20eba160c01f058102de27a80b685b3035c51541b5836a2822135c5e10a9227ca047c26b011d0b5e6a8837504aa26342c540c989c2032213dc83d14da365a120c80b04821f24406827b1b690b4e20283e2854f0cd431e42a58c5616ec18d4241900a0c4c12081d1040a178a120c80b101a13d4120852f0ff90a8e0ea8a10854318344fd427b866a1eea12fc4ff066a3694411852284bb040c392425986620c6c0c0877c8483202c12084410fd10906120825907fa1f7a12cc3810fa10906120843f0fe109064e8880c80670164019821e847701f402f80d50b8908d625b8682846723340838706845b124c17e422b85720b4a114c4b70ecd089e0f5836684030af431141fb8b6a190432385ab0b76115c0c8883d0afa248a0efc3350499076e0d881da83b313dc6df41d39b52073e32085bb0c0236ca0bac17502f6071c15441cb811a09ac32a41a386620cf445c4183845e20e207dc0fb08b505a625e84b9130d052619189d6827b1e54431413590221122022c04501ae060c2bc816c81d7086c14440bd864e031c16b40ab871e043a050c3210c3d01fe1618305023a0b6203cc2c3060a185a038c32b034901b61618305107100ae1938219060500960e38d488027138427682f88023041c6d58426801f12dc451400d88da1a72003c0e501410016192836280070c841804001847600940158011000a2eac0008a431746001c069862715fa017c6e48003007a26c45d482e101d500065218ba3000e034c05d862715fa003c00989cd13960204041807f015600040068bad17722e944f982010cf614fc12e8d491b9e113c096809506b615da002c00701a62ebc03683510292001c069862715fa27cc0158001000901b600880070176004c1a5402b800e290c5d181b100e100165d78a431746001c06980bd0c4e2bf402f847f1c4e3724343853f13020014217807904520e9412c8bb680232ebc00380d30c4e2bf45218ba3176606e4008802b0c4e2bf4036803d175203ae0fd8007017608ca036ca4317462ecc0dc862715fa017c00380d31b922ecc003806d00e303a45d3406d8c4e2bf403f8ba50002003c0098a4f00e100ae0158bb280c3123413d402b975e00ac03f8ba5001a0b845218ba3000e189c57e800f002603a45d38353149e35b2015c2e114862e8c0dc800701a6189c57e805f08fe389c2c18e0f14862e8c0dc80070c4e2bf4007801301d22e9c5d7815106a62e9452781d8800f001c5db862715fa2ebc11a8479176a00fc4ee8007176e0fc41538369142600ac5dc8bbd002601b407580610e9a2eb425a8025078a0f4c2c58bbb0872123c2f740eb975e291c5d5828f046a00ac5dc80830c4e2bf402f8025000e2edc23c81cb176901865d983f1002606e40d98ba317762e9c21c87a68057001c2948bb6804b073c5de40078d2a003c009800705c200945d1813d086a2eea012c02b03620092003ca47175601843138afd175e0a3c1158e090a7e165c2f0802b046a27cc0038a4907562e9c2178bbb01c30fcc12f406189462ef2015cbaf148e2eac147862715fa08d402f8bbd09460fb42fc8168804b2e9c0ad8bb08023068c5d5400f8062) (ReplayFast.packedGroup 6 0x92c3344233823218fa114c233097e08a2173c879096e21ea143c09f050d0ad615a88ef096e23c2163c4b712050ad625e84b911f90a561b5838a84ff07941b3425788be18820d0c32b0501002e005867d096e135a053c32b07310286053807281130c4c0d080a1011202d416382570ec609fc33084bb0d3509fe25b84bf0cc9095e18980b5034213b41a984c0844f0c4c113408986420484044423391fa12ec3b24211897e1d3a0fbc26917c507d60b3862c817f02fc1a541d389f20f1a0c6cd41052d062e20b837c8313107420d8034827707dc14a8256816b0c9c32b40a5816a029437c413589e21662098c7450e8d03fe19580fe821b058417340818596058a011c32b010203fc21f8081004604c409d8189114a04344b38167020e268c2d485af1bb20ec409a41898312020401183c8831304c40ea8233031204ec0838830831304c40ea8081004610f449d889102ce020409888910276269c4a8413180460c8c04088d701020c8c098843d119504c6040832b064e0c8c098887102ce1c12098c407083e28cc41881310be504ee01183270656020436a87f70f7a059c09d86011b1e10f43f5413b81020c9c191832b087e1f2c36a87ff0c12365209ac427031225fa086c43d128503fe39b84b70e79020607f810d01021972098c5ff0891010e0218e131c69043621e843f010203fc08682db1115043607f8081087a04c419582db021a1bba098c43d01fe020419182b4821b075435a850d099e0e5416841098aba21f207fc081087e0c9c19180ff02121edc3d6810d087a1eca086c1d50a9a1212084c43f00460c9c04081090fe610f43f2810d0be620c2086c51b064e008c21f808101fe042421e81310fe61f940b385ff08960eec086862b098a063404683d707ca1f6a098c7f30fca101c1bd8425078218cc086cd971001042607f8023064e0c8c08487c503aa111a084c0ff064e0c8c04081670212075421e87c3106235fc6c741099b5a15fc2fb8831021210f43e14109887a074a07fc32b064e03fc21e86cc81ff0cac19380230d9e020441883c10c6636bc3694081826a04e4193813b00460cac0868081085e0c8c18580ff021207440ac845b0a1e18ac262813102ce111c3e24131989e2d040c580ed026200ec06a855882130cac0118135061603fc09c813b064e0c8c0868081085e042418b82670b62060413e827f189e32a464f80ed0262011c0fa8210821304d409c81030616057c195802301fe0c9c09d8323021a02042178c5b193203b409885691bb60424197845b02ce16fc3e2445b82760c9c191810d06560c5e36483890dad042662d80ed1932040c66982f5062e08dc6658cbb04fa011c518810881ff03fc6f981c50c2d111e13d87f883a71fb419a81d2826b0204193813b00461e84191843f06561b143ce87a303aa04340b3843d0f3e101c09a43bf89721f7209dc13b00460cac1918447083e041c23c86ff080e0efc37d4447887a0c8c09d830f861e231a09dc10d00460cac09d810707121c2c39584070e720efe29c8420854b1c8c25b8726827710f4086832b02760e2438d413b854a008c21e810d03aa09ec49e810d054a059c09d43959b2216ba17dc1d50d6904ee15c850f072a18ac10484c50b76179c18f808d02750a9621e810d087e008c19582a505f624d40b3871285f710fc1958023021a0ae408387210a1e18ac11080b1072a127c39642a5887e0cac08682a505f6041c39842fb821a10fc21e82a512890b9e4f78356821b10f4086423384421762086c3270656108c193810d0f66008c3da84070f5e10841e086331b2e1efa086c32b064e15dc25b842281030b9c20f8323064e0cac040810d087e0bec08382330f6d0bee20f802306560c9c37886c70d56151424f842285cf0cac04082e7087a1bba173c323064e0cac040810d087e10f4445823383aa137c17d410d8dd61eb4083843d10d10206011832306560204193810d04661bfc36484070a8a192424e87008467041c3e28167080e0af427d850d0c5616ec100831f09620902086c02306460cac0408327021a10f4464410d89f6143431585bb096e1c04086816711a504366f6843d0465020615e84fb085e099c1988d430efa14ec31586290c6a03b44d685bb0c0216cc22b85690ade34fc18d82e706aa1cec6ed85a7010206042be829503ee037c1718257077e111c2038a4b0a8a0432218c167134d04ee1258282820304ec0804415896e09021e5c167080e0f2c18d41d382ce074a1d4c79b0db2041c40b42fb8f7e1be40838892846723643e688cd04660bea05ac0a501690d36109821b006902960528707067a1b6a17dcdab10610ad616d8868833f13dc1d4413d86620c6a052c33506621ba2034c1d51079008e195851b08b6008c0cf8473027a141c20a851b132e0c8c185806905f5008e011819f065611c421e8431064e0c8c492891f0e22243446187e111e60e1423b8d948047146c195845b033e11cc09e8507086210544cb832706460c2c17d82b50b822054034867f069a143431585ab059e082419184a70d760a0c01180a480d30c8c034832b0a36005c03584a7013a086c1414429896e24ba1c9c4b7110d0d363e087b10fc60e243f042a5869a109a151c7fb0da207543e3419f827a1054195851b0c5e170c30e8529055104f621e832b064e0c8c1c984290546))) (q (ReplayFast.packedGroup 6 0x68c285863508ae22bc0d2810712823624198888e834b13ec0d1850b0c6a115c31585bb034a09020e4c2410392110412082b709f6142c31585bb115e096417d88a28393110427d850b0c5618d422b85bb034b151439786f5066234fc281835503ae15520d1c241056e13ec38181a5034623220d2c86f09f6142c3148d47087a23441f188ea824b01c427d832b0176142c31585ab0b76049408e846f013e18fc0d481d102c204f43be83391165047608e842f00e202ec27d850b0c5618a42d985bb04ce07240d288868393047421784fb0176142c31485b30c5616ec1338071097a22a40d2c2bd066204f469f89d30a76069409d412582060464173411d89f602ec28586291a8e01c408e892f0d02244a08ec4bd02d21a044ac40bb80e202ec47084bd07fa230205dc07111ba19444754071823a01c427d850b0c52351c31585bb096e12ec3a981250f2101c6038843f017604740e484fb0a1618a46a3862b0b7612dc21c877d042e07544508979024b049469f421785521ce20e4c4fb0a1618ac2d58407096e0cfc27d850b0c52351c3dc8809145e04962568402823b13ec285862b0b7612dc472886d109a12b418c40bb817610fc03840bb8982047405d856a823b0cfc03880230ad6350c31585bb097212dc3ee85450412283409240ab83ce08ca038c071039202ac27d821d0a1618ac11085bb096e12ec2ed85d70eee1d4c12c8da080e301c40e4811d01470c4405184e90c6d049625b83e6823b02ac10e81c909f6142c3148d470c5612dc10b811d080a049434088ac824b13ec0924217911a0bcc289871483930874038833f09f6142c31585bb096e093c1a94125945e12c410040bb896e0f9c2b885130a8d02ae2208071043a02ac27b80ba815701c40908125042e0a4405581c8849f13ec28586291a8e1a04127421789820cfc038c07104a2085c17284b707fa0efa172c3fd05ad085e128807109f6142c3158221042e12dc3f787e70f9e1ae41fe87dc842f09441fe84b909f60874285862b0a8a082425b85bb09820cac10b425180e2087412882e5096e0a8c281842285cb094403884fb043a142c31a84570c52351c25b82e5099a1c74340873885cb24fc38a8d890662108a16bc575099a151a128c4b700e209443fd87ef0fce101425c85ad08ca1f72128c4b700e213ec10e850b0c5616ec2d582b70a8a082425d82d70bb61e143bb84050ea60f6c12842d789720cac2038217941a2212038c44100e102ee25b84bb0bae0bec3c2407180e2087425b80bb023b1c7417d8954817712dc05d82a30a061ee205dc4fb0a1618a46a3862b0b7616ac6c084b701761cb412c88a0817712dc34082fb0e7101c610e844109f602ec285862b0b7601c425b84bb06a61e143a98a2f04a212b425882e48177047405d80a705ad047608e82090a8a12dc2bc8808823b13ec28586291a8e029c25b84b909ad02ee10485450679028e2798327016a086431b89db023a0a2405d80a2817b085c05e44f782420c4405a44ef874a0dec1da44df881e1dc403a421d896e10e410e4203896e19c205dc0bb04060a0226bc681124d0f9e25c888486a71ddc344889485af12dc32f40ab89da02aa162c4ff07cd023e06a808e802f118400b402f806200ba148c41106a5036614780d8822f0fc416b40eb81be0a42063c09d01d503061c2838310fd02fe06080be81570b1408b80ab018d133e19181ec898b21043d284cd0dc10266195809901d5008601082131391116e191845b1405129e5078a17145a325a24dc947099a1cd223cc5d50b8e176a127c24f10b9003e00788a088ef11dc3a484b70e9511de25d84bf10b111c622d828085f70bec6a142519a8618d422b86290b6613ec1988a2f0a06274c1aa82510c16075c6b5424f91ca261c3c888ad049e28ba154c28d0de506260c482a888bb0b0c09089b688b71624142444b87fe0fec06844499aee13ba212c4bf096e1e4a20ec753097622a220dc45d0a390e5604682848007000c0a9876a824f05a44934117824e045a19ec4b70fdd0ca646784b711a10c7615c820906390c1611a8304839b07340684117822e00d208ac11500150c163ac875e843b239429088ce80ff087403f425b864e0b0c4df8305072a096a173cd810481073e19e8d8d02ce073a084c2c7083a04246cb862907a20b9a18dc32f042307444fd420d864228620d2c5f503690426212890080e32804084841d042201c41468109083a08440388521087a21da038c87d120222e42368d430a0618ac0e885bb0636046c0b081a500e20ca43b4820d0fa508461088109083a0a34224421182121074224887910ea2194108833f0f5e137c16d81d1097a040c20d444990fa240445c8d430a0618ac0e885bb097e12f418d876911ea05841958447813e11bc0d34425896e241220ec833096e20d220dc63f10e500160f480048347041c45741098212209408481a310c9042608483310aba20da20bc32f06290b1e16388fe811304840444407831a166a143c32b050d063610480a68017002c0c64189801606220c5c00b03150d36005834c8227002c08940bd801602f207dc00b01f50f1e005891c818f002c063406b801601aa1e0c00b0ec50e660058676872b002c29240d18016034201ac00b00690df60058d4086d7041c414434b89f21014284862b0442080424d8d70862f) (q (ReplayFast.packedGroup 6 0x53e0838603029d086639c8809020e252a10bc647049907ae39e81071299063e0f5822b04120a24140808d0496063c2bd859083d716a42d78dd9076216440c7824b0729060e1c287d4824b117c2078124823f0b240c141018832040202dc07b00b500b610281eb08b5007600e802d072e266a04ec137010206ec0af405b813a047c1c7805a842b0a047028248841b05e401b42018b5616ec0f641158426086c08a834c83e705540ac863e83db064412e89e482f32804045414f82ce363a045c037005612dc045814f02f20904430868b1166142c2a2862b093a10f41008965029210244b941798482022c4a784cd0e7d053e2f8808b896e00ac0a7824103e6022c0f68d970c5616ec0bc85450412280c12583190ca2228a0bcc323099a210c0a48135103e05e442741f38dca07b41208d970c5616ec2a282091406092c18c86f483db07b4146847683db12fc25b8756829f0ff4045c02b082a12f40108209096e151441d4021829e01e44938021029e01e445e870d0116246c0ea827b1109022e015814f00f21f7403c814f0e1a1104266890880f300ac010814f011607cc25c88e102d2365c3148d47041a07b40c48079114227dc44a41ed8f720cd40f6420d8e3a077c37941f3829e12e4045856712b21cd41ac8441128d07b629087ee831318ac31a85ab0b76115c038408b805610f40a7808b0acd053e01584bd096e24bc25f84b703e6062425e80211b2e053c31a845703da365c31585ab0c6a115c2dd820d00e235d445d420d90ce220c0ea843d13ee22020f6c1ed0f8107ce2208189805612f40c48415096e133448541ed8fb601a43d84189896e1c3a0b1c10705aa127c2b2414f9b2e18d422b862b0b561bf437686cb1b4a20f41d084d901be154a0a2c43d0eed00862608a0306460c541138020827700ac20a402180420baa055c45f0155046e11c84a2808b06bc022408b85ae126a044c0890235021e043808b055904861e38188822310244f040fb860e206206cc3090c9903361848144817f03342cf40bd8a360a2200cc1f301b2006205bc2df0eaa04ea05ac0bd006901b64bb873703aa238a015c0b5005601b4098407f9482262203cc86d11420754379406d80da00ac0a7406d80fe053c188806d045e08c403c86190606044428a80be80ff08342208003029e0c4410684c1016e14243148d4700fe0c1407d866303da13f4352407f8242186410a829100fe1a5c161800306fa0f0409b816307fe06ec122815e841b13041fe844283db261c4ac81df115103ee25b84bf0f321de40ef875680f3085400184f300f201b409c8231046e1e04004815f089202fe28382c3000613cc03f8079027202fc47b818b01f600d41bb843a83af075c0e440b5862202d20ebc56d0aad07262b68984834b1c741d28732825f2d2c0978cd482cb12dc4b840b582ca02d410c8a231c0a055412441a3834606944a44165800605920d2c381070a24920d1c383070a24320b2c0370261053e0018036827b144420d412f8766335a092c69f057d000e186876b00060c840a7824504c1000e190830d04fe000a08dc93f0702246a044c383070a241a001c321061a1934186813f000604bc186832109e60d9c1af83ff07f60494190830d06ce04bc044835f03a2264c1cd816502120cbc09e85d1023504f609e85e50b6e12dc25d84c30f15046e08d885e827b1a2c28485db0c6218cc1d683cd076a121c1c28974811304bc4c9830d01120c843b5820d037e04f408c847a82cb04bc235861a827b054c13184ed09c625ba097c089025e27f411c806c825f0c84186836706be046417e403180620e5a044c089064207b4221412587320a140f88470823b03742d082b282371cf44a688b1079625c2000c03b0072000208cc0cf0f0d02ae20784df06e60aaa051c1df114d01c6213848d032100de0388037023202ac0518476806f01c401b811901561b9412084cd13390466038803710aa20b405586e503aa2702055c11907fa02aa08cc0ab087e00dc038883b0156218442384411086365c31582210d7220d2055c071006e02ac08c883b106a00dc038843d108621641c288611b2e18ac3088221097e10843a584d1014e0824250411980e200dc25e8858815700dc038884713ea215201bc119006e01c410184770156028a08cc0710232046c25b84c4823701c401b81190406079c25b87a510820b6c081863f08ed0466220803780e211dc01b811d00e2143c31984b7079a20ac429811b105618d422b81190c7e074442e8a3506ad00de01b811d00e2143c31585ab096e11dc42987a5098a210423284d5031a0b3a01bc11d00e212dc23b882b10a6143c31983cd006e046e6ca86e0806f027c08d832b0c1a00da08ec071040503ce36181070ee502ee3618107023901c627d80bb0a1618d422b862b0b7603cc038812511521e341988d3f04da0d52092c07101e602ec25f8757066236d43cc411d88821dca079c125023a028c08e812504ce01c405d84f701e613ec285863508ae18a42d9862b044216ec097894111460af4198813d1a7e274c174835709d6059409d81810b3a3684112412f89f6142c31a845703aa199c3be8331116503ce27d850b0c5216cc31585bb0e6a1c5c37a82bd066204f469f89d306960ba427580f3027617d4097411d80e2049408e81a303920ff412082b709f6) (ReplayFast.packedGroup 6 0x21a047c1770cdd021e120816b0ce901d623181a700ea0704092408588aa085a041c6ad096e1a8203ec39d053501de03b82dc80f312dc4af40778322003a039c4d9001d0116074804480cf0c2c08f4061810e048202cc87900b20b3448088ff073e018405684410ca223e2030c90111fe13d4084850b0c5616ec3b7820900c222dc11480659406092c2c8832f01f5018648088ff09ea142c31585bb0ede082419a83a1037e092c0d0876480b300ac3e7405784f6003a028c4cd05e501261e98078808311bc195809f03520a1a01dc1671bd900e62568031866a16da00ac0150d4e341200ac031198a051c028804100762d8463680391a0634041f48031198a124c6828015185203b40188cc50072340c041807d14fe2a0402283e107be147405c8be701aa1b044d581b9194633f40ca835b0375010621780571a0900ee00a8c2916c200ec0208c6d0072340c68083e90062331467f865b00923414217812b088a0dd42f5852b00ed015e01880e11989012602485950bba17846b1854901422462028c031012101061e98040808b123c43540418062331403e849301a500c60228d050072340c3538d0106de0fa40328083002a30a403e8a7f15020fcc245840107a600c432d809519ee341c06f82931c4a0d842f482af0b4e0f140de84af17ce07c413e8223069233f2018cd0507e6122c03e840107a600e468186a71a020dbc1f4801518520f7c1f08be7030e06f42a58459078a00c40a58040806300e453f8a810a3a019c257805904f200c2022cd05002a30a403e804500a22d8401d80db00e6150415783f3091610041e983e101cd014603e8045029600e468183f3091610041f08056808b011406f8cf6808b0fcc01c8d030d4e34041f4836f008a33fc24580510b0a15a42a0801518520124032808300fa01cc5b080951c4a0a2c0a58c6d01da04b4030808501a207340e38cfd19460cdc1ae4061808a00546148cff009200e468186a71a020fa41b7848b00a215040398b610296015e0208be680a317a401c8d0300fa0fcc20083d303fa0f0a022c6a71a0200e46818015185210bc21a83a700ae31b201cc0391416341201cc06117ce014466280151852061c0478cff009203941e9804516c2196c01c406187ba039202bcd65135901460288be707de0f74116405182b201440468b6101aa015c5b0842f011e33fc00a8c291a02196c0ce853f0bda373c2ca80af1a0a24641154051811e056402882530cb5014600a808f18520184651818502b22d8467f804900720f4c028406180c23412054c441072102460ac8cc480cf2d84672806719ed023e1ec80e480a300546148ca3030a2d84077807d022e196c180853f0a820144157808f02da1114409408f802a30a40c2807d036e341467e83f70732023a020c0151852061c0208c6d01da06c4048842f01ae12cc085841f01ea0f4c05484810885035e00a8c29030e035c03e854f0b0e06f40ed83d30902034a048c015185226b42b482af07ae06f2022c3d307760f641ee80eb19fe2f9c2a785511c1e0cec02280f71945011600a8c2901de0b640228593036a024207bc015185234140e384530a4e10bc21a89ad18d903961f7807d01ca100207ac9f91a0903ae00a8c2907a60f74073c1bd17cd023e679808f19ed005600a80e58916341205ccd07052633da01cc30101aa169200ac03919fe00542218153085e05540a18cc516c231b406d803f017201cc29f8dcf075e0b8408440b9802a055422180390cb6015e2198d04807300e400a8442807300540aa8391085e015c680814318da00e40a98cc480732d841f08be707b2340c05c83e906de035420683d300720eac2cf81b10a7e0e8c6e7845909ca04cc1e280f501ee141424b84c705fd00e65b080d5007209aa02bc0570ab6005603e801501a721ac68240b994360c0200ac3d3085633fc0aa8b61083e054c21e8cc5002a284c32d401581b600fc039853f0a82373c1998295071634041b4801507e20954217843709ca31b204ac1b10123052c636407d9a0e039c5b080e517ce00e406980950172196c03980b91a020fb46828cf70526039c5b0805f01ca2f9c03e80e9198a034c29f809108fe06bc65140b99a0a025467f8cf70526039c5b0805f01ca2f9c01c80e9198a10cc1298d0307d60f5414c8ca30b3e02462a082af0a7e025467f8cf70526039c5b0805f01ca2f9c01c807d01d2331406980b901d611fc67e81b118da03f404883d51a06114c0e140b987da0fac68083f51a0502560a08d0107da33dc14980e716c203945f3803900fa034c1138e4701d2331407280e7017229fc54081b3035e06c46828cfd194631b429386b7089a114417781430b86078c04a81ff0491089e0748cc5044e06c4682822b886a31b2113c1411a020fb467b829301ce2d840728be7007201f40698e468283050468241a98352092c244410d821a040c0c885a91bb20c5c2c8410d88de027c195863f035207440864225866a027c11285cb0b5616ec0c883f913c9089641e81d1088e029c0b08344843f1db41068438843b00ac12041cd87e6073210dc44b004107f62228474837f258429b4163844216ac0b1407188ae10b422a8070833b0004039418b800227ca080c78503aa1d7a018c1fd0056087a00fc01f0061004e068819d037e004a035c06b006a062c02682cb0201)))) (q (q (ReplayFast.packedGroup 6 0x1164c48351115601fc01d8351009601140d585cd02c22634036404b8262012c47180411311012e2888463064a007a022c737020e2524022844112ed011639b8107129219cc0ea88ab054e2622021c1910a7a16a2020c1d7115601041bc810d02fa201a020c85b115600ac1bc817f100e363444f87090c82082413a85bb0f1e03fc506403f820e06aa01dc02b100d00ce26c81910412021a000c00100d5009e0008026803f000428e40098fda1c6c2658892800b00dc00f844102f20014252803303a60024286862907a21aa4007400982f2214c1898008806710f400fc003000a2804072400982f2217427a8009065e0d940e8852e801313d44944005803e00145008009004208240bc8033004208240bc8d970c5616ac2cd865110a500265008005003e05e41898009089e13d401d820510320744197863a807705e4429872d069e0bca004c3130646206400481348067151442e4005806600ec6cb862b08d207a4191801f02f2001419785b7040222a426188a6807700cc0bc8001130e07a4191813d004e08144fd801d02320ff41e78927077a091c0ee4033803e05e4001803310ba0adc27d88af08820862019c0010646007c0bc8003006604f400e803f1b2e066431585ab0b7600ec22080f4807f000400f8033064600fc09e801d08ce359c02681791036059c0b78247147100fe0bc80e6806705e415486e0803f000c0bc801f05ba1944404401f800605e41fe8566803b024401984bb007e226401f801f003a00fc01587f4807f12dc019401f8ea2007c3ad8389079100ce1e4850f0c52351c00f88d5137a226a012c4d9057200f200ec3c9003a25a46cb839f0ede18ac08182090b760104302401f9402007600e896b02ca007601f8025003a143c04882a50312007c28780330c550076012803f003a1bfc266830e804b00ac3fa802b004a12f41fe87d8807f1104012403d8c6a115c31585bb107a369442287968067058c4444025804a007446a84b711a50096015802505ba1c844b3850f01220624007402587921944048401d803a183c325801d804a0c8c06c801c804b00cc347802b05ba0074012809101f60d0c1a0800f0ede082410d4033804a143c31983cd012200cc6da832f054100ce019802501220074015803d007e1dd46da89f7065e0744502403f804a143c31983cd0c5616ec04884bf11321c8c15c839f0ede12140c08271063d00f604a8742806700ac0198241096e1fd2019c43d004a02b425b80a1004900b66978b8b076634d2012c01d0c720c8c06c8639003a00ac3fb8729113a024419183091032081419781d1004a24ec21e895308ea0214566824b026a00b2012c107031d007e2668936803b00741e4808b109602442a28d97004a08243158a030b76092c00f40258ef602442a28d970c5609c42dd801f8632226200ec02b0fee022c3fa401b82d210a4493400780562022000c01b0002137428c84f10916110c0038159047e1d8441c8347022d006e00082471595001e0ae8001800226cc000803f09e2001c4dd848b088610d44cc89c707da26bc149842f02b6055c4d080e9132900060008007807e13c4219848b0885000602c803f09e2000400381a309162074044400789e20e4401f8aab15b601142458a5908862b84217843505260fb450e80df158203b408f400180b200fc27883d30002001c1d98aad0916110c57684350526288400d8a73008627a41ee8ae5158a0fac0ad80d114b5006e1d982431589001e278803f15562b6c24580dd08862b84217843505260fb450e89ab147a28745558ae105260f4c01f8007007a29c408e80d100860d4452c80e113cd001e5558ae10526037401f84f109e600744f38053000e099c04f82b101f2168c503852b0035001e029800701c6065c349401d8a2e023402e83e480030f4c27884f300022ab41f089e9017e099c139803314e500061fe83e100960f6401f83f309e2110c21a842f003e145c28c84f3003a11ec06180251a9e06b43bf83630252057c000805f01060a7411e830b094e0294541408387d2020a02fcab115ea2894522829307da26aa00ec3e100960f64278803f088610d400f8517003a0f4c26d844508e605d4225817f0516017c4ec89ec80bf012c02f83e906ea17ac059852b01a6167c0c589cf02a606c44ea411f82ae281a01fcacb138600fc0a68a28807f056c53081b1156a2be414980dd00b2047c56e803f0766020c57483eb0a522bc208fcab5052613c41c883d907c22bc408f89f081ab0a4c021404b81ba03544ef403d807a26e402589a4807b00fc01e8a70823f0fac11d4117843e2af202cc05907fa0ad202cc059058e143c31983cd096e120c47d40fd84f6074407e41098a420cbc10889f681fb0cd40f640f785ba014439640f5896a0ea2075c2dd0b22003a047c655011e07dc5f940e981da037a073c02104121514101885881cb16e423b85d5069e176a039c07305b901e603c89568053036c01440e18326066a041c0831c8d037e04182e281b7020c17840d781060bb2069c0830abd0346041852c81730e3c1be40af8706060a042c0850b2102860508936815b1c9c2668938814313343914095897e1fd2048c96d096e25ca047c655039609bc676408782060102041c08f0106021c25b8d970d65023e04180871b2e1a8a043c62b0b7600ac04785bb096e) (q (ReplayFast.packedGroup 6 0x22a2007c0390f2d002628786290bfa367a000c4bd001e00040048a01118a22fc6cb86291a8e147c46040098116000425b800900ae003c01481490056221c00e850f0c561804004843d0002008c3eb89a90d9500a60108209118a219c3b787c1064e1172007c00f00020e4a007c00f0002002421e841f02760ae4011817f0d0a245427c850f125622bc314849503b2011c17b820b081603c406b85610215008e0008021063a143a007cd970c52351c00084b7137a221a004c02b0012143c3158209097a12dc2d580010482136444340098012143c315822100020164007801d0dc60c3c25e890f071221fa007c05700021444010832b08c6007a004c0590a1e18ac11085ab0c220004015806d0412003c25086250011003e05784d901810026269864e8003016409d850f0c5616ec2d58057001e12dc0008033112e10f40c6888f070a134a000c029096e003c004813b041a143c31585ab00ae005c37a86530e3e0644011810300ce031c24c8000805312dc00484610a2204ec287862b0c6a015c014843d02c601344a74029827612dc007800900ae225c266893102920ca41c48964801f12dc007813b0a1e18ac2d58057009613240c880288097003c287862b044201641b68009027616ac02b810300961364027404b8096003c02b8209014e1cfa025c00f0a1e18ac110805906da002409d85bb0b56015c0258103096e013c019871707120524381404f911e00a412b837b09a5012e007850f0c5604ec2d580570992064425b8029831a1bd2007c50f0c56088402c836d00121184288813b0c660f342d5863500ae00a425b804d0096040c0c8800e809b223c038804d061d012e09d80290a1e002425b8633079a18d402b804b00e20524287800904ae0dec02c8631075a34ec473404b80ae003e0a4844110de36540074029805212dc4594029896e143c31585ab0276136415c805904420db427c80090c52127417b840b0052139c106850f0c5616ac09d84d90416083c08280590c6a115c170894f0d62110406d898b12fa163c1d28d890126067a014c4610a22013402b40098276143c31585ab0c52007401484d90012127402e40098276143c31585ab005216ec02b80330012088402c801d0dc6017c027820d00ae10f409d850f0c5616ac26c82090c6a018c03884b700962342031c43d096e259202fc20d0a1e18ac2d5813b0052064408185bb00ae00cc004822100b20074371804f00be24cc1858139008a057a02fc50f0c5616ec09d8029003a059c4f2832f00ae088402c86e30c6a01c418a830e809f12dc38b843d0e3d012e183805e8053143c014843d003a01641e984b7112e014c459400982aa0022014c50f0c56088402c801d0dc6012a004c0090a1e18ac1108059003a1b8c09d806f0c620eb42d583b9096e127c26c888e8013083400480570826056431f830b026e02046f981c5047e0bd2004c06f00120dec02c850f0c620eb41dc40098a1e18ac1108059003a1b8c09d85ab00ae0024104804f042612dc26c800b111d002602b8009013e05ec02b820d05c2143c31585ab02760164166809f061618c41d685bb00fa092c702801503f22644197859100c60b4460882bb0051018e185814b0192043c25b81fa805301bc1dc806306fe0e1c06d80290ad20a3c0a8814b18f101f6106830b00ae143c3158059027616ac1708267047e005403181f900fa345c6198d1519520dfc1c3828f01de00a203ec4b7016d002602b80bd00ae04ec16685350a1e18ac1108059003a1b8c2dd853105220c3c0538283049612dc00483a1111d002e235899b001501ae1bd83b880bf0c8c10a405780ae05e4287862b096e12fc02f806a80db2804010406b80560c1c2d582410eae064450081e101e60164212843d14261de442880c480bf00ac183850f0c5616ac33582410eae02ec0c8405d89f2044202bc0570b56143c25f802b046a12dc2dc8799004a1d5a02bc62b0a1d014e31485fd1a8e18ac30089c500a60a7c6d4405388120b146cf807d1a79011621f802b0a1e18cc1e6862b0b5607440228209090a01ca022c005061601140ac802304290116015804480a3113c404404583a2010421e89c105ba014435e80f680830014029817d03ce0b74007843d05e60104287862b044216ec2d581e503a2015c25f84bd00ba01140588033122e22ec07e892080bb16ac24f807280af079c02981d103ca00ea029c1d11381012e25b888e808307940f381d10046010425f89c1008b1e2402b875c8083143c31983cd090e00ee46d805712f10046008804111c6133c0224011826225dc4c4801112b622ac01d885b0c8a0f8a01dc04111c60c8c008804b08ea00741848acd0076252409a81c8807701044718309115600ec0a7873703ca0812025c01112b600ec455804111c6012c39b805302920dac4a440538b1a0104471851100a5004602088e300b222ac01d805d0a22012c39b843d1292004402981a280bb10f400e803b115601044718949029e280439b405388c204c4026c323003d0106020803a808b0ff42c6404186a22624455807f057201044ad84ff04be148c32086470b5616ec03884d90f2e1cdc104824b04d206843c740419156011400e8351131210fc020873700da10c2020c98900821d1a022c351131222ac03f804512b613fc02587370056201c03886470a45) (ReplayFast.packedGroup 5 0x10f402c8001005e016c016402f93361a342778698805b003c21e8a13005a003c22080050616143c31585ab00b20034003802b0002040c215815302aa01dc09782a30ca20644456402d801e00b4220800f05220014117837d047e00a404b811a805b003c002830b08d6143c31883ad00b20924037815502960324035829680530c2c0068007049208bc04e8034804708bc064400d801e10f400680070002233c03c895d12b2130c014400d801a0dec28786291a8e18c41d68059000e000469d8022805300c444a402391be028c4c1400d8052003c0068411081e008c23685310046003c236899b014e13b4270800501360df411785630692081a014c023001e11b44cd8025022a1044006402584120004287862b0b5600ac0194023804600bc007840f0a2211b401584c1087a0264013800d0b0202ac030817108fa033c13281a10412006a011c01d001e143c003802b0002159c21e8127004612e447080251151008e2878059000200a44884007940200b400e8005000e143c31585ab0056008c0078001083a16e40c881e1087a040c42882570c2a0be2019c41d09b216e2016c023000a0c1c00380331b0611140078059087a11d45098055005900ce01b8007000200cc35f40378a1e18ac3008007001e0004019875313520512019c005060e1114011800f087a11d4690827717fd008e220800e800f0014191802b0a1e0c1c31585bb099e001c104804d050208541258e05019a0cbc2c8802301d5001e267850f0c5616ac007843d00560004039802309b21fbc08480068047003c21e8001112a0424456400f809e003c023800100460cac287862b0b5616ec01b804b020600e404f863f006607440f2804100760b4c44a4039806e143c31985430ae500de01180370072003c185813f004d00e60118037009e0c2c287862b0b560164007832b08d228042dd8047000207cc05480390702249c45e80fd110900e65618026806f00f401b40238072013c011802b00020142011c037001e011c00084cd004500e6000804f001e011c015832300a2365c31585ab044200143b080450072008e01186f2809f00044a5803d147e36d201ec00f0646133c22180450ec1003e007804e804b18ac2d58024801f143c31585bb0b56000402384a5083a280426c82b9060a003c01e404f805611e2025c2db008f00ac00080470096159a026c0470056000412084170b6e130c401404b87fa00ac32882dc808f0004003403980020dc44d18894805318a46a3862b0c02014c69e84ab1389008e6cb86291a8e000401189bd0e01008e6cb862b0b76000401586d10ede0824032401b8002159c00d876f07ce))) (q (ReplayFast.packedGroup 4 0x1cf200cc00111d10056000894c8027000442f400f800225ea006c0010d5d002e00089628013000445840078002263a001c0011162001c00e800500060904500873d00120004003801d000a000c12088b1131e05fc0e781eb10be0c2421e881912c60cbc0fa400982ce267c18d81aa800f000428880050646007c23081d6800b04c4000c00f001a006c01080050616000409f846b0012001c01580248003003c006801b00420014185807b02aa052c000810f0046002a000c14b001e0034002830b02aa110421e80091b0601bc00980150a1e18c41d68059000e00041bd83b7034a19640808009001a360c00d8005000e08fc17a8491011d004e0ac801b000a0c2c124800f001a006c010800508d60114009838f071a143c31883ad00b20004117802f0226110405c83ff0051004e006801b0042003c235899b000a0c2c00383ff03de0fec0a980cb0026043a00ac00f001a006c002830b00b2002465d843d1426335c016812f1b0608fc66c8ccd17b6006400a402d803632ec00680490012015466c8ccd01aa2f6a012c32d003d006e01280098012003401082090056006a004c00f088210f4016820900b20004015850f0c5616ac0398633079a00c426c82cf112a229c26a80088063001c000800d00560a8c243402d801e11ac2878631075a) (q (ReplayFast.packedGroup 3 0x1d4160824102e212a40b980b4802312f4000400f800a000c00c8023001e00a400d80130022007400a8007001a00040108009002e01a42e5816304b60902014c011003a000c00c800708c60cac0108009044a0872011c011003a14440138009043a001c0018019066a006c008801d002a008c038803f0bf605844c68da10015004e0018019000e004c19c850100560904014802300860022014c02b0482000c00c800700260ce4010810d0011004600280090022006c003800300320cd40108025821a0872008c015000e000c00c833502ce00fc10e400180020042011c00103d5008600081d6803f0004496401b8002) (ReplayFast.packedGroup 2 0x3096e0002001c011003e00140018019000e002419a800b004a006a005c00d003a001c001801900120cd400781f500150036003800300320024006801b005609040388647001e000c00c800703be002e21e800a801b003c2078511000e000c00c8009066a0014006832b013e10f408680270246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23463 : (runProg 6 (evenMask 217) (s23463,get4 s23463 0) p23463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h54 h64 h76 h84 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s23463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5402 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z6124,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z7002,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3735⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5533 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z6412 u28 28),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2454,(R Z7250 u28 28),Z2454,Z2454⟩,Z4514⟩,⟨⟨Z436,(R (R (R Z5697 u100 100) u114 114) u127 127),Z436,Z436⟩,⟨Z1421,Z6715,Z1421,Z1421⟩,⟨(R u57 Z3031 57),(R Z7590 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4985 u114 114)⟩,⟨⟨Z653,(R (R (R Z5853 u114 114) u115 115) u117 117),Z653,Z653⟩,⟨Z1723,(R (R Z6838 u88 88) u119 119),Z1723,Z1723⟩,Z3456,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z5429 u93 93) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z6206,Z917,Z917⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7081 u119 119),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3833⟩,⟨⟨Z294,(R (R Z5566 u93 93) u114 114),Z294,Z294⟩,⟨(R u71 Z1167 71),Z6472,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7313,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R Z4687 u114 114) u124 124)⟩,⟨⟨(R u76 Z482 76),(R Z5737 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1539 126),Z6741,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7694 u28 28) u47 47) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z5029⟩,⟨⟨Z693,Z5970,Z693,Z693⟩,⟨Z1770,(R Z6873 u119 119),Z1770,Z1770⟩,Z3546,Z5319⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5467 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z6266,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7131 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3882⟩,⟨⟨(R u71 Z325 71),(R Z5604 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1254 57),(R Z6538 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7404,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4932 u115 115)⟩,⟨⟨(R u76 Z574 76),(R Z5770 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1584,(R Z6769 u28 28),Z1584,Z1584⟩,Z3352,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u71 Z740 71),Z6008,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1888,Z6903,Z1888,Z1888⟩,Z3596,Z5341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5505 u117 117) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z6338 u47 47),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u126 Z2382 126),(R Z7199 u47 47),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4230 u114 114)⟩,⟨⟨(R u71 Z361 71),(R (R Z5639 u114 114) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z6626 u119 119),Z1341,Z1341⟩,⟨(R u121 Z2956 121),(R Z7467 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4960 u114 114)⟩,⟨⟨Z599,(R (R Z5810 u115 115) u127 127),Z599,Z599⟩,⟨(R Z1655 u128 128),(R Z6808 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z3412,(R Z5243 u117 117)⟩,⟨⟨(R u76 Z790 76),(R Z6060 u88 88),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u104 Z1963 104),Z6940,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3651,(R Z5371 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5407 u114 114) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z864,Z6148,Z864,Z864⟩,⟨(R u57 Z2095 57),Z7047,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3759⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5543 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1128 u88 88) u118 118),Z6420,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u104 Z2482 104),(R Z7262 u47 47),(R u104 Z2482 104),(R u104 Z2482 104)⟩,(R Z4566 u114 114)⟩,⟨⟨(R Z461 u12 12),(R Z5711 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1426 76),(R Z6720 u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7606,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5862 u114 114) u124 124) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,(R Z6842 u28 28),Z1729,Z1729⟩,Z3472,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5435,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R Z6222 u47 47),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2164 108),(R Z7097 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3858⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,(R Z6500 u88 88),Z1184,Z1184⟩,⟨(R Z2637 u52 52),(R Z7333 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4696 u115 115) u117 117)⟩,⟨⟨Z491,(R (R Z5743 u115 115) u117 117),Z491,Z491⟩,⟨(R u126 Z1545 126),Z6748,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z3319,(R (R Z7711 u88 88) u119 119),Z3319,Z3319⟩,(R Z5034 u124 124)⟩,⟨⟨Z703,Z5978,Z703,Z703⟩,⟨Z1788,Z6887,Z1788,Z1788⟩,Z3563,(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5480 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z6284 u47 47),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7151 u119 119),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3931⟩,⟨⟨(R u71 Z329 71),(R Z5613 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z6548 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2839,Z7416,Z2839,Z2839⟩,Z4939⟩,⟨⟨(R u76 Z580 76),(R (R Z5777 u114 114) u124 124),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6780,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z3359,(R Z5216 u114 114)⟩,⟨⟨(R u71 Z748 71),(R Z6028 u119 119),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,Z6910,Z1902,Z1902⟩,Z3614,(R Z5348 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5511 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z6356,Z1077,Z1077⟩,⟨(R u126 Z2390 126),Z7208,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5648 u117 117) u124 124),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1364 u28 28),(R Z6642 u47 47),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2960 121),(R Z7502 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4965 u127 127)⟩,⟨⟨Z615,(R (R Z5824 u114 114) u117 117),Z615,Z615⟩,⟨Z1659,Z6812,Z1659,Z1659⟩,Z3424,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨Z800,Z6074,Z800,Z800⟩,⟨(R u7 Z1990 7),Z6963,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3663,(R Z5378 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5418 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),Z6180,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2117 121),(R Z7058 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3776⟩,⟨⟨Z269,(R (R Z5549 u93 93) u124 124),Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z6438 u47 47),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7271 u119 119),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R Z4650 u114 114)⟩,⟨⟨(R u76 Z469 76),(R Z5719 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6725,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7617 u119 119),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z5010 u124 124)⟩,⟨⟨Z679,Z5954,Z679,Z679⟩,⟨(R (R Z1759 u100 100) u114 114),Z6849,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3501,(R (R Z5302 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5442 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),Z6240,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z7107 u88 88),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3862⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6510 u88 88),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u54 Z2726 54),(R Z7356 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R (R Z4717 u117 117) u127 127)⟩,⟨⟨(R Z517 u12 12),(R Z5757 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1554,(R Z6753 u88 88),Z1554,Z1554⟩,⟨Z3324,(R (R Z7747 u28 28) u119 119),Z3324,Z3324⟩,(R Z5041 u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5988 u88 88),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z6891 u28 28),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z3570,(R Z5329 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5487 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z6304,Z1038,Z1038⟩,⟨Z2334,Z7180,Z2334,Z2334⟩,(R Z4098 u114 114)⟩,⟨⟨(R u71 Z333 71),(R Z5621 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6572,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2945 57),(R Z7437 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4946 u114 114)⟩,⟨⟨(R u76 Z584 76),(R (R Z5788 u124 124) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,Z6786,Z1606,Z1606⟩,Z3376,(R Z5227 u93 93)⟩,⟨⟨Z758,Z6036,Z758,Z758⟩,⟨(R Z1923 u117 117),(R Z6922 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3619,(R (R Z5359 u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5519 u93 93) u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u54 Z1083 54),Z6370,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2428,Z7220,Z2428,Z2428⟩,(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R u1 Z396 1),(R (R Z5659 u100 100) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1384,(R Z6662 u47 47),Z1384,Z1384⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4971 u93 93)⟩,⟨⟨Z629,(R (R Z5833 u117 117) u124 124),Z629,Z629⟩,⟨(R u65 Z1689 65),(R Z6819 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3430,(R Z5271 u114 114)⟩,⟨⟨Z811,(R Z6090 u47 47),Z811,Z811⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6972 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3670,(R Z5386 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5423 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z6196 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2125 121),(R Z7071 u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3821⟩,⟨⟨Z290,(R (R Z5560 u93 93) u114 114),Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z6456 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z7297 u28 28),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,(R (R Z4676 u114 114) u115 115)⟩,⟨⟨(R u76 Z478 76),(R Z5726 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6733,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z3206 126),(R Z7646 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z5019 u124 124)⟩,⟨⟨Z684,Z5962,Z684,Z684⟩,⟨(R (R Z1764 u100 100) u114 114),Z6857,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3517,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5458 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z6256 u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2233,(R Z7122 u88 88),Z2233,Z2233⟩,Z3868⟩,⟨⟨(R u71 Z320 71),(R (R Z5597 u100 100) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R Z6530 u88 88) u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7400 u88 88),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4924⟩,⟨⟨(R u76 Z529 76),(R Z5764 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1560,Z6758,Z1560,Z1560⟩,⟨Z3337,Z7769,Z3337,Z3337⟩,(R (R Z5046 u114 114) u127 127)⟩,⟨⟨(R u7 Z722 7),Z5998,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6895,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,Z3589,(R (R Z5334 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5495 u114 114) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,Z6318,Z1047,Z1047⟩,⟨Z2345,(R Z7191 u88 88),Z2345,Z2345⟩,Z4212⟩,⟨⟨(R u7 Z337 7),(R Z5631 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,(R Z6600 u119 119),Z1337,Z1337⟩,⟨(R u121 Z2950 121),(R (R Z7452 u28 28) u119 119),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4952 u93 93)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5803 u114 114) u117 117),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1633,(R Z6795 u88 88),Z1633,Z1633⟩,Z3385,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R Z779 u12 12),Z6048,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 Z1951 104),(R Z6935 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3644,Z5365⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z5526 u93 93) u100 100) u114 114),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1107,(R Z6400 u119 119),Z1107,Z1107⟩,⟨(R Z2450 u127 127),(R (R Z7238 u28 28) u88 88),(R Z2450 u127 127),(R Z2450 u127 127)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u65 Z418 65),(R (R Z5687 u100 100) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z6706 u47 47) u119 119),Z1390,Z1390⟩,⟨(R u57 Z3021 57),(R Z7580 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R Z649 u93 93),(R (R Z5842 u114 114) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1706,(R Z6830 u88 88),Z1706,Z1706⟩,Z3446,(R Z5281 u117 117)⟩,⟨⟨(R u1 Z825 1),Z6108,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2021 71),(R (R Z6989 u47 47) u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3713,(R Z5396 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5403 u114 114) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z6128 u88 88),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z7009,Z2083,Z2083⟩,Z3737⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5535 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6414,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),(R Z7251 u28 28),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64)⟩,(R Z4530 u114 114)⟩,⟨⟨Z440,(R (R (R Z5703 u100 100) u117 117) u124 124),Z440,Z440⟩,⟨(R u84 Z1422 84),Z6716,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z3032 57),(R Z7591 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4987 u117 117)⟩,⟨⟨Z654,(R (R (R Z5856 u114 114) u115 115) u127 127),Z654,Z654⟩,⟨Z1724,(R Z6839 u28 28),Z1724,Z1724⟩,Z3469,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5430 u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z6208,Z928,Z928⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7088,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3835⟩,⟨⟨Z295,(R (R Z5568 u93 93) u117 117),Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z6484 u47 47),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2632,(R Z7322 u28 28),Z2632,Z2632⟩,(R (R Z4691 u114 114) u127 127)⟩,⟨⟨Z484,(R (R Z5739 u114 114) u117 117),Z484,Z484⟩,⟨(R u126 Z1541 126),Z6742,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7705 u88 88),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,(R Z5030 u114 114)⟩,⟨⟨Z695,Z5972,Z695,Z695⟩,⟨Z1771,Z6884,Z1771,Z1771⟩,Z3547,Z5320⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5469 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6268,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R Z7136 u28 28) u119 119),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3883⟩,⟨⟨(R u71 Z326 71),(R Z5606 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R Z6540 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2836,(R Z7412 u88 88),Z2836,Z2836⟩,(R Z4933 u117 117)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5772 u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1585,Z6772,Z1585,Z1585⟩,Z3353,Z5200⟩,⟨⟨(R u71 Z742 71),(R Z6018 u47 47),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,Z6904,Z1893,Z1893⟩,Z3609,Z5342⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5508 u124 124) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6340 u47 47),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u126 Z2384 126),Z7202,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R Z4236 u115 115)⟩,⟨⟨(R u71 Z362 71),(R (R Z5641 u114 114) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,(R Z6628 u119 119),Z1355,Z1355⟩,⟨(R u121 Z2957 121),Z7468,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4961 u115 115)⟩,⟨⟨Z602,(R (R Z5812 u117 117) u124 124),Z602,Z602⟩,⟨(R (R Z1656 u88 88) u128 128),Z6809,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,Z3413,(R Z5246 u127 127)⟩,⟨⟨(R u76 Z795 76),(R Z6064 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u104 Z1965 104),(R Z6949 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3654,(R Z5372 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5413 u117 117) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,(R Z6168 u119 119),Z873,Z873⟩,⟨(R u57 Z2097 57),(R Z7052 u119 119),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3760⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5544 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z6422,Z1129,Z1129⟩,⟨(R u108 (R u104 Z2485 104) 108),Z7265,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z4594⟩,⟨⟨(R Z462 u12 12),(R Z5713 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6721 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7609 u47 47),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5865 u115 115) u117 117) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1734,(R (R Z6845 u28 28) u47 47),Z1734,Z1734⟩,Z3495,(R (R Z5298 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5437 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z6224 u47 47),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z2177 108),Z7099,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3859⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1196,(R Z6502 u88 88),Z1196,Z1196⟩,⟨(R u54 Z2722 54),Z7336,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z493,(R (R Z5746 u115 115) u127 127),Z493,Z493⟩,⟨(R u126 Z1546 126),Z6749,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z3320,(R Z7712 u88 88),Z3320,Z3320⟩,(R Z5035 u127 127)⟩,⟨⟨Z704,Z5980,Z704,Z704⟩,⟨Z1791,Z6888,Z1791,Z1791⟩,Z3564,(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5482 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z6292 u119 119),Z1023,Z1023⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7155 u47 47),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3935⟩,⟨⟨(R u71 Z330 71),(R Z5615 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R (R Z6558 u28 28) u47 47),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2848 u56 56),(R Z7424 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4941⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5778 u114 114) u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6783 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z3372,(R Z5218 u117 117)⟩,⟨⟨(R u71 Z749 71),Z6030,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1919,(R Z6914 u47 47),Z1919,Z1919⟩,Z3615,(R Z5350 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5513 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z6360 u88 88),Z1079,Z1079⟩,⟨(R u126 Z2391 126),(R Z7212 u47 47),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4252 u127 127)⟩,⟨⟨Z387,(R (R Z5649 u117 117) u127 127),Z387,Z387⟩,⟨Z1372,(R Z6644 u47 47),Z1372,Z1372⟩,⟨(R u121 Z2961 121),Z7505,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4966 u93 93)⟩,⟨⟨Z620,(R (R Z5826 u114 114) u124 124),Z620,Z620⟩,⟨(R u1 Z1663 1),(R Z6815 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3425,(R Z5262 u114 114)⟩,⟨⟨(R u76 Z801 76),Z6076,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1993 7),Z6964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3665,(R Z5380 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5419 u93 93) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z6184,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z2119 121),(R Z7065 u47 47),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3784⟩,⟨⟨Z270,(R (R Z5550 u93 93) u127 127),Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z6440 u47 47),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7275 u47 47),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R Z4654 u115 115)⟩,⟨⟨(R u76 Z470 76),(R Z5721 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6728 u47 47),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z3198 126),(R Z7622 u119 119),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z5014⟩,⟨⟨Z680,Z5956,Z680,Z680⟩,⟨(R Z1760 u100 100),Z6850,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3503,(R (R Z5303 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5448 u100 100) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u115 115),Z6244,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u108 Z2220 108),(R Z7108 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3863⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6512 u88 88),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u54 Z2729 54),Z7370,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R Z518 u12 12),(R Z5760 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1555,(R Z6754 u28 28),Z1555,Z1555⟩,⟨Z3325,(R Z7748 u28 28),Z3325,Z3325⟩,(R (R Z5042 u114 114) u115 115)⟩,⟨⟨(R u7 Z713 7),(R Z5990 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,Z6892,Z1822,Z1822⟩,Z3572,(R Z5330 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5488 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,(R Z6308 u88 88),Z1041,Z1041⟩,⟨Z2336,Z7181,Z2336,Z2336⟩,(R Z4108 u117 117)⟩,⟨⟨Z334,(R Z5626 u114 114),Z334,Z334⟩,⟨(R (R Z1312 u28 28) u58 58),Z6576,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2946 57),(R Z7444 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4947 u115 115)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5794 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1614,Z6787,Z1614,Z1614⟩,Z3378,(R (R Z5229 u93 93) u114 114)⟩,⟨⟨Z762,Z6040,Z762,Z762⟩,⟨Z1924,Z6925,Z1924,Z1924⟩,Z3620,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5521 u93 93) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1088,Z6374,Z1088,Z1088⟩,⟨Z2440,(R Z7224 u47 47),Z2440,Z2440⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z5661 u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z6664 u47 47),Z1386,Z1386⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4973 u93 93) u114 114)⟩,⟨⟨Z632,(R (R Z5834 u117 117) u127 127),Z632,Z632⟩,⟨(R u65 Z1692 65),Z6822,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3441,(R Z5273 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z6092 u47 47),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z6982 u28 28) u88 88),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3707,Z5390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5425 u93 93) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z6200,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z2126 121),(R Z7072 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3823⟩,⟨⟨Z291,(R (R Z5562 u93 93) u117 117),Z291,Z291⟩,⟨(R u7 Z1146 7),Z6460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z2566 54),Z7299,(R u54 Z2566 54),(R u54 Z2566 54)⟩,(R (R Z4678 u114 114) u117 117)⟩,⟨⟨(R u76 Z479 76),(R Z5732 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6735,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z3209 126),Z7653,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z5020 u127 127)⟩,⟨⟨Z686,Z5964,Z686,Z686⟩,⟨Z1765,(R Z6860 u47 47),Z1765,Z1765⟩,Z3519,(R Z5313 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5460 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z6260,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2241,(R (R Z7127 u88 88) u119 119),Z2241,Z2241⟩,Z3875⟩,⟨⟨(R u71 Z321 71),Z5601,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),(R (R Z6532 u88 88) u119 119),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7401 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4929⟩,⟨⟨Z535,(R Z5766 u124 124),Z535,Z535⟩,⟨Z1564,(R Z6761 u47 47),Z1564,Z1564⟩,Z3339,(R (R Z5047 u115 115) u117 117)⟩,⟨⟨(R u71 Z733 71),Z6002,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,(R Z6898 u47 47),Z1871,Z1871⟩,Z3591,(R (R Z5336 u93 93) u117 117)⟩⟩,⟨⟨⟨Z87,(R (R Z5497 u114 114) u124 124),Z87,Z87⟩,⟨Z1049,Z6322,Z1049,Z1049⟩,⟨Z2346,(R Z7192 u28 28),Z2346,Z2346⟩,Z4216⟩,⟨⟨(R u7 Z339 7),(R Z5632 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1338,Z6602,Z1338,Z1338⟩,⟨(R u121 Z2952 121),Z7461,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4953⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5805 u114 114) u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1635,Z6797,Z1635,Z1635⟩,Z3386,Z5239⟩,⟨⟨(R Z780 u12 12),Z6052,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1952 104),(R Z6936 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3645,Z5366⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1108,Z6404,Z1108,Z1108⟩,⟨(R Z2451 u127 127),(R Z7240 u88 88),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4470 u100 100)⟩,⟨⟨(R u65 Z422 65),(R (R Z5689 u100 100) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z6708 u47 47) u119 119),Z1391,Z1391⟩,⟨(R u57 Z3022 57),(R Z7581 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4979 u100 100)⟩,⟨⟨(R Z650 u93 93),(R (R Z5848 u117 117) u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1712,(R Z6831 u88 88),Z1712,Z1712⟩,Z3451,(R Z5286 u114 114)⟩,⟨⟨(R u65 Z840 65),Z6112,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6993 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3715,(R Z5397 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5404 u114 114) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z6136,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),Z7040,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3739⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5536 u93 93) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6416,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R Z7256 u28 28) u119 119),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,(R Z4549 u127 127)⟩,⟨⟨Z446,(R (R (R Z5704 u100 100) u117 117) u127 127),Z446,Z446⟩,⟨(R u76 Z1423 76),Z6718,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u57 Z3033 57),(R (R Z7594 u28 28) u47 47),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4989 u124 124)⟩,⟨⟨Z657,(R (R (R Z5858 u114 114) u117 117) u124 124),Z657,Z657⟩,⟨Z1726,(R Z6840 u28 28),Z1726,Z1726⟩,Z3470,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5431 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z6210,Z932,Z932⟩,⟨(R (R Z2161 u46 46) u58 58),Z7095,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3839⟩,⟨⟨Z296,(R (R Z5570 u93 93) u124 124),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z6492 u119 119),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2634 u52 52),Z7324,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4692 u114 114) u127 127)⟩,⟨⟨Z485,(R (R Z5741 u114 114) u124 124),Z485,Z485⟩,⟨(R u126 Z1542 126),(R Z6745 u47 47),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z3317,(R Z7706 u88 88),Z3317,Z3317⟩,(R Z5031 u115 115)⟩,⟨⟨Z701,Z5974,Z701,Z701⟩,⟨Z1773,Z6885,Z1773,Z1773⟩,Z3548,(R Z5321 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5472 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6270,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2295,Z7146,Z2295,Z2295⟩,Z3885⟩,⟨⟨(R u71 Z327 71),(R Z5607 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R Z6542 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2837,(R Z7413 u28 28),Z2837,Z2837⟩,Z4937⟩,⟨⟨(R u76 Z577 76),(R Z5773 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1600 u93 93),Z6773,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z3355,(R Z5202 u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z6020 u47 47),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1894,(R Z6907 u28 28),Z1894,Z1894⟩,Z3610,Z5344⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5509 u93 93) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6348 u119 119),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u126 Z2386 126),(R Z7204 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4238 u117 117)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5642 u114 114) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1358,Z6630,Z1358,Z1358⟩,⟨(R u121 Z2958 121),(R Z7491 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4962 u117 117)⟩,⟨⟨Z605,(R (R Z5813 u117 117) u127 127),Z605,Z605⟩,⟨(R (R Z1657 u88 88) u128 128),Z6810,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,Z3415,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R u76 Z796 76),Z6068,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1975 u118 118),(R Z6960 u88 88),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3656,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5414 u117 117) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z6172,Z882,Z882⟩,⟨(R u121 Z2112 121),Z7055,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3762⟩,⟨⟨Z247,(R (R Z5545 u93 93) u114 114),Z247,Z247⟩,⟨(R u7 Z1132 7),Z6424,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2487 108),Z7266,(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R Z4600 u114 114)⟩,⟨⟨(R Z463 u12 12),(R Z5715 u124 124),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u84 Z1431 84),Z6723,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7611 u119 119),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z5006 u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5868 u115 115) u124 124) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,(R (R Z6847 u28 28) u119 119),Z1743,Z1743⟩,Z3498,(R (R Z5299 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5439 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z6232 u119 119),Z943,Z943⟩,⟨Z2187,Z7101,Z2187,Z2187⟩,Z3860⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R Z6506 u88 88),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u54 Z2723 54),(R Z7345 u88 88),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R Z4715 u117 117) u124 124)⟩,⟨⟨(R Z514 u12 12),(R (R Z5748 u117 117) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1547 u93 93),Z6751,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩,(R Z5036 u114 114)⟩,⟨⟨Z705,Z5984,Z705,Z705⟩,⟨(R Z1813 u100 100),Z6889,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3566,(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5483 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z6296,Z1025,Z1025⟩,⟨Z2325,(R Z7162 u119 119),Z2325,Z2325⟩,Z4056⟩,⟨⟨(R u71 Z331 71),(R Z5616 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,(R (R Z6560 u28 28) u47 47),Z1288,Z1288⟩,⟨(R u57 Z2940 57),(R (R Z7434 u28 28) u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4942⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5784 u117 117) u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1604 u127 127),Z6784,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z3373,(R Z5222 u93 93)⟩,⟨⟨(R u71 Z751 71),Z6032,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1920 u117 117),(R Z6916 u119 119),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3616,(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5515 u93 93) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1080 54),(R Z6364 u28 28),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u126 Z2393 126),(R Z7217 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4286⟩,⟨⟨(R u1 Z389 1),(R (R Z5652 u124 124) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z6650 u119 119),Z1373,Z1373⟩,⟨(R u121 Z2963 121),(R (R Z7512 u28 28) u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4968 u93 93)⟩,⟨⟨Z621,(R (R Z5827 u114 114) u127 127),Z621,Z621⟩,⟨(R u1 Z1666 1),(R Z6817 u119 119),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3427,(R Z5264 u117 117)⟩,⟨⟨(R u76 Z803 76),Z6078,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1996 7),Z6965,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3666,(R Z5381 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5420 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),Z6188,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z2121 121),Z7069,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3789⟩,⟨⟨Z287,(R (R Z5553 u93 93) u114 114),Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z6448 u119 119),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2509 57),Z7293,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4666 u124 124)⟩,⟨⟨Z473,(R Z5724 u127 127),Z473,Z473⟩,⟨Z1458,(R Z6730 u119 119),Z1458,Z1458⟩,⟨(R u126 Z3199 126),(R (R Z7633 u28 28) u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z5015 u114 114)⟩,⟨⟨Z681,Z5958,Z681,Z681⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6855 u119 119),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3505,(R (R Z5306 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5450 u100 100) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z6248,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z2222 108),Z7110,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3864⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z6522 u47 47) u88 88),Z1235,Z1235⟩,⟨Z2735,Z7377,Z2735,Z2735⟩,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z519,Z5761,Z519,Z519⟩,⟨Z1557,Z6756,Z1557,Z1557⟩,⟨Z3326,(R (R Z7751 u28 28) u47 47),Z3326,Z3326⟩,(R (R Z5043 u114 114) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z5992 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6893,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,Z3575,(R Z5332 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5490 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z6312 u28 28),Z1044,Z1044⟩,⟨Z2342,Z7188,Z2342,Z2342⟩,Z4196⟩,⟨⟨(R u7 Z335 7),(R Z5628 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6580,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2947 57),(R Z7445 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4950 u124 124)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5796 u114 114),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6790 u47 47),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3382,(R (R Z5230 u93 93) u115 115)⟩,⟨⟨Z774,Z6042,Z774,Z774⟩,⟨Z1931,Z6932,Z1931,Z1931⟩,Z3633,Z5363⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5522 u93 93) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u54 Z1089 54),Z6380,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2448 u127 127),(R Z7228 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u1 Z401 1),(R (R Z5662 u100 100) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1388,(R Z6670 u119 119),Z1388,Z1388⟩,⟨(R u57 Z3019 57),(R Z7577 u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R Z646 u93 93),(R (R Z5839 u114 114) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),Z6823,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3443,Z5277⟩,⟨⟨(R u1 Z817 1),(R Z6100 u119 119),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2016 71),(R Z6984 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3708,(R Z5391 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5426 u93 93) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),Z6202,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2128 121),Z7076,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3824⟩,⟨⟨Z292,(R (R Z5564 u93 93) u124 124),Z292,Z292⟩,⟨(R u7 Z1148 7),Z6464,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z2567 54),Z7300,(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R (R Z4680 u114 114) u117 117)⟩,⟨⟨(R u76 Z480 76),(R Z5734 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6737 u88 88),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z7689 u28 28) u88 88),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R Z5023 u114 114)⟩,⟨⟨Z689,Z5966,Z689,Z689⟩,⟨Z1767,Z6863,Z1767,Z1767⟩,Z3521,Z5314⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5463 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6262,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7129 u28 28),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3880⟩,⟨⟨(R u71 Z322 71),(R Z5602 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z6534 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7402,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4930⟩,⟨⟨Z545,(R Z5767 u127 127),Z545,Z545⟩,⟨Z1566,(R Z6763 u119 119),Z1566,Z1566⟩,Z3341,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R u71 Z736 71),Z6004,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,(R Z6900 u119 119),Z1879,Z1879⟩,Z3593,(R (R Z5338 u93 93) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5498 u114 114) u127 127),Z88,Z88⟩,⟨(R Z1070 u93 93),Z6324,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u126 Z2377 126),Z7194,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z4220⟩,⟨⟨(R u7 Z340 7),(R Z5634 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,(R Z6618 u47 47),Z1339,Z1339⟩,⟨(R u121 Z2953 121),Z7462,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4956⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5806 u114 114) u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1638,Z6800,Z1638,Z1638⟩,Z3388,Z5240⟩,⟨⟨Z782,Z6056,Z782,Z782⟩,⟨(R u104 Z1954 104),Z6938,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3647,(R Z5367 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R Z6408 u88 88),Z1110,Z1110⟩,⟨(R Z2452 u127 127),(R Z7241 u88 88),(R Z2452 u127 127),(R Z2452 u127 127)⟩,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z6713,Z1392,Z1392⟩,⟨(R u57 Z3029 57),(R Z7588 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4980⟩,⟨⟨(R Z651 u93 93),(R (R Z5849 u117 117) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1714,(R Z6832 u88 88),Z1714,Z1714⟩,Z3452,(R Z5287 u115 115)⟩,⟨⟨(R u65 Z843 65),Z6116,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6994 u28 28),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3716,(R Z5399 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5406 u114 114) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z6138,Z859,Z859⟩,⟨(R u57 Z2089 57),Z7041,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3756⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5538 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),Z6418,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z7258,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z4562⟩,⟨⟨Z459,Z5710,Z459,Z459⟩,⟨(R u84 Z1425 84),Z6719,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z3060 121),(R (R Z7596 u28 28) u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4990 u127 127)⟩,⟨⟨Z663,(R (R (R Z5859 u114 114) u117 117) u127 127),Z663,Z663⟩,⟨Z1728,(R Z6841 u28 28),Z1728,Z1728⟩,Z3471,(R Z5293 u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),Z6212,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7096 u88 88),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3854⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z6496 u28 28) u88 88),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R Z2635 u52 52),Z7325,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4695 u115 115) u117 117)⟩,⟨⟨Z486,(R (R Z5742 u114 114) u127 127),Z486,Z486⟩,⟨(R u126 Z1544 126),(R Z6747 u119 119),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z3318,(R (R Z7709 u47 47) u88 88),Z3318,Z3318⟩,(R Z5032 u117 117)⟩,⟨⟨Z702,Z5976,Z702,Z702⟩,⟨Z1787,Z6886,Z1787,Z1787⟩,Z3550,(R Z5323 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5477 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6272,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7149 u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3886⟩,⟨⟨(R u71 Z328 71),(R Z5611 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R Z6544 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2838,Z7415,Z2838,Z2838⟩,(R Z4938 u93 93)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5775 u114 114) u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6779,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z3357,(R Z5204 u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z6026 u119 119),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,Z6909,Z1897,Z1897⟩,Z3613,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5510 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z6352,Z1076,Z1076⟩,⟨(R u126 Z2388 126),Z7207,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5643 u115 115) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1363 u28 28),Z6632,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2959 121),Z7494,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4964 u124 124)⟩,⟨⟨Z609,(R Z5821 u124 124),Z609,Z609⟩,⟨(R (R Z1658 u88 88) u128 128),Z6811,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,Z3422,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u76 Z797 76),Z6070,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1977,(R Z6961 u28 28),Z1977,Z1977⟩,Z3661,(R Z5376 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5417 u124 124) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,Z6176,Z884,Z884⟩,⟨(R u121 Z2115 121),(R Z7057 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3763⟩,⟨⟨Z268,(R (R Z5547 u93 93) u117 117),Z268,Z268⟩,⟨(R u7 Z1135 7),Z6428,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2489 104),(R Z7269 u47 47),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4624⟩,⟨⟨(R Z464 u12 12),(R Z5716 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u76 Z1432 76),Z6724,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7612,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z5008 u117 117)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5871 u117 117) u124 124) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,Z6848,Z1756,Z1756⟩,Z3500,(R (R Z5301 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5441 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),Z6236,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2189,(R Z7106 u119 119),Z2189,Z2189⟩,Z3861⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5577 u93 93) u115 115) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z6508 u88 88),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u54 Z2725 54),(R Z7355 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩,(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R Z515 u12 12),(R (R Z5749 u117 117) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,Z6752,Z1553,Z1553⟩,⟨Z3322,(R (R Z7745 u28 28) u47 47),Z3322,Z3322⟩,(R Z5038 u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5986 u88 88),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6890 u88 88),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3569,(R (R Z5328 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5484 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z6300,Z1032,Z1032⟩,⟨Z2330,(R Z7178 u28 28),Z2330,Z2330⟩,Z4082⟩,⟨⟨(R u71 Z332 71),(R Z5619 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6568 u28 28) u119 119),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2941 57),(R Z7436 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4944⟩,⟨⟨(R u76 Z583 76),(R (R Z5785 u117 117) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6785,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z3375,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨Z754,Z6034,Z754,Z754⟩,⟨(R Z1921 u117 117),Z6919,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3618,(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z5517 u93 93) u117 117),Z141,Z141⟩,⟨Z1082,Z6368,Z1082,Z1082⟩,⟨(R u126 Z2394 126),Z7219,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u1 Z392 1),(R (R Z5657 u100 100) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z6652 u119 119),Z1379,Z1379⟩,⟨(R u121 Z2964 121),(R Z7515 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4969 u93 93)⟩,⟨⟨Z625,(R (R Z5828 u115 115) u117 117),Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z6818 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3428,(R Z5266 u124 124)⟩,⟨⟨Z808,Z6080,Z808,Z808⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6968 u47 47),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3668,(R Z5384 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5421 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z6192 u88 88),Z895,Z895⟩,⟨(R u121 Z2123 121),Z7070,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3818⟩,⟨⟨Z289,(R (R Z5555 u93 93) u117 117),Z289,Z289⟩,⟨(R u7 Z1143 7),(R Z6452 u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2518 57),Z7294,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4675 u114 114) u115 115)⟩,⟨⟨Z476,Z5725,Z476,Z476⟩,⟨Z1461,Z6731,Z1461,Z1461⟩,⟨(R u126 Z3205 126),(R Z7644 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z5017 u117 117)⟩,⟨⟨Z683,Z5960,Z683,Z683⟩,⟨(R (R Z1762 u100 100) u114 114),Z6856,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3506,(R (R Z5308 u117 117) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z5453 u100 100) u127 127),Z35,Z35⟩,⟨(R u84 Z999 84),(R Z6252 u88 88),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z2224 108),(R Z7120 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3866⟩,⟨⟨(R u71 Z319 71),(R (R Z5592 u100 100) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z6524 u47 47) u88 88),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7398,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4923 u93 93)⟩,⟨⟨(R u76 Z522 76),(R Z5762 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1558,Z6757,Z1558,Z1558⟩,⟨Z3333,(R (R Z7753 u28 28) u119 119),Z3333,Z3333⟩,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R u7 Z719 7),Z5996,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6894,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3579,(R Z5333 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5492 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z6316,Z1046,Z1046⟩,⟨Z2344,Z7189,Z2344,Z2344⟩,(R Z4200 u93 93)⟩,⟨⟨(R u7 Z336 7),(R Z5630 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1336,(R Z6592 u47 47),Z1336,Z1336⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7446 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4951 u127 127)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5802 u114 114) u115 115),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6792 u119 119),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3384,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z778,Z6044,Z778,Z778⟩,⟨(R u54 Z1934 54),Z6933,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3642,Z5364⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5523 u93 93) u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u54 Z1092 54),(R Z6392 u47 47),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2449,Z7230,Z2449,Z2449⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u1 Z402 1),(R (R Z5666 u100 100) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1389,(R Z6672 u119 119),Z1389,Z1389⟩,⟨(R u57 Z3020 57),(R (R Z7578 u28 28) u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨Z647,(R (R Z5841 u114 114) u124 124),Z647,Z647⟩,⟨(R u65 Z1701 65),(R (R Z6829 u28 28) u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3445,(R Z5279 u114 114)⟩,⟨⟨(R u1 Z823 1),Z6104,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R Z6985 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3710,(R Z5395 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5427 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u114 114),Z6204,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2136,(R Z7079 u47 47),Z2136,Z2136⟩,Z3830⟩,⟨⟨Z293,(R (R Z5565 u93 93) u127 127),Z293,Z293⟩,⟨(R u7 Z1149 7),Z6468,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z2579 54),(R Z7310 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u76 Z481 76),(R Z5736 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6738 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7690 u28 28) u88 88),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,(R Z5025 u117 117)⟩,⟨⟨Z692,Z5968,Z692,Z692⟩,⟨Z1768,(R Z6866 u47 47),Z1768,Z1768⟩,Z3545,Z5317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5466,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6264,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7130 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3881⟩,⟨⟨(R u71 Z324 71),(R Z5603 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1253 57),(R Z6536 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7403,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4931 u114 114)⟩,⟨⟨(R u76 Z573 76),(R Z5768 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1574,Z6764,Z1574,Z1574⟩,Z3351,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u71 Z739 71),Z6006,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1885,Z6902,Z1885,Z1885⟩,Z3595,(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5504 u117 117) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),Z6328,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u126 Z2380 126),Z7195,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4224⟩,⟨⟨(R u7 Z342 7),(R (R Z5638 u114 114) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1340,(R Z6620 u47 47),Z1340,Z1340⟩,⟨(R u121 Z2954 121),(R Z7465 u47 47),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4959⟩,⟨⟨(R u76 Z593 76),(R (R Z5807 u115 115) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6807 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z3390,(R Z5241 u114 114)⟩,⟨⟨(R Z783 u12 12),(R Z6058 u88 88),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 Z1961 104),Z6939,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3649,(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5532 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z6410 u28 28),Z1119,Z1119⟩,⟨(R Z2453 u127 127),(R Z7249 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z6714,Z1393,Z1393⟩,⟨(R u57 Z3030 57),(R Z7589 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4983⟩,⟨⟨Z652,(R (R Z5852 u124 124) u127 127),Z652,Z652⟩,⟨Z1715,(R Z6833 u88 88),Z1715,Z1715⟩,Z3454,(R Z5288 u117 117)⟩,⟨⟨(R u65 Z847 65),Z6120,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z6998 u28 28) u47 47),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3733,(R Z5401 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23463 ok23463)
