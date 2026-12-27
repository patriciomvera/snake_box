import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s12875 : Store4 := (node (node (node (node (node (lf 90117) (lf 1564843) (lf 3162439) (lf 6493947543058389352456)) (node (lf 1663115) (lf 7449731147) (lf 6442680331) (lf 7231817308207136849932)) (node (lf 15944730714125) (lf 1108012517094375590) (lf 139646433148952) (lf 882806693175001126)) (node (lf 101166211170440) (lf 140203706269886) (lf 1026920777310273590) (lf 101166211170440))) (node (node (lf 1335431) (lf 4765294659) (lf 3490145) (lf 7231871349203642138632)) (node (lf 1433759) (lf 12618104419007622332438) (lf 100064618610742) (lf 7305586274501646270484)) (node (lf 12819095703) (lf 876589) (lf 4295393308) (lf 999907975907491910)) (node (lf 7449485359) (lf 3195149) (lf 126450683002952) (lf 7449485359))) (node (node (lf 4630683653) (lf 15369543875) (lf 3359103) (lf 1071957875511640072)) (node (lf 12013723795) (lf 17047478490) (lf 126453166162006) (lf 891794097059708948)) (node (lf 15235063971) (lf 974899) (lf 125351037239324) (lf 15235063971)) (node (lf 16040583343) (lf 3326231) (lf 5682227753418909384712) (lf 16040583343))) (node (node (lf 1368199) (lf 40136939708425) (lf 9060286488) (lf 6051198665889813790732)) (node (lf 100066162565254) (lf 7047258149) (lf 4295327768) (lf 882787997316579350)) (node (lf 15503515811) (lf 2089207) (lf 125351037042732) (lf 15503515811)) (node (lf 30239992635415) (lf 3178801) (lf 5682272789415183171592) (lf 30239992635415)))) (node (node (node (lf 286731) (lf 1564735) (lf 3293511) (lf 8191047997842755108872)) (node (lf 9463480452) (lf 5839151171) (lf 128652189450268) (lf 828753600296828940)) (node (lf 253975) (lf 197919140266084) (lf 1144034160575987736) (lf 101166210678822)) (node (lf 15772016811) (lf 3252619) (lf 125351037157440) (lf 15772016811))) (node (node (lf 1597579) (lf 6644392003) (lf 3309929) (lf 8781397851398063046664)) (node (lf 3288473613) (lf 122610245001371) (lf 9328721984) (lf 828747003763834900)) (node (lf 4362313753) (lf 13503516619794991923246) (lf 5771886620) (lf 4362313753)) (node (lf 4228243495) (lf 3162383) (lf 1053967664244621384) (lf 4228243495))) (node (node (lf 13221568645) (lf 15369543813) (lf 3506559) (lf 7305793433487435923464)) (node (lf 7748434236364146507923) (lf 139652943790238) (lf 126450683084811) (lf 7010456384819777716246)) (node (lf 55528894275619) (lf 2023635) (lf 1053967664244621340) (lf 55528894275619)) (node (lf 1369121227842879504) (lf 3277083) (lf 6493884492663606050824) (lf 1369121227842879504))) (node (node (lf 79791760533807327459983364) (lf 12175256455500754599946) (lf 9060483096) (lf 828743704692031500)) (node (lf 1677893641) (lf 125909249589412) (lf 1026920777309929496) (lf 999881587628425238)) (node (lf 11879637157) (lf 17114783927) (lf 125351037239340) (lf 11879637157)) (node (lf 11437512784544503578646) (lf 3375413) (lf 6493929528659879837704) (lf 11437512784544503578646)))) (node (node (node (lf 548899) (lf 12819292335) (lf 3244363) (lf 7305649318299359805448)) (node (lf 385031) (lf 14698569923) (lf 4832198663) (lf 792710507210866700)) (node (lf 4228112411) (lf 131407411962059) (lf 139646433230872) (lf 882802290967740464)) (node (lf 26941055131661) (lf 3449251) (lf 125351037239360) (lf 26941055131661))) (node (node (lf 7158066364012550996100) (lf 15235326147) (lf 3309935) (lf 8191120055436793167880)) (node (lf 1204243) (lf 120410617757850) (lf 126452897726528) (lf 828753600833699860)) (node (lf 6510092305) (lf 16040943791) (lf 128649974513692) (lf 6510092305)) (node (lf 11879702695) (lf 3293455) (lf 1053962166686449754) (lf 11879702695))) (node (node (lf 13221798021) (lf 98531217785703672605851654) (lf 1879244811) (lf 7453376393276635529224)) (node (lf 30238650343447) (lf 15772459235) (lf 2953019416) (lf 7305703369191469744150)) (node (lf 15369281669) (lf 1728691) (lf 4832362540) (lf 15369281669)) (node (lf 1499315) (lf 3211559) (lf 5534689829625983565832) (lf 1499315))) (node (node (lf 1138699) (lf 15772377291) (lf 126450682494987) (lf 7453151215494289850380)) (node (lf 10404368998033204142090) (lf 61029942616103) (lf 125351036977176) (lf 765702103586127908)) (node (lf 11879637129) (lf 69826438225983) (lf 125351036977204) (lf 11879637129)) (node (lf 105015777091751) (lf 3424567) (lf 7305586267904576503816) (lf 105015777091751)))) (node (node (node (lf 1204357) (lf 1144019320927797406) (lf 3424599) (lf 6272640657369000624136)) (node (lf 1302667) (lf 14094467220) (lf 128652189450284) (lf 999876090070286348)) (node (lf 6375858207) (lf 130857656139946) (lf 4295327772) (lf 122058139566174)) (node (lf 1433647) (lf 3260681) (lf 1035953265466703936) (lf 1433647))) (node (node (lf 4630585349) (lf 14161633475) (lf 3449251) (lf 7453277314084833198088)) (node (lf 1812127763) (lf 69825498701911) (lf 125351037042699) (lf 882806691967041556)) (node (lf 2885984291) (lf 140203773485231) (lf 6443155484) (lf 2885984291)) (node (lf 12819226795) (lf 3211543) (lf 1144039658134208608) (lf 12819226795))) (node (node (lf 319495) (lf 126457193447558) (lf 100064618266648) (lf 999873891047030792)) (node (lf 84023517546408279781031942) (lf 15504007363) (lf 125351036682264) (lf 101165136936982)) (node (lf 10847144907794593103878) (lf 8523800631) (lf 128649974513708) (lf 10847144907794593103878)) (node (lf 1466515) (lf 3326247) (lf 7305577260705321746440) (lf 1466515))) (node (node (lf 614411) (lf 1613965) (lf 9328558108) (lf 7305586270103599759372)) (node (lf 14698111123) (lf 131407143297191) (lf 125351037042712) (lf 8191246171619522560036)) (node (lf 12416491657) (lf 140203773386943) (lf 1144039658134208564) (lf 12416491657)) (node (lf 9076653869361651925142) (lf 3522881) (lf 8781325793804024987656) (lf 9076653869361651925142))))) (node (node (node (node (lf 155653) (lf 1400987) (lf 3211591) (lf 7010456377123196321800)) (node (lf 24740957921293) (lf 6375989319) (lf 125353654517788) (lf 7305604284502109274124)) (node (lf 1946329101) (lf 1108016365720617126) (lf 119853210615832) (lf 891813892429758502)) (node (lf 101166882275464) (lf 3187075) (lf 1035927976699232310) (lf 101166882275464))) (node (node (lf 1597575) (lf 5033730115) (lf 3514795) (lf 7305658325498614562824)) (node (lf 95668115947654) (lf 1794139) (lf 1035927978913873974) (lf 7453160227091591118868)) (node (lf 14966579351) (lf 827437) (lf 119852807651356) (lf 14966579351)) (node (lf 3154468903) (lf 3244301) (lf 128649974693960) (lf 3154468903))) (node (node (lf 9463472261) (lf 15369543875) (lf 3383707) (lf 7305766411889671651336)) (node (lf 14161207443) (lf 14967062686) (lf 139646433148939) (lf 909808495569223700)) (node (lf 11476983971) (lf 679987) (lf 126450683084828) (lf 11476983971)) (node (lf 1450033) (lf 3162395) (lf 6051162634893771505672) (lf 1450033))) (node (node (lf 1630343) (lf 57729259986953) (lf 9328721944) (lf 6124985642184786214924)) (node (lf 819742003734659206) (lf 57731139018789) (lf 6442811416) (lf 8191246163922941165590)) (node (lf 15503581351) (lf 2023655) (lf 126450682888236) (lf 15503581351)) (node (lf 34638307581975) (lf 3211569) (lf 6051207670890045292552) (lf 34638307581975)))) (node (node (node (lf 548875) (lf 35738356211759) (lf 3342663) (lf 6125057697579801018376)) (node (lf 385041) (lf 1794259) (lf 139647305891868) (lf 7305658327697637818380)) (node (lf 516127) (lf 1621353597059760200) (lf 125351037239320) (lf 1071957877524906022)) (node (lf 15771984035) (lf 3260675) (lf 126450683002944) (lf 15771984035))) (node (node (lf 1335443) (lf 13356277955) (lf 3342697) (lf 6494019600652427411464)) (node (lf 139273) (lf 122060489244874) (lf 9060401216) (lf 7231817312605183361044)) (node (lf 6509797401) (lf 13503584176538181550126) (lf 119852807749660) (lf 6509797401)) (node (lf 7449468967) (lf 3211535) (lf 125351037239382) (lf 7449468967))) (node (node (lf 10000375941) (lf 1630279) (lf 3539327) (lf 8191237149027105013768)) (node (lf 1220629) (lf 23623114846) (lf 128652189450336) (lf 8191048005539336503318)) (node (lf 55528894341157) (lf 2023603) (lf 1144039658134208540) (lf 55528894341157)) (node (lf 1369129474381430800) (lf 3178785) (lf 7305541231908302716936) (lf 1369129474381430800))) (node (node (lf 9740205138888510980100) (lf 12175328513094792527882) (lf 6442647563) (lf 7010429357724455305228)) (node (lf 1269787) (lf 15369535652) (lf 1035927976698888216) (lf 828753601236353050)) (node (lf 12416508069) (lf 16577781943) (lf 128649974775852) (lf 12416508069)) (node (lf 11437512784544503480342) (lf 3391797) (lf 828744803935240200) (lf 11437512784544503480342)))) (node (node (node (lf 77978150488493595035746308) (lf 12819292319) (lf 3260747) (lf 7453223270889304653832)) (node (lf 647199) (lf 14698569875) (lf 9328836652) (lf 7305793435686459179020)) (node (lf 6375596059) (lf 131407411765419) (lf 1035953265466703896) (lf 999907981276201030)) (node (lf 24741897609229) (lf 3178761) (lf 126450683084864) (lf 24741897609229))) (node (node (lf 872488965) (lf 13624729795) (lf 3391859) (lf 8781415865796572561416)) (node (lf 1543675923) (lf 1826911) (lf 126453166161984) (lf 747678908983590932)) (node (lf 10625612833327407104016) (lf 17114718439) (lf 139646432968732) (lf 10625612833327407104016)) (node (lf 12819243183) (lf 3326223) (lf 1144034160576036954) (lf 12819243183))) (node (node (lf 1105927) (lf 98531217821735768226848774) (lf 9328361496) (lf 8191246156226359771144)) (node (lf 47832447000599) (lf 15369789635) (lf 3489890328) (lf 792716004769005590)) (node (lf 125355399856260) (lf 135255098540210) (lf 5771886636) (lf 125355399856260)) (node (lf 12282388643) (lf 3227943) (lf 5682263782215928414216) (lf 12282388643))) (node (node (lf 106507) (lf 1053962173196812426) (lf 126453166161944) (lf 8191020978444014092300)) (node (lf 10404368998033136959498) (lf 57731273252903) (lf 126450682822680) (lf 792723701350400036)) (node (lf 12416508041) (lf 1720444884563640382) (lf 5771952180) (lf 12416508041)) (node (lf 105015777091735) (lf 3309887) (lf 7453160220494521352200) (lf 105015777091735)))) (node (node (node (lf 1335429) (lf 4362592305) (lf 3490135) (lf 6494001586253917896712)) (node (lf 1433739) (lf 47834326425623) (lf 9328656436) (lf 6124994653782087483412)) (node (lf 10671579287) (lf 130857655943338) (lf 6442811420) (lf 130854232637544)) (node (lf 3288719403) (lf 3293449) (lf 1053967664244621376) (lf 3288719403))) (node (node (lf 1409392645) (lf 1459205866317692932) (lf 3187075) (lf 882806691161735176)) (node (lf 10134659219) (lf 69825364451415) (lf 119856096297046) (lf 891813891221798932)) (node (lf 2886000675) (lf 1144045712696983726) (lf 139646433148956) (lf 2886000675)) (node (lf 16040452267) (lf 3227927) (lf 9371981942711529554020) (lf 16040452267))) (node (node (lf 581639) (lf 15436669062) (lf 9060220952) (lf 1071931485487693832)) (node (lf 100615985488019) (lf 15504007331) (lf 126450682527768) (lf 7305766419586253045782)) (node (lf 10847144912192639614982) (lf 7986798679) (lf 5771952172) (lf 10847144912192639614982)) (node (lf 169328347856932) (lf 3195179) (lf 7453151213295266594824) (lf 169328347856932))) (node (node (lf 1155211) (lf 13557596300) (lf 100064886702108) (lf 675616916899020812)) (node (lf 981871590588432522) (lf 1108016365720846534) (lf 6443155480) (lf 828755801064947750)) (node (lf 12416589961) (lf 140204243271902) (lf 1026920777310011446) (lf 12416589961)) (node (lf 9076626847213796245654) (lf 3547567) (lf 6051225685288554807304) (lf 9076626847213796245654))))) (node (node (node (node (lf 286725) (lf 12819194011) (lf 3227975) (lf 7305604282303086018568)) (node (lf 80999653353768227677749252) (lf 7449731143) (lf 126450682527755) (lf 693631315408535564)) (node (lf 1302559) (lf 9076870067985174806694) (lf 1026940568519524376) (lf 909828290939273254)) (node (lf 10994466657705893576714) (lf 3195139) (lf 5771952192) (lf 10994466657705893576714))) (node (node (lf 1204363) (lf 5033746499) (lf 3424615) (lf 7453232278088559411208)) (node (lf 1140957193) (lf 52232909840411) (lf 1035927979182309430) (lf 675621314945531924)) (node (lf 14966841503) (lf 1957999) (lf 6442876956) (lf 14966841503)) (node (lf 4228243499) (lf 3293453) (lf 139646433149000) (lf 4228243499))) (node (node (lf 10000343173) (lf 1876165) (lf 3408255) (lf 7453340364479616499720)) (node (lf 12013756563) (lf 139652943790238) (lf 139647305891926) (lf 999880488116797460)) (node (lf 15235113123) (lf 1666396739890462770) (lf 128649974775836) (lf 15235113123)) (node (lf 35737416622125) (lf 3195163) (lf 6124949611188743929864) (lf 35737416622125))) (node (node (lf 1122313) (lf 57729259970569) (lf 9060401176) (lf 6272559594774731063308)) (node (lf 1677910037) (lf 15369781444) (lf 4295393304) (lf 891795196571336726)) (node (lf 15503646887) (lf 2023607) (lf 128649974579244) (lf 15503646887)) (node (lf 11437260579116744491030) (lf 3244337) (lf 6124994647185017716744) (lf 11437260579116744491030)))) (node (node (node (lf 286739) (lf 69823350956087) (lf 3162443) (lf 6272631650169745866760)) (node (lf 647185) (lf 1728707) (lf 100064886702124) (lf 7305676342096147333132)) (node (lf 778271) (lf 1925227) (lf 126450683084824) (lf 882796793409601574)) (node (lf 1053937981793255562) (lf 3318163) (lf 119853210615872) (lf 1053937981793255562))) (node (node (lf 1597587) (lf 13624713411) (lf 3244399) (lf 7305676339897124077576)) (node (lf 3288473609) (lf 122060489244826) (lf 6442975243) (lf 7305604288900155785236)) (node (lf 6510092317) (lf 16040943847) (lf 125351036977180) (lf 6510092317)) (node (lf 7449600047) (lf 3244303) (lf 126450683084886) (lf 7449600047))) (node (node (lf 11074117765) (lf 56630687899719) (lf 9059893259) (lf 882780300735184904)) (node (lf 10182728842672787832836) (lf 6913040483) (lf 1035953267949748324) (lf 828753600967917590)) (node (lf 55528894275589) (lf 1859795) (lf 4832264236) (lf 55528894275589)) (node (lf 1450159) (lf 3211553) (lf 7453115184498247565320) (lf 1450159))) (node (node (lf 9740205143287027277830) (lf 99740291233317385788735498) (lf 9328918552) (lf 7231790286609372577804)) (node (lf 10404098780955983101962) (lf 1892455) (lf 5771886616) (lf 8191210137324945391642)) (node (lf 11208532105) (lf 2015416) (lf 139646433230892) (lf 11208532105)) (node (lf 101717107957927) (lf 3359031) (lf 7010438362724686807048) (lf 101717107957927)))) (node (node (node (lf 1106053) (lf 17114325167) (lf 3293515) (lf 8191093033839028895752)) (node (lf 647215) (lf 1728709) (lf 9328918572) (lf 7453376395475658784780)) (node (lf 4228112407) (lf 129207851638955) (lf 1144039658134208536) (lf 108864000032838)) (node (lf 26941055082509) (lf 3211529) (lf 128649974775872) (lf 26941055082509))) (node (node (lf 1409359877) (lf 14161600707) (lf 3506547) (lf 7231916385199915925512)) (node (lf 1812111379) (lf 53332690034775) (lf 9328836680) (lf 765693307493105684)) (node (lf 10625756948515482959888) (lf 16040911023) (lf 125351037042716) (lf 10625756948515482959888)) (node (lf 16040468655) (lf 3227925) (lf 1035953265466703968) (lf 16040468655))) (node (node (lf 73735) (lf 98531217821735768159698950) (lf 9328492568) (lf 8781541966586139164680)) (node (lf 84022336846697872777953286) (lf 15369789603) (lf 5771591704) (lf 882806692101259286)) (node (lf 1368103) (lf 8523800679) (lf 6442975276) (lf 1368103)) (node (lf 12282388627) (lf 3260711) (lf 6124985639985762959368) (lf 12282388627))) (node (node (lf 221195) (lf 1663173) (lf 139647037456408) (lf 666609717644263436)) (node (lf 10671579283) (lf 61029808136231) (lf 128649974513688) (lf 101166076461092)) (node (lf 12416589989) (lf 1720444884563509310) (lf 125351037157428) (lf 12416589989)) (node (lf 135802102669463) (lf 3350935) (lf 8191029983444245594120) (lf 135802102669463)))) (node (node (node (lf 1597573) (lf 175926223028272) (lf 3211615) (lf 828753600028393480)) (node (lf 1302663) (lf 52232641372183) (lf 100064618348598) (lf 6272568606372032331796)) (node (lf 12819095707) (lf 129207784521898) (lf 125351036813340) (lf 999906876395864132)) (node (lf 3288719399) (lf 3326217) (lf 1144039658134208576) (lf 3288719399))) (node (node (lf 2483134469) (lf 11953940559313576148996) (lf 3219847) (lf 891813890416492552)) (node (lf 10403094675) (lf 105785658223678075989245982) (lf 9060483158) (lf 101165002719252)) (node (lf 11476967587) (lf 1958065) (lf 119853210615836) (lf 11476967587)) (node (lf 12819226791) (lf 3277079) (lf 5460866824533992112136) (lf 12819226791))) (node (node (lf 1122439) (lf 126457193447558) (lf 4295163915) (lf 5534689831825006821388)) (node (lf 86871553228934) (lf 15772442787) (lf 128649974218776) (lf 8191210135125922136086)) (node (lf 10847144912193109417990) (lf 7986798647) (lf 119852807815212) (lf 10847144912193109417990)) (node (lf 169328347856916) (lf 3260715) (lf 8191020976244990836744) (lf 169328347856916))) (node (node (lf 1269899) (lf 5302214727) (lf 4295196683) (lf 6272586616372495335436)) (node (lf 1946378261) (lf 1108016365720846502) (lf 125351037157400) (lf 828759099599880230)) (node (lf 101166882275492) (lf 140204243271870) (lf 1035927976698970166) (lf 101166882275492)) (node (lf 9076653868811560468630) (lf 3195205) (lf 6125012661583527231496) (lf 9076653868811560468630))))) (node (node (node (node (lf 548869) (lf 104465551409306) (lf 3260743) (lf 7453178234893030866952)) (node (lf 9887580933094851559428) (lf 7449862223) (lf 126453166161948) (lf 738667311682322444)) (node (lf 253979) (lf 57731273498697) (lf 1053962166686400536) (lf 999900283486847014)) (node (lf 90068884478223274941366282) (lf 3219847) (lf 125351037042752) (lf 90068884478223274941366282))) (node (node (lf 1335435) (lf 5570617411) (lf 3228009) (lf 8191102041038283653128)) (node (lf 139277) (lf 122610245066955) (lf 9060286528) (lf 6272586620770541846548)) (node (lf 4362330137) (lf 69826438324327) (lf 981884780365135900) (lf 4362330137)) (node (lf 7449468971) (lf 3326221) (lf 125351037239368) (lf 7449468971))) (node (node (lf 11074084997) (lf 1613957) (lf 3441023) (lf 8191210127429340741640)) (node (lf 14161240211) (lf 17047478430) (lf 126452897726560) (lf 1071938082557460500)) (node (lf 1351717) (lf 2023651) (lf 139646433230876) (lf 1351717)) (node (lf 11215908654132681342992) (lf 3244315) (lf 6272523563778688778248) (lf 11215908654132681342992))) (node (node (lf 9739988966106397196292) (lf 58829979639883) (lf 119855827861528) (lf 6493920523659648335884)) (node (lf 1677910025) (lf 15369781412) (lf 6442876952) (lf 8781541974282720559126)) (node (lf 8486322024707295297670) (lf 17114783975) (lf 139646433034284) (lf 8486322024707295297670)) (node (lf 11437512784544503578662) (lf 3309873) (lf 6272568599774962565128) (lf 11437512784544503578662)))) (node (node (node (lf 548883) (lf 11732417495893667069982) (lf 3195211) (lf 6493992579054663139336)) (node (lf 385035) (lf 1728659) (lf 9328656428) (lf 765688909446594572)) (node (lf 2080595991) (lf 61030076604459) (lf 128649974775832) (lf 792726999885283370)) (node (lf 26941055131685) (lf 3326211) (lf 1053962166686400576) (lf 26941055131685))) (node (node (lf 1597603) (lf 14161584323) (lf 3285391) (lf 7453250292487068925960)) (node (lf 401425) (lf 122060489179290) (lf 125353386082368) (lf 693635713455046676)) (node (lf 6510092313) (lf 17114718443) (lf 126450682822684) (lf 6510092313)) (node (lf 11879702699) (lf 3260687) (lf 1026940568519573594) (lf 11879702699))) (node (node (lf 11074183301) (lf 98530627489893313900199942) (lf 9059926040) (lf 8781532959386884407304)) (node (lf 10000416900) (lf 15504023779) (lf 1053968765970890854) (lf 7305658333195195957270)) (node (lf 15369281699) (lf 1859763) (lf 100060390408236) (lf 15369281699)) (node (lf 3691421747) (lf 3162407) (lf 8190984947447971807240) (lf 3691421747))) (node (node (lf 9195012228) (lf 14698504387) (lf 126452897726488) (lf 7305577262904345001996)) (node (lf 85232590831888008332066826) (lf 61029942616135) (lf 119852807749656) (lf 828753601907441700)) (node (lf 12416589991) (lf 2089087) (lf 6442975284) (lf 12416589991)) (node (lf 101717107957911) (lf 3408183) (lf 7231799291609604079624) (lf 101717107957911)))) (node (node (node (lf 1138821) (lf 17114325151) (lf 3342667) (lf 8781388844198808289288)) (node (lf 81605370723245044590002182) (lf 1613973) (lf 126453166161964) (lf 891789699013197836)) (node (lf 6375596055) (lf 130857656139978) (lf 1144040757645852696) (lf 1071965575314260038)) (node (lf 3288703013) (lf 3227913) (lf 139646433230912) (lf 3288703013))) (node (node (lf 2483101701) (lf 15235342531) (lf 3252619) (lf 7305703361494888349704)) (node (lf 5570207763) (lf 69825498701915) (lf 9060483144) (lf 792714905257377812)) (node (lf 2617548835) (lf 17114718383) (lf 119852807929884) (lf 2617548835)) (node (lf 11745452199) (lf 3162391) (lf 1053967664244621408) (lf 11745452199))) (node (node (lf 188423) (lf 13356253318) (lf 9060122648) (lf 8191264170624869285896)) (node (lf 84023517438318590189256710) (lf 15772475619) (lf 119852807454744) (lf 891813891356016662)) (node (lf 10846928735012479320070) (lf 8523800663) (lf 125351036977196) (lf 10846928735012479320070)) (node (lf 1466531) (lf 3309863) (lf 828743704423596040) (lf 1466531))) (node (node (lf 352267) (lf 1663117) (lf 9328492572) (lf 8781316788803793485836)) (node (lf 14698143899) (lf 108203214782563847118798918) (lf 139646432968728) (lf 8191237164420267802660)) (node (lf 11879620745) (lf 140204310388959) (lf 1035953265466703924) (lf 11879620745)) (node (lf 9076653869361651925158) (lf 3408193) (lf 675614717875765256) (lf 9076653869361651925158)))) (node (node (node (lf 1204359) (lf 1597507) (lf 3318163) (lf 7010510420318724866056)) (node (lf 1433735) (lf 12618104422856248672326) (lf 100064886784054) (lf 828744804740546580)) (node (lf 14966579355) (lf 876645) (lf 128649974349852) (lf 1071964470836527172)) (node (lf 4228259887) (lf 3178765) (lf 125351037157448) (lf 4228259887))) (node (node (lf 4630618117) (lf 1614019) (lf 3416479) (lf 101164197412872)) (node (lf 10403111059) (lf 140202699612319) (lf 9328918614) (lf 7305793440084505690132)) (node (lf 12013838499) (lf 1949872) (lf 1144034160575987740) (lf 12013838499)) (node (lf 16040452263) (lf 3293463) (lf 5534653800828964536328) (lf 16040452263))) (node (node (lf 1237127) (lf 57729259987013) (lf 9328656408) (lf 5682263784414951669772)) (node (lf 100065692762246) (lf 1876069) (lf 139646432673816) (lf 7305793441184017317910)) (node (lf 88859811120685952352403462) (lf 7986667575) (lf 6443040812) (lf 88859811120685952352403462)) (node (lf 1499191) (lf 3309867) (lf 666607518621007880) (lf 1499191))) (node (node (lf 1400971) (lf 6375989323) (lf 9328656412) (lf 828747003226963980)) (node (lf 1946378253) (lf 1071983720075411622) (lf 126450683002904) (lf 855785095410728998)) (node (lf 96768164659336) (lf 140204243140798) (lf 100061330079798) (lf 96768164659336)) (node (lf 1515703) (lf 3342661) (lf 6272586614173472079880) (lf 1515703))))))
set_option maxRecDepth 524288 in
private def p12875 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ec03f807d0cfa040c3534483864212243a5832309051e5e040807f0eed0e461c884468f2b01dc0cd87568f270a0411282f504a91e4605c87428dcf01e413f840c8d9f0d541b94341808e01ba0f5c6e50dce0bc436741e583ca0d040f543a5854a09a2042c191010a0e940c2478f85f2059a3b7c10f0edd08c611883a28f1b01fc0dc80a28f1702cc05c865e8bf317e418785f28e87015c3a147898272064c0c243db85b20dac1a941c78336071c1ed818489930a141778250890b046c05f80e288e3121423884c88f0f08cc12e478585160a623c1c1cf041a07a23c0c24505d11cee16883168ddb09c415546dd85aa0b4c01846cb85160aaa238c12b08e11b2616882e68813016420487510e760eb400481588223044408786dc8223044436481170dd9044608a811102321b2a36ec11302221b723b6c3a108051b4e128876d00d5101e02b829d086a101c06c46d18da6098c368477f807202b4132806a87e70b5c18b420f833e086c3ab83f3041d1d7601c826104a21db403442378156029c2e641ef81be07bc12b41f582261d720f7c1ef03ea08dc11a83528efb1cf40ac475983c61d641de81568ef708ac12b477985a20b923bbc32f06350ca6194838c8ee70a8c079476f817203b23b2c1b3024a028a3b1c1250ee51d7614184388e9f048402f87728e9b00b412b474b85a20c7239cc3b507450fde0ed83eb07ee08721c5c0d702820e2a394c19d05e21ca40ac443f853a036220fc1c1067d04fe09f815288370de40e08218868b106c1a24231872e019a117c231045e0d4a200c0670e7e10020c3c19b031e04e43a681868597107c165443d81ce100221dc74f04a104d608981348873016421f43cf80b20f3a1c1c0a7070510de0ce8764800f016c00343d7833e0f5a136c07904d910b602d842c886b09fc3a5442b82121dba214c0630145109e0848762884b04243ae406b80aa01aa033c05500cd01a602a806881db01d4076415780b2055a0c3c077030d03be03a80ee81e701d4079425180b60942042c073010909ae03c826a849f016c127425580b60952129c05b04a503c603a80f082b701640ad415f80b2057a0aec05902b9036602b80d881af015c06b40d580ae0352134c07904d1021e0398086884710e42124419887210621f8c43907e1108621b8426876b10dc1da440d88761ce21fdc43b08190fe61fd83f8883f108c210441b8846106a1fac3f508550ffe1fa83fe87fb107c2144385887a0e121c7c43d07f90d1621a834480270e3c009438b8716004a1c2c38500251cde02c8736880302e402b840087c7041c1f1414580fe0512396c07f0e59059e0308166831b01fc0c640e180be0382071c05f01c5022603d808881bf017c06f40dd80be0372392c07d0e4903ee03e80fa84b7018c12d47758466095a391c0610e451dce0e080a287c701d405a80fd01d90306060820687b70f8c1ed4759822201640f187588ee30d1c18e425d80c609721f9c41f07e5105e1fa8416878710ec1e1476f8166039406a43af809201ba0acc05902b1025e1d780968edb0f2c1c9476b839a028a3b4c3c5080509b6112826c879f0f3c04b473783461cda207c43d081d1d9e03f81af01451d0e04b874301ad10c603081b101450ec60f183be8657025c1d8841f08620caa3b2c0ad05060bcc20243b38766025a1d4c097075210ec1c9806a8ec7015407380d684db0c3c136440584c6015420247398752025a21fc73902b110ce21f843306891d8602780ce8ebf01543af406d80aa01b23afc03700cd1d7607380ab033a0efa3a3c055085d1d0602a803904ca01a21ebc21b03950efe02a83bf083e0f5c0ab800d000a1d021dfc05507360efc3a343cf879e05721c3c013012e0e1c1c243df883e0f7a3adc05f02460372205c3f508150eae1d580968eb302e406a418580ee06121d2c3df083e0e923abc3b1012d1d560dd833e8ea70d5c15c8374885b04ec17a815e87a710dc1e94397886e0e5a099c0fd02650e2602b80970e860362194c3d3071210b4194474d87b60f8c0e443a1887a0e8239ac43d07b50f3e39a83d2871b01643a64383820e03fc04b8087075210ec1cf404380f6010c0444007879e0f5c1c1838d0726102400343ad875a025a202c09707520eb41c1838907261014003c00700d51d4621b84048e9f0f5c20f84088e9b04ec0ac474b844a0a7412a4749812e0ea41c183e103911d1e033800301a90f8e21e83e28e8b020405143bb886e0eea3a1c3bb0e6b10dc1d643e7871a0f9a003c00704a10ede21d83b6826b015c09a442f80ce025c39a8392879310bc1e4473d8e7a0f3a200c10f01a90f5621d83ce878b10f41e243cb887610021c3c43d075504d605c809707520eac1d68383070e0e241e583c5077604d407782b501ad0ef61de842f07a91d0606a80670e7f0edc39ec43b072509ce04082728e770e341eb473987ae025c1c683b08e6f04ec0ab473588760ea2399c33306f90fae21f83ea853f0d6c126829e88870d641ba43ed88860fb2220c44108860fa2398c1cf03b91cbe1b0837c87230e441f881e8828b05140dd818c8e5b06dc0c6472b86b208340f3472983920f3c21d83e0880f101c0a0c42f077904fe09f814106a5095e031825684b3018c11582588e4f017412c406f80ba01ba392c0c701f50a3e146828f00611c8e0a181b702cd) (ReplayFast.packedGroup 6 0x15aa2dbc12d0b6d15a6096856889cf04b409484e68cf70d940ff836c8cf30d841bd465b839e076a327c29301f20ab225bc003096d193609681290a1508b60408031019e08b22e8c5d10a59192609684dc8c6b0a64310c0bd019d008e01182728bdf0d641068372860b0d9c18245eb86c60bea2edc2b707f1174e18f85908ba304ac27844d3863e168a263c12f09a511be1b0837e810b02a40424407822e101a234c1a90eb105161a7814486b702d41ad411382261e7a233c1a503090f5e05783d684db09f4136442d834e10b221ac05b086903b608f80ec889f00ec2274465817e1e8a22cc1bf0f1d115e10684428837049420d422d845a0a62215c2f5000d109e1b682fd05f61dec0b582e8828b051410343e3869e0c021c6c0e707610e1e056800788ae001a181c13b0f3908be1a9822f05130b6c01841e182861cb2076c2a90589027603a80b9021e0e1a00ac2f50f41000e144801500be0174001826104be17da001c05f00ba0a2400a800303c217bc13c82750b7e17cc01d810304fa0894227839f07860fec13482a3013a178405a810701d90786131830300be09e41318035015603a40f0867a8513000c0728015051207aa1c2c2a305850a7e0c283df0f290a2614e84648463045c114c29d01ad014e0ba82e6802b014c08480150006017c03180e9015600d437282650dbe019c13c83950cf20e8422740538cb6005400180e9015600d4031805304ca078434b40538cb6005400180e9015600d4031806100a61a2c0f0c231089d014e32d8015000603a4055803500c6019c1c9839507860e8422781e10d2609d402941e180c6080c1f1868280a703a4055803500c6017c029806707260e541db83d50742113c33c86950d1a02cc213842b03460e141c681e10dce0a24114829e802b0174031805f0be2000c00a81090166039406b83b900ba018c22c803b0082172c13c864888b30e8402e8063089e196c2e5444f8206113a1c2c07702760e12227c0a7010d0d6e01d810101990c361da83c6819700ec0538458802b00540014033869a0a6200ac06300ba07ac159805f0be2032c0728469056a119c14582ab04ea0a62001c06300ba07ac0198003002a193c2ec401580c6018402f805d0506005431085ef0c9a045c14e82f3061a18d419e82ff0bd60d6c263430d85e60674057840904aa002c00887a4802b017400f801504be033c2ef4003861a099400180630c9e1b02212c1e3084911361c98066861b018c01980030c9e1afa001c00304c60984019805f01ce1b82001c1eb006609841318303053a045c141844d00c60184029870d00061c4419e82ff08de1c7a181c05f0dc100ce14b805d089e07ac02f8033053a02962e882630d4900ce0f5844f0ba6098c2e9828300c2017c35986a504ea09e408b86c30cea01e41128033014a0c3412a879306050c36052807900c21acc04f80530042100c3a8840f075a09ac0d1830d031a1ad22e9c05d0506018402f80530ba2175413a85db044a177c17984350806103c13482a3054a02742e9444f83d60acc13a8279052e0a54155806300be1a8402e85d9013a039c2274003815a067420687430726000c03346b7827610e234fc1a30f111a6e0d1838c88df0bd4237465b802a0222227c0630d5a113c33743038d8e0cf435b819d0605113e07f844e8c9f007c00a80ce86b70c94031806105de0bfc1ad45eb8cb6097c32744bd859e0b9a1c1c075070510be20783d0876306a41d8430380a61a6c084842e85ff0c0c1a382fe8963039c36a44ab8016095222cc10308b1129e08180fd0d0512861388316893b043c3c8409d813a007c07d4475821e1d22230c45b0b7a03fc2e9445b820603f42e040138026102c12a4459810e1ce406644578022001436943f7839e0fda165c2210eb907ae04e81eb058e0b2a225c0e50bd5112607380e90d3d0b2e165801f002a112c06784488897039c031805f0dd21b8c13184608893017c02e85f501ca17721bac36306d90b2e1ba844b08b211a40f5847508b6083422182cb0891112e030805f06ca07440fd437583d60dd423a43f9841a110c10ec21d07f2112a1bac06100ba07fc22b845b08b2073c106835906ea111422583eb07f2076c368821c83d712bc0f5834503fe1274250812f06c2018c02f805d097a12dc06985f1049a1eac26344a1868a07fc24e81eb094212c4031805f00ba12ac25380d30f4d12861b087aa893b1284097849c8da3051c0e1817e8d37018c030805f01ce03a434d86a105e61a920f5c3610f5607ac263835b88de04bc25841eb88c2018c02f81eb0da21b94126835b097a04bc25541eb83d61b4607384af88d2116c096844e83d70994131830700c6018402f86e303d61b7c19e8379048a1b4436d821b095d1eae031806106660c0a230c4b708c21ea609784a68f4f09342f8435b88de11841268464868b0d841b6429f86b60d1414f47a5833a10e2003c00702b11e8e08d80dc8f4306ac0ac479f854a03ca042c19b0109036608780b901b11e760d1815e8f37017c06e802501451e66199836706f51df616782e48ee3187438082610e051cce3be806a898b020403f8770897f0d9c3994483890611da25dc4bb097e0adc2624483810201fc24146a98d5203fc334432b85020caa244c48901fe122403d807f01fa1992353c08100fa19f614582b08913)) (q (ReplayFast.packedGroup 6 0x2a604d809900fe01f4054403b8136026403f807d007602a619d8083069e0864103403b8136009c0b380810c4a01fc01d862905de0c6c26740858136009c0b3808100fe02140548625007618a41778777099d02a604c802505e6129405480e3010201fc3cb8473099e034c2fc85e681530bcc2604085810a0bcc26682f30f2e027618f84ce810b026c01381670132009404280e30bc9021604d802702ce0204312827d00f6171403e85fd00fe18641b7805b013201c405c810f010a189c1bc861f034a0b0c15180f30792025c054833d0c35021603e85fd021e0204312822504fa0a7415282bd083a103c1344083810201fc18e403b8c320c3c31440138076004c04d80990cf6086201dc0130262016c040807b00e201fc03e8085026a02740938111007617842df85e70bea17cc1528283044a09a40d282a5082a104c20b83df07920ecc08980f101060034233403b810a04d404e82ed00f6009403f807d0272173c3048631034a00ec2018735078a1e243b7861502021d842ee403b8102195c112827d00fa182403d85cf00b6094412f864b052e177401d838282730a7435384ba813b0bb4040807d0c8a180c09385ed013a191a09ac099004a038a093c099058d027605c8134810b0d8c0ff80848027004c25f408582ca0c041a781f680270d14098808506de0bb402d8099004a01fc03e809d002607fc093816b02de038c0f88379027217fc3158633020e06841074139827217ec30b8107034e083a0f8c00d00fa07c409c85fb0c2a04d42f141f180fe01f42ff85e70c6204d621a876902250276093816f007b01ec05380af0b91004e042822504fa016c04c807b004a01fc03e80130bfe171c09a879906f20bfc319816b0c1a05bc01e80e30c56179c0d0809c826b0bb40ef81f103e60bfc2f383790172101c3184013810a089413e82ed0026049e19982fe8027016c04c807b004a01f40f8816b02de038c09386010b92183c2f4803d032602e404e8455091a034c009412780f6049c0c8818f0b85049e22a848f024e0a7a042c08100f601fc2e6862f026a07d40b5861302de00f409c81930c7211542478129010907d603f80810c5e01f430382ed00e2189417f81a302760de40fa8656826b020403d8236826304c41b1836d00fe18b41b2816f02d604d431b8611031e11521b2c2ed00fe18b400b80270c461a6c1e8873506ca054c308436580fe18b403d869f0b9504d604c802503fe038c2f8807f0c5a05bc0b586370c22063c24680d3092504c604d8099004a009c3a483650dca07fc07181670be2188c17886550262039414b85d8826301fc316813b0346026401280e30be201f4302807b0b960204328846908be190c236841b0ca604c407f827f02690d961a2836d0136009c26283650676059c3a5c65505e2188a3a4c099004a19ec252847301c617c406984c08067091401987808e7301fc040874a82b704dc0ad472f8742113a396c337067d023e106808e8e3f0cd419f46af865e0a9e2a1833e847308e415382728d5b015402b805b0be11a0614587108a8719e43b2872e88570cb41f944198206150a1a1c28508550a861f8841903d20d0c150467f81fa040c34045478cde03fc356454381fa19fa297c67501fe1aba07dc2a301f50ffe09180e0838f04e40c781c6874f0ffc1d344db8a86136c097852e8a53102412884ed8016004421c44d589da04bc09684d489db13b4095852889bf137c2cb84f70a6704ac29944df89be151c094851089bf04bc09684de8e2309c4158470d8176037a36fc12101c10e4619982fa870f0bd41788714812306741c3408f86b20e442214013812a02440478012875301541d440ef806a02d407e80ab01de1b7c03446e9816a041c077443f822e10fa25bc32f067d0c661978318895f12bc25b80030f51112e1ab83910ea510ee1428137087507f6031806100be0dac225834f03f90cae07286e8841f01e4195410b8216083a09ac0750269109e1b1842688770bd421d80148dd3042436942d985b2095a022c04500dd1b9603d808104f51b8e03e808105611b861a4834b01910926124856a8dbf0f141ca444b86d60c02224c4490896175a121c243051a0a6236dc2c7055d1b4e05980d68d8f07ec0fb812101b91b0e0e0833a8d830d643c1449d853a127235fc36b0d7e0d4a061c1fb01860d4a35fc1d303aa00c235ac2b50a011ace1f884468307060c1a0817c85b7085419b837c845f0a34117428985b20a220b0c2db02c10fee11f8298873f0fec1cf429f83360a7a22bc4570882196a213c2cf084d1a5e06180de8d070d542d0416182c20c0231ac04902fd15ae0a882ea8ab3075c0ec80308aaf09cc13d4549835e063226ec16b06d90dce1b58165059e0bf210ec21d06e508be12b8300845b00c40eb822e8047008c14582ad045a18d42a485310a8a04bc26e45498aae0c8c2b58558845b1524011c02304e600bc016801d047208b22a4c28b055a18d418f83210a921a0a34ac20d0ea51a4e19a82ff03620cfa31ac28b048a0bac34586348ad30dac16d83528a9315a42a4468d85aa053c173468b8516014402782988b6f0744103459b853a19ca2abc5b70b35152618f8556884310841d6405380a60db228fc36b03f5147628e831f0a3d147628e85488a3f0c8c28f45578642155a341c31f0a3b0c8428e456b825a) (ReplayFast.packedGroup 6 0x80402c80af030a02fc32f8075020a1d5c1f3812707ae19aa093c0af024e19d20c2c0bf020e197a0b2c0ab0b79050e1568272823b007c01280d8820b00940cc801f01b3003405140d783c2081a056c37b068e0c5a042c1ab053a0bd406c406d836a028a010c257003a01ba006c0210cce00340b285bc804300342de80af0042198c0ce867500b20414004866100da04dc1d7806f010a0bac00e84b909f2035c1f283e107a610340ac80ad05da1c9c33740d7815e0084331819d039604a429a406d801a16f41d78675010a00843318661026e00342de819d0cea19b412f866f00de007439382ed02b20f641fa8308801b19d4055800d0042198c08280d70cde0bcc1318529035219ac08e820f0e7e01b206bc0210cc6003408287750ce201e406b811d0cd6050c32e8257005a07bc33441438352078c1e7813185da096a08ec1210411035e3ba867100f2008433180d70ce6003408281850cee04743a081e8823b00843318059020a0e4c373819d067a199a006c08d01ae19cc13f8671001a0994098400d840219dc04680d70ce60a0c337800d072609fc338806b007204c206bc0210cc6041409181250cba0e3433540ad812a008433182f3050605743398123024a19740f1866a801b0f541e180950042198c05682ed0d3605640ae8665001a035c32e81e30cd60494339827f03fd035e082811b0246197c339827f0ce208cc189877304e502b604680210cc6041406b866b015a19cc091838d0cb9035e0928673015b09fc3c38670804307dc01080e70cba19a40b78667024219ac0cf8675024619cc05583d700aa04141f283e1072e1b9c3bf81310ce10086334817303e202b41db81f3020a048408e820f0cba1e2c337814301ae19dc0108458841f0414090811d024a19743c582290ce502b61c980ad03ed05a60d081ca815b19d40b480ad0efe01b433682630ef619ba0f9c1130cc205a40f285bd006e077c056806707260edc0f88121023a07cc32e420981ce1972100c285050219bc0ffc7750ce107d614e8252828707d40a180e703ef07942de41f583ca16f407381f082d307ac333414383ca04943398287023a197c03a81050b7a02ac0b481430ce907ce21e865e83e316f4055866b03d6199c1eb83e502260e5c3af866083d705bc3344169893a07ac3374143814216f404581a7035a0684332866b0cce050c090811d024a197432f878b0ce6039c0b48661006e019c20083930736077c1db83fd02ce08c4176866f0ef619b40428265061507ae03a8747007207a63bd866c830b01540d582f108721034002844c8043009c01081e905f206120f4c02f004e008412e8185830a19ba0f2c1730cd10776132815f84ba08ac33640d982be0ef406c4139833604e20edc73d00d5072607380e2834b01dc0d283ac838b041408481070cba197c05f80dc83470bcc33a40e381c619720c2c7630b3505e6333816582f619a209cc18f039104d603b86b6826309d4336412785e2049c03b80750cca081432f4127833a10e409d82010cc900260bc8668800300040048732822705ac334411188321aa2080c4b10c7503c611084c881730474064400f801e093a014c2c50052028a052c083058e0b0408f868081370d5c34140838f2e0cbc3578679056607aa038c34d010500a604c808100fa1b6a009c02904ae004a029c34b069e0bea009c013002e0094067807100f601f4074845300a6118a038c017004a033c03d807d00e200f4131846304c604a42544071802e0094067847908fe19ec2298099004a038c23d8071039e07741f483ed0136082410681130915026e0328081013602ac07381e50d461a8405281a304fa001a04dc35d01ce07a2038c07f09121a74073845280a7098c01e403b81321a9c16140138cf6004c0808013007601fc03e8071040e0d2c1a7805280e3004c04d803b00e2009c0b38099004a005c10c834502ea033c05c84b3090e04a423940b980f601fc03e813101e20bcc316861101721762078c07b00fe01f430c860b0baa02e60c9845b08ed01c60bb817b05ce0d3c04d809900fe01f41038345043100ee04e803a807b129c2a3403b802603c401d809b004e059c39c8099010201c4012807f00fa038c01e8111092e049c05c86370c7218ac300861b0bd209f40d1813b021e10e205cc6ad00261ce416f808100e201fc03e81c5032202e42ff862f0bce0c24087827d0841049e040807b00e201fc03e85c70b9a172c2e085c90b8a16fc09d827d021e1e92088c07b024e0444098c5cb05e61712093c63705e6186a088c6ad010201c403f807d01720bcc30c86250bfa17940c8819b04fa11d205cc6ad010201fc03e86510c5a181431185f1034604ec0c8810f017212640c2829f07ba099c1e480f28077026c01380f102ce00ec104807b00fe127c24d84b3039e0d740bf848f028e076c1f483ed03ce0bcc31685cb032218da078c013059e00ec04d809904320d9c1c8403b802603c40888101096600ec089c46f013201fc03e820706a21b8c16141118026120c39c8111064204b424a4111825a132a01dc09b00261ce419d802702ce1d2c179803a82030b3c1b1830109ba12f2078c07f00fa081c1a5834f06da05e41734013813a004a054c34b07c5027600b806e810b1984171866c802719ec0098131010a00ec17984cd01520274040807f0635))) (q (q (ReplayFast.packedGroup 6 0x38a00fc66b001a0464339825b097e0b1a00ac0030eea19ba002c0030cde018c00682010cee0014339827f0ce21d1419a8786800b080433b80570cba002400f40038016003400280930005001e0ef800b001a034407140058022198c0d180090b7a00040ce80af000e19d2001c0dd00020044331819d001216f4057865d000a0bb400186770cea001c14180148007001417680090b7a000400886630cba0674057800d06860a140758003026a0a743328673058e1e3425f40058cba00040088663033a00242de80af00aa00dc33b82f5050a03ac2388439079e103400280d3089900de32e80010022198c00485bd0cea0bcc1318471012210dc00ac01f0ce5004600881b70cca06fc33b8001015e00242de8675022619840c38139061e0f94338839704ea1dfc336401180c219d4006801301450006333867501820004009800d05e20bcc33b866f036a10a2000c0090b7a000402f806100c6197405586630cde098c00a805d0946078c335866902ea198409b803700d60e4c1e583d50022056433b8095083607d4339405d800200242de80630cde098c03086630156077c02e866102ea19a200ac0090b7a0004031866f04c60184331805f015602a400a81df06d607ec0ba866100bb056c01b81da802b000400a806300c20bfc04f800d08361e6410c4015801216f4030866300be02ac32e800b001a19ac0fe811503920ec2000c0150cee004c00485bd001a0174036866305fe06ac0518165036619ac03a80570cba04540f18201000101d600485bd04ca07a2036c013001a10c202ec0c1002a19dc00485bd001a06ac3b3866502ca1a6c1ea839300ba19bc142800680bb00242de81dd001216f4035803902bd001e1318006802b004c042400982f2002433a80150cee004c02e800d014619840b68675033202bc178813702b21ca41e9818f07ca19941eb81b90cd5005633a801300ba003405180af03760704332866b043600240e3866080230f541e580150022132202cc2d105d1015e005800d01b9014e08686e6803f16f4073808d0126025400f80610cc6014c335841b03be0efa029c08d012601841d88662803f014c006806d003d014e0098674803f16f433380d9037e070433184250cd5002e016874d0cde014c32f80c5018e002c142828304fa19dc3398671055209cc188835306ee03b2005c0750cc6002c339874d0cde003402b80af023a199c0b181b5035e0b0c33b866505ea0c0c217801e80af016432e810900ea198c02b866b0e9a19bc0d180750cc6014c32f8105026a055a02bc0590cba01d433181e3023a01d4331800b0ce6014c32f874d0cde00b4006805700ee01e4332867103760aa4139867705920c5417a830508e1015e03a866300b2197402b8105075a0f4c04b867703761cdc33240978e9a19bc08282f502b901d60058673023a06dc33281bf0cee01dc08281b10cce02bc02c865d00ae06f433581150766105c00f800d0585007e029865f0e9a19bc15182a904da19c2005c01f0cc606a400f8663001602bc33381b10239002e33580750e9a19bc05880590cba02fc21f83c108160eec00f8663022e0a74029865f018a015c082802b07120694005866504aa06dc176809702ce19dc0fc836906e2130a03ac0bf0e9a19bc05880590cba10fc1e0840b003e198c08b829d020a05bc03a8667049e02bc0058388817f007c33180590cba045c3a6866f053a04140ef81eb0cce19a4057817302d601d42de8661006e01ac1ce81270752102c17684aa80eb05cc33a82630b79007e05f86670e9a19bc00f867705ea016432e81050cd201d405580f280eb045c14e8074812f014c32f802d012d007e05f801f0ccd03ce0bd85bc81d70bd403a40bf815e016432e81170e9a19bc14e8105034601d204bc07700f21994338831301f209ca03ac40909da0952029c05300ea19dc00fc01f004a0216006806c80a7199c08e80af00ea19dc029866300b21974087874d0cde0414058802d001a07040dd866b0cca078c05f810b01e60a0c13e82a30ce619c41398339058901d6029866300b21974087874d0cde041417a8285023a021433380af00ea078c0c2866a810b04743a6866f00a6198c02c865d021e02c400681af03661994335813b03c60214216867307a20f141c280f280eb1d34337828500b21974087810500ea014c33182f5079d014e012800d00a602bc218866680a7072c02c865d021e01d43a6866f020a014c33b866902e619d42de82ef0809014e03a80590cba043c082805701d6014c0e5809702821d3433780b1005600340df816703be075421f80c90ce60a4c16141cb8e9a19bc00f8025001a0a1433b81bf014506a60de811c8217016432e807500ae042a029c0590e9a03ac02981bf0239014e370805305f60d340644185836606e43338665015e04d20b6c1e50cc505a6335878d0cc9058e02c865d003e009400687650cd610c40f1866282af08143324127820a1c8c33280770751000600083ce818307ac33140bf878e0f4c09d81e302ad016608e80590cee06ec0e080bf0181016608e80590cce02fc0d981af01810166093866f00b2198c08e802d02c60972093c0590cc6049c2de8055017e197c08e81bd0cd602bc0c28075020a0a143ab83e7043602bc0b44127823a016433181bd036e1994335821b015e071c0b6866080b3) (ReplayFast.packedGroup 6 0x374381822504fa100c071c38f081e00e4358804100e61c14134823d05460b7c08c82c081bb00e404640bb82760b02046c08d04ad00de01b86cc8113097c384401980320222053c1870e11024e01c86b106561cbc1dc407384ee024c34483a3074201cc05383b50776037437587750175037601c86b1007e0d6a05dc0bb023e0aa416140bb8e06016c01c86b1007e1c1c0d1810d00c20eac36981990d9a046c08540678072019c358409380721ac413b8065889e1a22030c29d026d00e614b8701008a187401c805984ca1c2201cc0ab007200fc0348395071e037411d8703043e095a025c2630e1100fe01f861d00961b3407280450d61012e232803f0c3a012c01bc037003201ba01bc75b0e0e1ac4024870100821bac07e8341008601bc344801d014e00dc38287090dde1d6c38082e301be1dd404987030286097c02c85348093012408a81770305012e01f80450c3900fe03280e900c21ac405d815d007e037c071825a807f019407486b100c202ec055870302e21bac14b87010ee20884067804b0d1203fc01f417180ca1194030415d80ca03a4358806103a21c320a3c6eb026f1194366408782ba063a01bc223006e0e7c04341178496045c0b88177030e1bd4384843b0e35045e32082ef0c7d03c615182c080c7051c031409b86b2079c359844280d715cc2c2855b00d60c842d1406b80d61694197806b0b4a12d4078406b822e167c03585a101360c9419385a30e76031e13a87788137026c00680c6813701ac04d8137043a065c2ad4137841a031a08bc2df023216942c2867b0afe08342ad814b001a04dc1fb406b80d6167c08b832d09a5045e0d9842b022e09d43be4117822e167a0c5c2d7031617aa0d9c5a303660c7c2cf41b3836616942c283630ae60b3c1b982fd0ab615fc0aa81cf0e560fbc1f5865b028e052c25e859e8367109c08c41b181de081a0d7c5a7025e161a0aec4db02ba04ac2c941ab8a921d520d4c13d02a5003e1db83cb053a0a0c0078230834b135427d4003860e000a079c33d01e5024e1a4809283471c0c1418706833b0c4c19d415b8d1a09240ad4181825214e2071c36b01c5001e003808c82db001c0b64093869a0d44049417d811209ea071c1810a3d00563cb832f09420d341a380e30029007e39c801e819305b4064410380fa020415740c58206031204fc34f013d00ce0be8032830302ec363405f82ce017c0c04195823e0dfa0c9c557009602220c8c12f0252146a0c5c77507e506260c581890bbd063e0ae84f281cf18fc07386d8831703a407386a481730cfc0e0874f0172028a000c03d08c2098433f800101fe1aaa0c4c0e50bed061e0c382f105e61c5a0c3c70305de1c2a0c2c7170e160bcc38d403380660914121810f8aae0134044410587b6043c0824181837e0df20bec2450f0905e6095855482cb139c0b24175825e16aa0b4c1690c9a17442c8415985a605620b6c28d07f5025e1af82a080eb01d418f81690c9a174404b41698a5a1364097854082cb131c29241638a2a13a410684f0826f0c9409b415f8ef60bfa0aec4db025204b4286415b8062040c0acc24105c9055e1088213014504ee163811f056104e617f82d905f904de0e1833e826b014431a4131824a028a049c0930d8d049e1918566823b034c2254119810602b208bc3230ab503260648009006104560378180818b12bc062409f895e027a089c4af0ed5043e2578288801712bc005410b895e1d12082c4af0d7d040e25786dc81e712bc2a140f1895e0a9a077c4af0ab103b6257822c814712bc0514031895e00c2075c4af051d031e33d857e81870c8c2a640ad818e0176191805c805312bc19784b70f2e02b418b8765068e005200fc4af05a209c418e818b0052007c0614029895e1c4407b86ed04e200a400581890635038e25787110dda09c4102876306350376110823a81b312841a686ec81a30a2c39240c78b520c842b040c586a6030e14982910061027e1a6809e80e301c43714067806a02ac07480668183040c07e8684817f00742ab409f81920a2204bc5d30b2901d603a85950a8a04a42874057820e015a04ac0fd0dd1024e0ea80c28123074c2b4408d845608d414c4085855209ca03bc25f01e101d603a812b025e14c203ac64909e901b601186ca80d709143be406382aa070c0be40618d9a039c30e405f837a059a02ec31f0ac900fe01f823b074e021a002c005069a1c4202bc0e901dd00de13f83a4803f1b240288778802b0cbc1be4011839a1cb2006c65b088217ba005c331014500261238298800f00b400e80ce8007000c3488687031e1a3a002c2710639000e001870f03261bca001c19503221bc2000c005000619bc03180010022198c0ce80090b7a02bc02a800d000e19d400980a30376199403b81c5075a04d41cb82ed0efe057a003c0030cde018c00485bd0002004433180af001a002c00f878d0cca00dc17682590cda00e400a8411072e0f4c03380070e6d0056001866f006e0bb412e821f002a19c433b800d00c6002c00f878d0cca0c3c002826a806f00543388677000619bc00680630016007c3c68665061e0044331800500020674194400b802a19c403c80030cde001403180010022198c0ce80af001a00dc09a800b02d100de00181310cdd002e00280010022198c0ce80af001600341e781df03c6)) (q (ReplayFast.packedGroup 6 0x96c35d401380b61dec1238013002a00e402d83630ef60584009823f01ea00c200ac05b06c600143bd8375052e0a541238013006e028411f802102c200c40ec80c9031a0052010c0130042024408280db019100e634980a2806f016c1b18005052e0a541238013006e038404f8353047e03ba01bc013012200e401b403d88c2015401e405d869a08ba02dc00b002e016c0ef83af00ba017c03084fd0a2a058c01784f10a16073c15c809b08ae0fe40aa86d080c3005c03085710af2006c2ba820d0d2a013c0698097088d018603081750065018600b80610b3a04a42a5406180c21644094854080c3034c0e7812b08960834296405f805216ec2da85770a26166415c81cf01a6023a02ec04b010d016e33d805b00ba002c02f857b025e13a202fc04b00b50176005804b0b01016e33d858309d604bc2be405989d2012c2754057807e008a026c03f00990036130800c80ab098c006405384be0032028c2650019013e126800c803b0ab400e404d855e0072021c2b1003900fe138801c807703dc00e402784de0072001c3af000605ec1b68349008a0a62001c3af0016005c0068043068209ec19f80510005005e33d8017009a013c1b082db00be075c0138217032a035a013c04d00be009c0514017802e085c01d805308de0afc1b0800b096e00fc0b6810f02fd014e00b809901e500ee00b809901e6005c10b84b7008611bc15f806f075e02fa00bc017066e08540008380802f028c04e8017067a00ec33c4017802e009c0bf800b02a5000e0b4808700060092027c04d0e460c641a382dd00bd01360268333067d012e183800c80930a2c00e40478556007201fc13502fe0a5409f4033801616241918552804307b4054401d803a00842738522804319ec00e800b004201240254021803a011c027853d0a4e135c0e7820d023a14da00ec4ef0b1a04ac295400180020b0a006c00d00160014056400d801a002c00e83230ac50036005801d0042049c00e80c300a600fc248805d0cf602942a7800d064a0cfc06c81c30abe176c2ae400d841a073c1aa82cd0d9e00342228447029a052417083eb08660fc421182f70e6202dc360822701ca0a6c084803280a71544005803e80430464005c02100160004029400b8016049408f80990d1a029401c8159049206c2029c2c50017014c04082750d1a0924075800b0531014e122856b02f901460dd819c805313fc2c5812f0b5900860148020806700cc1c5404d86ea05bc026404f809e04ac094858c809f13bc0968502809b0d84199813880930c7c0418048809716bc0978504809316c42c7812f0a0d011e2d98509025614fa020c71905e61c4a005c24505d61de40ac800b032500fe191801c806700cc01f84ad025211aa01fc481006700cc23e812f08a100ce096812b08b9001e0038256804b009426884e1025a138a012c19102f21462010c00102da00cc1228192803f009405c401d835e13e200dc1650add005636f820680230004139400b85160ab43c2868b0c410016196818a8003002c0008005002a1a2c0d4400180da004411c800b00360074042801f004204fc027804d00a2011c3ba851d000202b201bc1570b6d007e09e8038802301b4353828b002202ea00dc01b0206193c0ad401b8016053c01c828b02b2002c0a886e301de056c07c8207024a044c20f80a28017002c17382eb04920d341a7834705aa1b8c06280f904ea0ac200ac015003d002e00d8075000b09c40388005063603dc0054021804602041a58207024a044c01b8021067d00de05181130e3d004615f80110145006e01b827104ea00e4015801b019e1e1201cc1ab031900de101867c8053031c014402f82ca139200ec02f003a054a01ac00f070e0612010c3790d85003e01c86b1006a1c04020804b00e61c1401f800f0dd602d407e82a500420332007c0390d6200fc01b811b0d9a02cc0658689001e02ac021861c801f00e435880b3001e01cc382804b04fe043403c803f0e860a740294037806a00e4068829880430c3404a400f801e1874024803700421c0a01bc04b0072018414e8036801f00d43808059006a00e4380804b001e014e0468702801f00fc01c86b10082022c034839300e61c1413f824b0596003c36680530dfa0cf40534049806a1c04024861d00b201aa024c0490d9a014c37e80550df6069c19e870a80ab012436680530dfa066401a870100721ac403f833d0e1606b437f812108521c0c02186890e12113c3b6807680a7067c0cd81a10dfe1bec385807f0e9d012601c86b10656012430e809300861a22024c1410732019a01ac04900ae1bac03e805b023601940398705009600e4358803f00aa00d405580690726014c0cc80a280b7012c01c86b1007e1b341d7861d006a02ac0348393001e016a02bc04b00e61c1401c86b1054a015c032c3af0c39016e3bd87028097016c06e870300960224380404b80b6012606e87030092012c30e405b8e0e00e4358803f00b601ec30e8035015601a41ca83a104f2019203dc04900b701cc38280dd0e06089413e870101d2094402d80ab015e1bf419e811680b701cc38280dd0e0609f4112870101c60f341dc80390d62016c03c803f01fe0eac0cc81070d9a02cc06a810b00f6028c098811f0dfe1bac1058132821701cc13d410782461e6a07fc1070212051a074c0730e0a) (q (ReplayFast.packedGroup 4 0xa006c6f70c2a003437c402d852e00ae0098188805303c400a80650e421c740068658801f05cc007401d82de003a00cc16b001f19ec00740158066069426a8180801f003c1ba8086801f005c00a848507fe038406f802d003200ac1ba80a102ce097401a800f00820cec26f82bb0099006600a80e106ea037c016825d005602840b3870d07fe1a5c24280170052003c02080190222007402a853a805f00f402f4015801600540178061008a13f427484f10a160ae40314045802a00bc030836f06ea011402c804b09e601440314045802a0dd4022850d09f6013c02d4045810e096c38a804f09a900561ba804704b6011403383af002a1b5402986d8802b011c022837501ca0052033c6d701ca1aea023c449052e04041ba825b008e039a030c01700ce0184097850100d2013c28a804b00b501a600b806906ea145a034c067002e04bc030406780ce005c27b4067802e14cc2cb4063839e083422b83f900c6026a00dc01b0a41019615a82bb00c3002c2dc83230ad9006e00d812b005d017e060852e80b70dd412d871480ab0aec15b853880a3143428b82b9005100fe01f86b50a2100fe15d803e808f014c028863c807f0adc27d4037809200fc05d803f006301240234021817a03ea00ac6bd002a1ae412c86bb00aa0ebc2eb401580a6) (ReplayFast.packedGroup 3 0x5000200340018299003a0cf40af4005800e0264006800106c6000c002816d00120a6407680ef067e03d41a9801f0289001e001800d053209e400083af000e005c1638005004600c401c800b0d261e6c017802d08a5003600082970efa05a4191802480170e140018465004203ec14c802b0162004c13c803f0d32032c362400184b6000400b80f100160054043816900ca013c02587208003000402b80308003000c0008043002e00dc0138010800300ec00040038692012414a801701e2000c003800b005205a400a804b00ca021c012805d003200340a581650035000e1a4800f00ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12875 : (runProg 5 (evenMask 217) (s12875,get4 s12875 0) p12875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h102 h104 h107 h108 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u44 := (R u108 Z2242 108)
  have u106 := (R (R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108) u112 112)
  have u124 := (R (R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108) u112 112)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u126 (R u106 (R u102 Z2391 102) 106) 126)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u94 := (R (R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126) u128 128)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s12875 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u94 (R u93 Z1475 93) 94),Z3642,Z6768⟩,⟨(R u71 (R u65 Z233 65) 71),(R u7 Z1993 7),(R (R Z4095 u78 78) u112 112),Z6924⟩,⟨Z657,(R Z2663 u116 116),(R (R Z4875 u76 76) u107 107),(R Z7589 u28 28)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z3261 u125 125) u128 128),(R Z5488 u112 112),(R (R u84 Z1020 84) u116 116)⟩⟩,⟨⟨(R u65 Z26 65),(R u1 Z1663 1),Z3762,Z6810⟩,⟨(R u71 Z330 71),(R Z2213 u44 44),(R Z4342 u112 112),Z7046⟩,⟨(R u71 Z748 71),(R u62 (R u54 Z2781 54) 62),(R (R (R Z4939 u78 78) u90 90) u96 96),(R Z7830 u116 116)⟩,⟨(R u7 Z1139 7),Z3373,(R (R Z5675 u100 100) u107 107),(R u7 Z1139 7)⟩⟩,⟨⟨(R u1 Z44 1),(R u102 Z1744 102),Z3880,(R Z6847 u28 28)⟩,⟨(R u65 Z427 65),(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z4604 u107 107),(R Z7156 u116 116)⟩,⟨(R u65 Z847 65),(R u57 Z2941 57),(R (R Z5036 u78 78) u112 112),(R u65 Z847 65)⟩,⟨(R u71 Z1175 71),Z3430,Z6715,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1822,(R (R Z4002 u76 76) u100 100),Z6887⟩,⟨(R (R Z544 u76 76) u107 107),(R u54 Z2573 54),(R (R (R Z4771 u76 76) u86 86) u96 96),(R Z7270 u116 116)⟩,⟨(R u84 Z947 84),(R u124 (R u121 Z3045 121) 124),(R (R Z5252 u86 86) u100 100),(R u84 Z947 84)⟩,⟨Z1355,Z3545,Z6748,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z1553,Z3649,Z6776⟩,⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R u57 Z2097 57),(R Z4108 u78 78),(R Z6961 u28 28)⟩,⟨(R u16 (R u7 Z710 7) 16),(R (R (R Z2688 u20 20) u56 56) u60 60),(R Z4882 u76 76),(R (R Z7595 u28 28) u116 116)⟩,⟨(R u93 Z1064 93),Z3322,(R (R Z5619 u96 96) u107 107),(R u93 Z1064 93)⟩⟩,⟨⟨(R u65 Z30 65),(R u1 Z1678 1),Z3799,Z6817⟩,⟨(R u7 Z337 7),Z2336,(R (R Z4424 u96 96) u100 100),(R Z7058 u28 28)⟩,⟨(R u16 Z770 16),(R Z2848 u56 56),(R (R (R Z4982 u78 78) u96 96) u107 107),(R u16 Z770 16)⟩,⟨(R u7 Z1146 7),Z3382,(R Z5694 u100 100),(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z65 65),(R u106 Z1758 106),Z3885,Z6856⟩,⟨Z436,(R (R Z2453 u103 103) u107 107),(R Z4655 u112 112),Z7179⟩,⟨Z873,(R u121 Z2956 121),(R Z5043 u78 78),Z873⟩,⟨(R (R Z1205 u20 20) u56 56),Z3446,Z6720,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z163,(R Z1893 u38 38),(R (R Z4022 u76 76) u112 112),(R Z6891 u28 28)⟩,⟨(R u16 Z557 16),(R (R Z2611 u118 118) u122 122),(R Z4807 u76 76),(R Z7290 u116 116)⟩,⟨(R u84 Z997 84),(R u121 Z3057 121),(R (R Z5292 u86 86) u112 112),(R u84 Z997 84)⟩,⟨(R Z1364 u28 28),Z3563,Z6753,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u93 Z1590 93),Z3665,Z6799⟩,⟨(R u7 Z312 7),(R u121 Z2126 121),(R (R Z4205 u86 86) u100 100),(R Z6990 u116 116)⟩,⟨(R u7 Z719 7),Z2757,(R (R Z4888 u76 76) u112 112),(R Z7710 u116 116)⟩,⟨Z1079,Z3333,(R (R Z5632 u96 96) u112 112),Z1079⟩⟩,⟨⟨(R u65 Z34 65),(R u65 Z1695 65),Z3824,Z6826⟩,⟨Z387,(R (R Z2346 u110 110) u125 125),(R Z4450 u96 96),(R Z7097 u28 28)⟩,⟨(R u16 Z778 16),(R u120 Z2855 120),(R (R Z4987 u78 78) u96 96),(R u16 Z778 16)⟩,⟨(R u71 Z1161 71),Z3388,(R Z5819 u112 112),(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z71 65),Z1788,(R (R Z3975 u76 76) u78 78),Z6863⟩,⟨Z499,(R u121 Z2538 121),(R (R (R Z4734 u76 76) u78 78) u86 86),Z7241⟩,⟨(R u84 Z906 84),(R u121 Z2963 121),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u84 Z906 84)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3500,Z6731,(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨Z194,(R u102 Z1905 102),(R Z4031 u76 76),Z6895⟩,⟨(R Z623 u29 29),Z2620,(R (R Z4832 u76 76) u96 96),(R Z7510 u116 116)⟩,⟨(R u84 Z1002 84),Z3231,(R (R Z5346 u90 90) u96 96),(R u84 Z1002 84)⟩,⟨Z1372,Z3575,Z6757,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1604 u96 96),Z3719,Z6806⟩,⟨(R u71 Z324 71),(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z4240 u86 86),(R Z7034 u116 116)⟩,⟨(R u7 Z725 7),(R (R Z2767 u118 118) u125 125),(R (R (R Z4924 u78 78) u86 86) u96 96),(R (R Z7766 u28 28) u116 116)⟩,⟨Z1129,Z3355,(R Z5638 u96 96),Z1129⟩⟩,⟨⟨(R u1 Z39 1),(R u65 Z1703 65),Z3861,Z6833⟩,⟨(R u1 Z398 1),Z2407,(R Z4491 u100 100),(R Z7129 u28 28)⟩,⟨(R u1 Z817 1),Z2866,(R (R (R Z5022 u78 78) u107 107) u112 112),(R u1 Z817 1)⟩,⟨(R u71 Z1169 71),Z3424,(R Z5842 u112 112),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1814 u100 100) u103 103),(R Z3990 u76 76),(R Z6881 u116 116)⟩,⟨Z519,(R u121 Z2547 121),(R (R Z4745 u76 76) u78 78),(R (R Z7255 u28 28) u116 116)⟩,⟨(R Z940 u20 20),(R u57 Z3031 57),(R (R Z5243 u86 86) u96 96),(R Z940 u20 20)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z3506,Z6741,(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u104 (R u102 Z1963 102) 104),(R (R Z4060 u78 78) u90 90),Z6910⟩,⟨(R u93 Z644 93),Z2658,(R (R Z4843 u76 76) u100 100),Z7549⟩,⟨(R u84 Z1010 84),Z3257,(R Z5407 u90 90),(R u84 Z1010 84)⟩,⟨Z1390,Z3619,Z6763,Z1390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u94 (R u93 Z1481 93) 94),Z3644,Z6770⟩,⟨Z261,(R u7 Z1995 7),(R Z4100 u78 78),Z6925⟩,⟨(R u16 Z663 16),(R Z2664 u116 116),(R (R Z4876 u76 76) u112 112),(R Z7590 u28 28)⟩,⟨(R (R u84 Z1021 84) u116 116),Z3318,(R Z5489 u112 112),(R (R u84 Z1021 84) u116 116)⟩⟩,⟨⟨(R u65 Z27 65),(R u1 Z1666 1),Z3763,Z6811⟩,⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z2295,Z4350,Z7047⟩,⟨(R u71 Z749 71),(R u62 (R u54 Z2790 54) 62),(R (R Z4944 u78 78) u90 90),(R u71 Z749 71)⟩,⟨(R u7 Z1141 7),Z3375,(R (R Z5676 u100 100) u107 107),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z62 65),(R u106 Z1746 106),Z3881,Z6849⟩,⟨(R u65 Z428 65),(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z4619 u107 107),(R Z7161 u116 116)⟩,⟨(R u65 Z849 65),(R u57 Z2947 57),(R (R Z5037 u78 78) u112 112),(R u65 Z849 65)⟩,⟨Z1182,Z3441,Z6717,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1828,(R (R Z4004 u76 76) u100 100),Z6888⟩,⟨(R Z545 u107 107),Z2576,(R (R (R Z4777 u76 76) u86 86) u112 112),Z7275⟩,⟨(R u84 Z950 84),(R u124 (R u121 Z3046 121) 124),(R (R Z5253 u86 86) u100 100),(R u84 Z950 84)⟩,⟨Z1358,Z3546,Z6750,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),Z1558,Z3651,Z6793⟩,⟨(R u7 Z305 7),(R u121 (R u106 Z2115 106) 121),(R Z4120 u78 78),Z6964⟩,⟨(R u16 (R u7 Z713 7) 16),(R (R Z2689 u20 20) u56 56),(R (R Z4883 u76 76) u112 112),(R Z7596 u28 28)⟩,⟨(R u93 Z1067 93),Z3323,(R (R Z5620 u96 96) u107 107),(R u93 Z1067 93)⟩⟩,⟨⟨(R u65 Z31 65),(R u65 Z1689 65),Z3800,Z6818⟩,⟨(R u16 (R u7 Z339 7) 16),(R (R Z2342 u110 110) u125 125),(R (R Z4434 u96 96) u107 107),Z7060⟩,⟨(R u16 Z771 16),(R Z2850 u56 56),(R (R Z4983 u78 78) u96 96),(R u16 Z771 16)⟩,⟨(R u7 Z1148 7),Z3384,(R (R Z5796 u107 107) u112 112),(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z66 65),Z1765,Z3886,Z6860⟩,⟨Z440,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z4660 u112 112),Z7185⟩,⟨Z882,(R u121 Z2957 121),(R Z5046 u78 78),Z882⟩,⟨(R (R Z1207 u20 20) u56 56),Z3469,Z6724,(R (R Z1207 u20 20) u56 56)⟩⟩,⟨⟨(R Z164 u20 20),(R Z1894 u38 38),(R (R Z4023 u76 76) u112 112),Z6892⟩,⟨Z599,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4808 u76 76),(R Z7322 u28 28)⟩,⟨(R u84 Z998 84),(R u121 Z3059 121),(R (R Z5294 u86 86) u112 112),(R u84 Z998 84)⟩,⟨(R Z1366 u28 28),Z3564,(R Z6754 u28 28),(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u93 Z1591 93),Z3666,Z6800⟩,⟨(R u7 Z315 7),(R u121 Z2128 121),(R (R Z4220 u86 86) u107 107),Z7009⟩,⟨(R u7 Z720 7),Z2761,(R Z4889 u76 76),(R Z7751 u28 28)⟩,⟨Z1082,Z3351,(R (R Z5633 u96 96) u112 112),Z1082⟩⟩,⟨⟨(R u1 Z36 1),(R u65 Z1698 65),Z3835,Z6828⟩,⟨(R u1 Z389 1),Z2401,(R Z4452 u96 96),(R Z7105 u116 116)⟩,⟨(R u16 Z779 16),(R u120 Z2856 120),(R (R Z4990 u78 78) u96 96),(R u16 Z779 16)⟩,⟨(R u71 Z1163 71),Z3390,(R Z5822 u112 112),(R u71 Z1163 71)⟩⟩,⟨⟨Z88,Z1790,(R (R Z3976 u76 76) u78 78),Z6866⟩,⟨Z503,(R u121 Z2541 121),(R (R (R Z4735 u76 76) u78 78) u90 90),(R Z7246 u116 116)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5238 u86 86) u96 96) u107 107),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 Z1276 121),Z3501,Z6732,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z1923 u103 103),(R Z4032 u76 76),Z6898⟩,⟨(R Z625 u29 29),Z2623,(R (R Z4833 u76 76) u96 96),(R Z7520 u116 116)⟩,⟨(R u84 Z1004 84),(R (R Z3233 u61 61) u64 64),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u84 Z1004 84)⟩,⟨Z1373,Z3611,Z6758,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u16 Z1614 16),Z3722,Z6807⟩,⟨(R u71 Z325 71),Z2204,(R (R Z4264 u90 90) u96 96),Z7040⟩,⟨(R u71 Z742 71),(R (R Z2769 u118 118) u125 125),(R (R (R Z4930 u78 78) u86 86) u112 112),(R (R Z7768 u28 28) u116 116)⟩,⟨(R u7 Z1132 7),Z3357,(R Z5639 u96 96),(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1734 u38 38) u42 42),Z3866,(R Z6840 u28 28)⟩,⟨(R u65 Z415 65),Z2413,(R Z4592 u107 107),(R Z7130 u28 28)⟩,⟨(R u1 Z823 1),(R Z2877 u103 103),(R (R Z5028 u78 78) u107 107),(R u1 Z823 1)⟩,⟨(R u71 Z1171 71),Z3425,Z5856,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z3998 u76 76) u96 96),(R Z6883 u116 116)⟩,⟨Z531,(R u121 Z2548 121),(R (R Z4746 u76 76) u78 78),Z7258⟩,⟨(R Z941 u20 20),(R u57 Z3032 57),(R (R (R Z5249 u86 86) u100 100) u107 107),(R Z941 u20 20)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3519,Z6742,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z4064 u78 78),(R Z6915 u116 116)⟩,⟨(R Z647 u78 78),(R Z2660 u116 116),(R (R (R Z4869 u76 76) u107 107) u112 112),(R Z7568 u28 28)⟩,⟨(R u84 Z1013 84),(R (R Z3258 u125 125) u128 128),(R Z5437 u96 96),(R u84 Z1013 84)⟩,⟨Z1391,Z3620,Z6765,Z1391⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u93 Z1487 93),Z3645,Z6772⟩,⟨Z268,(R u7 Z1996 7),(R Z4103 u78 78),(R Z6930 u116 116)⟩,⟨Z705,Z2665,(R Z4877 u76 76),(R Z7591 u28 28)⟩,⟨(R Z1044 u29 29),Z3319,(R (R (R Z5589 u96 96) u100 100) u107 107),(R Z1044 u29 29)⟩⟩,⟨⟨(R u65 Z28 65),(R u1 Z1672 1),Z3787,Z6812⟩,⟨(R u7 Z335 7),Z2310,Z4352,(R Z7051 u116 116)⟩,⟨(R u71 Z751 71),Z2825,(R (R (R Z4945 u78 78) u90 90) u112 112),(R u71 Z751 71)⟩,⟨(R u7 Z1143 7),Z3378,(R (R Z5679 u100 100) u107 107),(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z63 65),(R u106 (R u102 Z1755 102) 106),Z3882,Z6850⟩,⟨(R u65 Z430 65),(R (R Z2451 u103 103) u112 112),(R Z4620 u107 107),(R Z7170 u116 116)⟩,⟨(R u65 Z856 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5038 u78 78) u112 112),(R u65 Z856 65)⟩,⟨Z1184,Z3443,Z6718,Z1184⟩⟩,⟨⟨Z141,Z1834,(R (R Z4014 u76 76) u107 107),Z6889⟩,⟨(R u16 Z547 16),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4786 u76 76) u90 90) u96 96),(R Z7276 u116 116)⟩,⟨(R u84 Z952 84),(R u124 (R u121 Z3048 121) 124),(R (R Z5254 u86 86) u100 100),(R u84 Z952 84)⟩,⟨(R Z1362 u28 28),Z3547,Z6751,(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1560,Z3661,Z6794⟩,⟨(R u7 Z306 7),(R u121 (R u106 Z2117 106) 121),(R Z4196 u86 86),Z6975⟩,⟨(R u16 (R u7 Z714 7) 16),Z2719,(R (R Z4884 u76 76) u112 112),(R Z7610 u116 116)⟩,⟨(R Z1072 u86 86),Z3326,(R (R Z5625 u96 96) u112 112),(R Z1072 u86 86)⟩⟩,⟨⟨(R u65 Z32 65),(R u65 Z1692 65),Z3821,Z6822⟩,⟨(R u7 Z340 7),(R (R Z2344 u110 110) u125 125),(R (R Z4443 u96 96) u112 112),Z7061⟩,⟨(R u16 Z774 16),(R u120 Z2852 120),(R (R Z4985 u78 78) u96 96),(R u16 Z774 16)⟩,⟨(R u7 Z1149 7),Z3385,(R (R Z5797 u107 107) u112 112),(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z67 65),Z1773,(R Z3895 u76 76),(R Z6861 u116 116)⟩,⟨(R Z462 u42 42),(R u57 Z2509 57),Z4676,(R Z7217 u28 28)⟩,⟨Z884,(R u121 Z2961 121),(R (R (R Z5196 u86 86) u90 90) u100 100),Z884⟩,⟨(R u120 (R u84 Z1215 84) 120),Z3470,Z6725,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R Z166 u20 20),Z1897,(R (R Z4024 u76 76) u112 112),Z6893⟩,⟨(R Z620 u29 29),Z2613,(R (R (R Z4829 u76 76) u96 96) u107 107),Z7367⟩,⟨(R u84 Z999 84),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R Z5297 u86 86) u112 112),(R u84 Z999 84)⟩,⟨Z1369,Z3572,Z6755,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u93 Z1594 93),Z3668,Z6803⟩,⟨(R u7 Z316 7),(R u108 (R u106 Z2164 106) 108),(R (R Z4228 u86 86) u112 112),Z7016⟩,⟨(R u7 Z722 7),Z2764,(R Z4893 u76 76),(R (R Z7752 u28 28) u116 116)⟩,⟨Z1088,Z3352,(R (R Z5634 u96 96) u112 112),Z1088⟩⟩,⟨⟨(R u1 Z37 1),(R u65 Z1700 65),Z3840,Z6831⟩,⟨(R u1 Z392 1),Z2402,(R (R Z4480 u100 100) u107 107),(R Z7116 u116 116)⟩,⟨(R u16 Z780 16),(R u120 Z2858 120),(R (R Z4996 u78 78) u100 100),(R u16 Z780 16)⟩,⟨(R u71 Z1165 71),Z3415,(R Z5838 u112 112),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1791,(R (R Z3984 u76 76) u86 86),Z6868⟩,⟨Z514,(R u121 Z2542 121),(R (R (R Z4742 u76 76) u78 78) u107 107),(R Z7249 u28 28)⟩,⟨Z917,(R u57 Z3029 57),(R (R (R Z5240 u86 86) u96 96) u112 112),Z917⟩,⟨(R u121 Z1277 121),Z3503,Z6735,(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u104 (R u102 Z1951 102) 104),(R Z4046 u76 76),(R Z6899 u116 116)⟩,⟨(R u93 Z637 93),Z2632,(R (R Z4834 u76 76) u96 96),(R (R Z7529 u28 28) u116 116)⟩,⟨(R u84 Z1007 84),(R (R Z3234 u61 61) u64 64),(R (R Z5384 u90 90) u107 107),(R u84 Z1007 84)⟩,⟨Z1377,Z3613,Z6761,Z1377⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3752,(R Z6808 u28 28)⟩,⟨(R u71 Z327 71),Z2207,(R Z4318 u96 96),Z7041⟩,⟨(R u71 Z745 71),(R (R Z2770 u118 118) u125 125),(R (R Z4931 u78 78) u86 86),(R Z7815 u116 116)⟩,⟨(R u7 Z1135 7),Z3359,(R Z5642 u96 96),(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z41 1),(R Z1735 u38 38),Z3868,(R Z6841 u28 28)⟩,⟨(R u65 Z418 65),Z2427,(R (R Z4594 u107 107) u112 112),(R (R Z7135 u28 28) u116 116)⟩,⟨(R u65 Z843 65),(R u120 (R u104 Z2914 104) 120),(R (R Z5029 u78 78) u112 112),(R u65 Z843 65)⟩,⟨(R u71 Z1172 71),Z3427,Z6713,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1817 u103 103) u107 107),(R (R Z3999 u76 76) u96 96),Z6884⟩,⟨(R (R Z541 u76 76) u107 107),(R u121 Z2551 121),(R (R Z4747 u76 76) u78 78),Z7262⟩,⟨(R Z942 u20 20),(R u57 Z3033 57),(R (R Z5250 u86 86) u100 100),(R Z942 u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3522,Z6745,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u7 Z1990 7),(R (R Z4071 u78 78) u96 96),Z6920⟩,⟨(R u16 Z653 16),(R Z2661 u116 116),(R (R Z4870 u76 76) u107 107),(R Z7578 u28 28)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z3259 u125 125) u128 128),(R Z5438 u96 96),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1393,Z3633,Z6766,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R u93 Z1499 93) u125 125),Z3647,Z6773⟩,⟨(R Z269 u38 38),(R u7 Z1997 7),(R Z4104 u78 78),(R Z6957 u116 116)⟩,⟨(R u16 (R u7 Z707 7) 16),Z2669,(R Z4879 u76 76),(R Z7594 u28 28)⟩,⟨Z1046,Z3320,(R (R Z5592 u96 96) u100 100),Z1046⟩⟩,⟨⟨(R u65 Z29 65),(R u1 Z1674 1),Z3795,Z6815⟩,⟨(R u16 (R u7 Z336 7) 16),Z2332,(R (R Z4422 u96 96) u100 100),Z7056⟩,⟨(R u16 Z764 16),Z2836,(R Z4958 u78 78),(R u16 Z764 16)⟩,⟨(R u7 Z1145 7),Z3380,(R (R Z5687 u100 100) u112 112),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z64 65),(R u106 (R u102 Z1756 102) 106),Z3883,Z6853⟩,⟨(R u65 Z431 65),(R (R (R Z2452 u103 103) u107 107) u112 112),(R Z4654 u112 112),(R Z7172 u116 116)⟩,⟨Z864,(R u121 Z2955 121),(R (R Z5041 u78 78) u112 112),Z864⟩,⟨(R Z1203 u20 20),Z3445,Z6719,(R Z1203 u20 20)⟩⟩,⟨⟨(R Z162 u20 20),Z1885,(R Z4018 u76 76),Z6890⟩,⟨(R u16 Z551 16),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z4792 u76 76) u90 90) u112 112),Z7277⟩,⟨Z969,(R u121 Z3055 121),(R (R Z5257 u86 86) u100 100),Z969⟩,⟨(R Z1363 u28 28),Z3550,Z6752,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1574 u29 29),Z3663,Z6795⟩,⟨(R u7 Z309 7),(R u121 (R u106 Z2119 106) 121),(R (R Z4204 u86 86) u96 96),(R Z6980 u116 116)⟩,⟨(R u7 Z716 7),Z2735,(R (R Z4885 u76 76) u112 112),(R Z7641 u116 116)⟩,⟨Z1077,Z3327,(R Z5628 u96 96),Z1077⟩⟩,⟨⟨(R u65 Z33 65),(R u65 Z1694 65),Z3823,Z6823⟩,⟨(R u16 (R u7 Z342 7) 16),(R (R Z2345 u110 110) u125 125),(R Z4446 u96 96),(R Z7066 u116 116)⟩,⟨(R u16 Z777 16),(R u120 Z2853 120),(R (R Z4986 u78 78) u96 96),(R u16 Z777 16)⟩,⟨(R u71 Z1158 71),Z3386,(R Z5817 u112 112),(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z69 65),Z1787,(R (R Z3974 u76 76) u78 78),Z6862⟩,⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R u121 Z2535 121),Z4696,Z7220⟩,⟨(R u84 Z894 84),(R u121 Z2962 121),(R (R Z5210 u86 86) u100 100),(R u84 Z894 84)⟩,⟨(R u57 Z1239 57),Z3498,Z6728,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R u102 Z1902 102),(R Z4030 u76 76),Z6894⟩,⟨Z621,Z2619,(R (R Z4830 u76 76) u96 96),(R Z7491 u28 28)⟩,⟨(R u84 Z1001 84),Z3211,(R (R (R Z5345 u90 90) u96 96) u112 112),(R u84 Z1001 84)⟩,⟨Z1370,Z3574,Z6756,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u93 Z1595 93),Z3670,Z6805⟩,⟨(R u7 Z317 7),(R u108 (R u106 Z2177 106) 108),(R Z4236 u86 86),(R Z7020 u116 116)⟩,⟨(R u7 Z723 7),(R (R Z2766 u118 118) u125 125),(R Z4897 u76 76),(R Z7753 u28 28)⟩,⟨(R u54 Z1089 54),Z3353,(R (R Z5637 u96 96) u112 112),(R u54 Z1089 54)⟩⟩,⟨⟨(R u1 Z38 1),(R u65 Z1701 65),Z3854,Z6832⟩,⟨(R u1 Z396 1),Z2404,(R (R Z4486 u100 100) u112 112),(R Z7126 u116 116)⟩,⟨(R u1 Z814 1),(R u120 Z2860 120),(R (R Z5021 u78 78) u107 107),(R u1 Z814 1)⟩,⟨(R u71 Z1167 71),Z3422,(R Z5839 u112 112),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z3986 u76 76) u90 90),Z6871⟩,⟨Z515,(R u121 Z2544 121),(R (R Z4743 u76 76) u78 78),(R Z7250 u28 28)⟩,⟨(R Z938 u20 20),(R u57 Z3030 57),(R (R Z5241 u86 86) u96 96),(R Z938 u20 20)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3505,(R Z6738 u28 28),(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u104 (R u102 Z1954 102) 104),(R (R Z4056 u78 78) u86 86),Z6900⟩,⟨(R u93 Z641 93),Z2634,(R (R Z4837 u76 76) u96 96),Z7543⟩,⟨(R u84 Z1008 84),Z3254,(R Z5403 u90 90),(R u84 Z1008 84)⟩,⟨Z1389,Z3615,(R Z6762 u116 116),Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1659,Z3756,Z6809⟩,⟨(R u71 Z328 71),(R Z2210 u44 44),(R Z4320 u96 96),(R Z7043 u28 28)⟩,⟨(R u71 Z746 71),(R u62 (R u54 Z2777 54) 62),(R (R Z4933 u78 78) u86 86),(R Z7817 u116 116)⟩,⟨(R u7 Z1137 7),Z3372,(R (R Z5674 u100 100) u107 107),(R u7 Z1137 7)⟩⟩,⟨⟨(R u1 Z42 1),(R u106 (R u102 Z1743 102) 106),Z3875,(R (R Z6846 u28 28) u116 116)⟩,⟨(R u65 Z424 65),Z2443,(R (R Z4596 u107 107) u112 112),Z7145⟩,⟨(R u65 Z845 65),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z5035 u78 78),(R u65 Z845 65)⟩,⟨(R u71 Z1174 71),Z3428,Z6714,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1821,(R (R Z4000 u76 76) u96 96),Z6885⟩,⟨(R (R Z543 u76 76) u107 107),Z2560,(R (R Z4750 u76 76) u78 78),Z7265⟩,⟨Z943,(R u57 Z3034 57),(R (R (R Z5251 u86 86) u100 100) u112 112),Z943⟩,⟨Z1341,Z3524,(R Z6746 u116 116),Z1341⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u7 Z1992 7),(R (R Z4072 u78 78) u96 96),(R Z6922 u28 28)⟩,⟨(R u16 Z654 16),(R Z2662 u116 116),(R (R Z4871 u76 76) u107 107),(R Z7588 u28 28)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z5445 u100 100) u107 107),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u124 (R u84 Z1429 84) 124),Z3641,Z6767,(R u124 (R u84 Z1429 84) 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12875 ok12875)
