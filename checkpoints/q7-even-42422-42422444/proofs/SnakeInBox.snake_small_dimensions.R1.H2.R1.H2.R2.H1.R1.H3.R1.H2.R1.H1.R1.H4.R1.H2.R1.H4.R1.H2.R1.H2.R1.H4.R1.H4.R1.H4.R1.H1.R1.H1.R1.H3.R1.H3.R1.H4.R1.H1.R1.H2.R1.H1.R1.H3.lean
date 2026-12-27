import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s23195 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8053850123) (lf 90117) (lf 90117)) (node (lf 55528357404707) (lf 126450682921018) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027382921) (lf 6051252716781923729434) (lf 14027382921) (lf 14027382921)) (lf 3514795)) (node (node (lf 352267) (lf 125352379449368) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 125351037239372) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12618104422856248573974) (lf 3522875)) (node (node (lf 1812111379) (lf 1080949680932519964) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 828743704423596040) (lf 12282388627) (lf 12282388627)) (lf 61029942616103) (lf 3416479)) (node (node (lf 2214830101) (lf 98964502921268) (lf 2214830101) (lf 2214830101)) (node (lf 105015575691422) (lf 792710507210866700) (lf 105015575691422) (lf 105015575691422)) (lf 62129454063665) (lf 98962489376779))) (node (node (node (lf 1335431) (lf 85768349646872) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 1080989262411497530) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 8191102054232423186464) (lf 44535388921869) (lf 44535388921869)) (lf 3293455)) (node (node (lf 139275) (lf 8043591149838238384156) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 1035947767908483158) (lf 1433647) (lf 1433647)) (lf 630813) (lf 3260743)) (node (node (lf 10182836931262867980292) (lf 864785691555921964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828761849185206420) (lf 7305631303900850290696) (lf 828761849185206420) (lf 828761849185206420)) (lf 1108012517094375590) (lf 119856096296984)) (node (node (lf 6375612447) (lf 981884780365168694) (lf 6375612447) (lf 6375612447)) (node (lf 7121298999747529801888) (lf 8191029990041315360788) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 974947) (lf 100064618807350))) (node (node (node (lf 2483200005) (lf 6442926104) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1035933474257289280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 828755801064947750) (lf 14027448523) (lf 14027448523)) (lf 3277089)) (node (node (lf 1695883) (lf 8043645193033766928412) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 1026940568519573594) (lf 16040583343) (lf 16040583343)) (lf 122610177917086) (lf 3244383)) (node (node (lf 819742003734659206) (lf 981879284820557868) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 6124985642184786214924) (lf 135802505322663) (lf 135802505322663)) (lf 130857723248842) (lf 85770967138332)) (node (node (lf 35736342749209) (lf 100063611813942) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161600707) (lf 855777397621211156) (lf 14161600707) (lf 14161600707)) (lf 8121147447) (lf 105562176749632))) (node (node (node (lf 581639) (lf 119852807929880) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 1035933475868033088) (lf 101166882259080) (lf 101166882259080)) (node (lf 16174948497) (lf 104465416650800) (lf 16174948497) (lf 16174948497)) (lf 3178801)) (node (node (lf 3288604689) (lf 8412697168098940895260) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 1080990361923141728) (lf 132504104607917) (lf 132504104607917)) (lf 1876069) (lf 3375473)) (node (node (lf 85231410240267290920763402) (lf 981883680853540916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627285327898) (lf 6272586616372495335436) (lf 172627285327898) (lf 172627285327898)) (lf 69826572574767) (lf 94567328743468)) (node (node (lf 1335331) (lf 8855473083357955145782) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 738672809240461334) (lf 15369543813) (lf 15369543813)) (lf 17181802684) (lf 119853210615815)))) (node (node (node (node (lf 286731) (lf 1080989263955099748) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 6443155514) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613961) (lf 6272631660065350516762) (lf 1613961) (lf 1613961)) (lf 3211529)) (node (node (lf 1400971) (lf 126452293746712) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 8456503372) (lf 95119232770189) (lf 95119232770189)) (lf 122610245066955) (lf 3440961)) (node (node (lf 10403094675) (lf 8486313016404165951532) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 5903633718300100444168) (lf 169328347856916) (lf 169328347856916)) (lf 108203214782563847118798918) (lf 3441023)) (node (node (lf 86322065875085) (lf 8855419039062914973748) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 999903580276899852) (lf 175926222913568) (lf 175926222913568)) (lf 132507192107185) (lf 98965107228724))) (node (node (node (lf 1335443) (lf 85770362912792) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 131949449314362) (lf 56628540137507) (lf 56628540137507)) (node (lf 5167947789) (lf 101165808025632) (lf 5167947789) (lf 5167947789)) (lf 3162391)) (node (node (lf 385035) (lf 810733703289798684) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 126450683084886) (lf 3154468903) (lf 3154468903)) (lf 69825498701915) (lf 3195211)) (node (node (lf 10537312389) (lf 981879282807177260) (lf 10537312389) (lf 10537312389)) (node (lf 1396146124410372118) (lf 828753600028393480) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 66527500755045) (lf 9328918552)) (node (node (lf 10805829787) (lf 864791189785149494) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933327044768) (lf 6493947549655459119124) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1666396739890462770) (lf 5100748811))) (node (node (node (lf 10000343173) (lf 105559559241752) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 8412697187890150195264) (lf 12416589991) (lf 12416589991)) (node (lf 13893198023) (lf 891813892429758502) (lf 13893198023) (lf 13893198023)) (lf 3211559)) (node (node (lf 1433759) (lf 864776898818342940) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 119855223930970) (lf 62126769446957) (lf 62126769446957)) (lf 1585320401457250336) (lf 3514795)) (node (node (lf 819742003734659206) (lf 94566053838892) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 855765302456254476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 130857051963562) (lf 981870490002604060)) (node (node (lf 53330676293661) (lf 100063611895862) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 999900282278887444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7986798679) (lf 119856096297036))) (node (node (node (lf 1630343) (lf 8053768216) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 119852807929932) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839151123) (lf 12752191592) (lf 5839151123) (lf 5839151123)) (lf 3391797)) (node (node (lf 10805715085) (lf 981870489130188828) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 131949851967584) (lf 16174686353) (lf 16174686353)) (lf 13134550210374361710628) (lf 3359091)) (node (node (lf 120407060603027) (lf 864790090944610356) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 738667311682322444) (lf 12953559213) (lf 12953559213)) (lf 110621361578709332299202606) (lf 94567328907308)) (node (node (lf 2886000675) (lf 1080963974583681078) (lf 2886000675) (lf 2886000675)) (node (lf 12027664488512300269574) (lf 7305658333195195957270) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 210015244632158) (lf 1026940571136852058)))) (node (node (node (node (lf 548899) (lf 126452897874022) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 1026940568519524410) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 855777398023864346) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326217)) (node (node (lf 81000833945388945089052676) (lf 774704902915325980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 125352782102604) (lf 103915460010125) (lf 103915460010125)) (lf 122060489179290) (lf 3178821)) (node (node (lf 12013723795) (lf 819749696624312364) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 855766401699463176) (lf 101716973740181) (lf 101716973740181)) (lf 127008828350631) (lf 9060728843)) (node (node (lf 720662262378037388) (lf 1080962874132398132) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 8781541968785162420236) (lf 106115691389089) (lf 106115691389089)) (lf 132507057660081) (lf 100064618528822))) (node (node (node (lf 1089541) (lf 98961147199512) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 981890277923455040) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 999887085186564128) (lf 6376005711) (lf 6376005711)) (lf 3293463)) (node (node (lf 81605370723245044590002182) (lf 8855256896282189807644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1035953265466703958) (lf 11879702695) (lf 11879702695)) (lf 69825364418639) (lf 3211601)) (node (node (lf 47830433718291) (lf 1080958476085723180) (lf 47830433718291) (lf 47830433718291)) (node (lf 1396180759362191382) (lf 999900281473581064) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1621361844068098150) (lf 131950455947288)) (node (node (lf 10671579287) (lf 8855301946572114755638) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 6493974571253223391252) (lf 5033730115) (lf 5033730115)) (lf 1859795) (lf 6442926091))) (node (node (node (lf 13221601413) (lf 105561572507672) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 1080969471202164800) (lf 11879620745) (lf 11879620745)) (node (lf 16040714439) (lf 101166210678822) (lf 16040714439) (lf 16040714439)) (lf 3162411)) (node (node (lf 1187857) (lf 1035913683047907356) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 1035947769116541018) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1876195) (lf 3457381)) (node (node (lf 18143619751945) (lf 1035922480349102124) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 7674512144379207122956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175177957) (lf 1026906486276390940)) (node (node (lf 87046200935750735069642768) (lf 8855419040162426601526) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940561512599404548) (lf 6051252714582900473878) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16577773750) (lf 131950724382796))) (node (node (node (lf 1188959098322862084) (lf 119855223881752) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 783720904639398026) (lf 131948912230476) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 111063023288394) (lf 14698569923) (lf 14698569923)) (lf 3359031)) (node (node (lf 11879456905) (lf 85769960816668) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1080989262948466788) (lf 3691421747) (lf 3691421747)) (lf 130307497435301) (lf 3408249)) (node (node (lf 981870491076804746) (lf 1026919677798481972) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12684992669) (lf 7453232280287582666764) (lf 12684992669) (lf 12684992669)) (lf 132507192058031) (lf 98959939239947)) (node (node (lf 15235063971) (lf 1035933474257109050) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 999900282413105174) (lf 13893165251) (lf 13893165251)) (lf 3187075) (lf 125353386082400)))) (node (node (node (node (lf 1204357) (lf 9060728952) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 126450683084858) (lf 11611185285) (lf 11611185285)) (node (lf 14698537163) (lf 101165405372442) (lf 14698537163) (lf 14698537163)) (lf 3162383)) (node (node (lf 6346382602072256233604) (lf 774704905868115996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 131949449314380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 745549) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 94564442914860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 675614717875765256) (lf 101716973625493) (lf 101716973625493)) (lf 135805189808295) (lf 100064618266648)) (node (node (lf 846764701413179532) (lf 1035926878798266420) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557105825) (lf 6124994653782087483412) (lf 106115557105825) (lf 106115557105825)) (lf 1085498367919390896) (lf 100062001020939))) (node (node (node (lf 4630585349) (lf 1026920777309929496) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 1080969471202000960) (lf 12282355879) (lf 12282355879)) (node (lf 7449731147) (lf 855780697229885476) (lf 7449731147) (lf 7449731147)) (lf 3195163)) (node (node (lf 1433745) (lf 1026906483658801180) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 126452293746774) (lf 12819226795) (lf 12819226795)) (lf 122610177917086) (lf 3359063)) (node (node (lf 84022336846697872777953286) (lf 94566053756972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 5534689831825006821388) (lf 101717107859607) (lf 101717107859607)) (lf 16040878283) (lf 810733698323546123)) (node (node (lf 14966579351) (lf 100062001201206) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8191075026037589147668) (lf 13624713411) (lf 13624713411)) (lf 2023543) (lf 8456192011))) (node (node (node (lf 1105927) (lf 126450682920984) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 1026926276210622528) (lf 101166882275492) (lf 101166882275492)) (node (lf 12396644407632502292496) (lf 999900283755282474) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3309867)) (node (node (lf 5435957261) (lf 85768350122012) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 1035953265466703968) (lf 132504104607919) (lf 132504104607919)) (lf 15504007363) (lf 3309929)) (node (node (lf 1261025489527668744) (lf 819754093328646196) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953526453) (lf 5682272791614206427148) (lf 12953526453) (lf 12953526453)) (lf 69826572574823) (lf 810742494416699403)) (node (node (lf 88521290514576) (lf 100063611977782) (lf 88521290514576) (lf 88521290514576)) (node (lf 15369543875) (lf 7305631311597431685142) (lf 15369543875) (lf 15369543875)) (lf 25233924200) (lf 9060483158))) (node (node (node (lf 1187977) (lf 8053850136) (lf 1187977) (lf 1187977)) (node (lf 24741897609229) (lf 1035947767908483148) (lf 24741897609229) (lf 24741897609229)) (node (lf 14094467220) (lf 130854232637544) (lf 14094467220) (lf 14094467220)) (lf 3359035)) (node (node (lf 14027202705) (lf 1026906485001322524) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 126452293894246) (lf 12282405043) (lf 12282405043)) (lf 1062975421309026468) (lf 3506553)) (node (node (lf 18143888236557) (lf 98964502839348) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935550638) (lf 855777397084340236) (lf 105565935550638) (lf 105565935550638)) (lf 1974385) (lf 98965375254580)) (node (node (lf 12013887651) (lf 5771984954) (lf 12013887651) (lf 12013887651)) (node (lf 14027382981) (lf 104463671820310) (lf 14027382981) (lf 14027382981)) (lf 3318163) (lf 126450683084811))))) (node (node (node (node (node (lf 155653) (lf 9329115232) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 131948912148538) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630345) (lf 6272613645666841002010) (lf 1630345) (lf 1630345)) (lf 3547567)) (node (node (lf 614411) (lf 125352782102552) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 126450683084876) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1794139) (lf 3350935)) (node (node (lf 1812127763) (lf 810742496027377708) (lf 1812127763) (lf 1812127763)) (node (lf 819754100241744018) (lf 7674512142180183867400) (lf 819754100241744018) (lf 819754100241744018)) (lf 57731273252903) (lf 3359103)) (node (node (lf 2214830093) (lf 981883681256456244) (lf 2214830093) (lf 2214830093)) (node (lf 1581121) (lf 909828289194442764) (lf 1581121) (lf 1581121)) (lf 1657386792662138960) (lf 98965375418420))) (node (node (node (lf 1204363) (lf 1026906483658555416) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 125352782102586) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436448837) (lf 104465953980448) (lf 5436448837) (lf 5436448837)) (lf 3326223)) (node (node (lf 253969) (lf 810733701276532764) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 1080983764853276758) (lf 3288719403) (lf 3288719403)) (lf 1567305452923486236) (lf 3293511)) (node (node (lf 99516339626131) (lf 864785692898099244) (lf 99516339626131) (lf 99516339626131)) (node (lf 846776247694688404) (lf 7674566185375712411656) (lf 846776247694688404) (lf 846776247694688404)) (lf 1108016365720617126) (lf 6442647559)) (node (node (lf 2080595991) (lf 100062001053750) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 675621314945531924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 974899) (lf 100064618856502))) (node (node (node (lf 4630683653) (lf 125351036928024) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 1080969471202082880) (lf 11879637157) (lf 11879637157)) (node (lf 14027448519) (lf 828759099599880230) (lf 14027448519) (lf 14027448519)) (lf 3227941)) (node (node (lf 1302663) (lf 864776896805077020) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1035947767908532314) (lf 1450033) (lf 1450033)) (lf 6510338081) (lf 3277151)) (node (node (lf 86871553228934) (lf 1026915279752134700) (lf 86871553228934) (lf 86871553228934)) (node (lf 135802505322647) (lf 6272559594774731063308) (lf 135802505322647) (lf 135802505322647)) (lf 130857723248810) (lf 85771235573788)) (node (node (lf 18143888220177) (lf 100064014467126) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235342531) (lf 855780696156143636) (lf 15235342531) (lf 15235342531)) (lf 8523800679) (lf 105562176946240))) (node (node (node (lf 1122439) (lf 6443155480) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1080969471739166784) (lf 1400875) (lf 1400875)) (node (lf 131955422773392) (lf 111063426596938) (lf 131955422773392) (lf 131955422773392)) (lf 3211569)) (node (node (lf 5436088337) (lf 8486484144393913319452) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 126451891093600) (lf 132503030833297) (lf 132503030833297)) (lf 57731139018789) (lf 3408241)) (node (node (lf 85232590831888008332066826) (lf 98962489425972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 6493947545257412608012) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 69826438291535) (lf 981879282806915079)) (node (node (lf 2617548835) (lf 1035927977907241014) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 828753600967917590) (lf 15369543813) (lf 15369543813)) (lf 1720444884563640414) (lf 119855827910746)))) (node (node (node (node (lf 548875) (lf 125353386246244) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 125351037157434) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712265) (lf 6493992588950267789338) (lf 1712265) (lf 1712265)) (lf 3227913)) (node (node (lf 1663115) (lf 131949449314328) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 1035953265466703948) (lf 130303739125901) (lf 130303739125901)) (lf 122610245001371) (lf 3473729)) (node (node (lf 12013707411) (lf 810742499382820908) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 6124994647185017716744) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 108203214782563847118798886) (lf 3473791)) (node (node (lf 88521223348365) (lf 981883683269722164) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421873) (lf 104463000731660) (lf 106115691421873) (lf 106115691421873)) (lf 141303419363537) (lf 98964502642699))) (node (node (node (lf 1597587) (lf 94563100622872) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 131949851967546) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 999903581619077152) (lf 1695823) (lf 1695823)) (lf 3211543)) (node (node (lf 385055) (lf 819740899189112860) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 131948912312406) (lf 7449468971) (lf 7449468971)) (lf 69825498701911) (lf 3244363)) (node (node (lf 12147990677) (lf 94564443062316) (lf 12147990677) (lf 12147990677)) (node (lf 1396180759362289702) (lf 104465953783816) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 66528037642343) (lf 125353386082328)) (node (node (lf 10805829783) (lf 864791190456238134) (lf 10805829783) (lf 10805829783)) (node (lf 9445602263833815416992) (lf 6051252713483388846100) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2023651) (lf 119856096297018))) (node (node (node (lf 11074084997) (lf 1026926274868150296) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 8855419045659984740416) (lf 11879637129) (lf 11879637129)) (node (lf 14966972619) (lf 909828290939273254) (lf 14966972619) (lf 14966972619)) (lf 3227943)) (node (node (lf 1695903) (lf 981870486714155036) (lf 1695903) (lf 1695903)) (node (lf 62126769446929) (lf 8486529214475047567450) (lf 62126769446929) (lf 62126769446929)) (lf 1859683) (lf 3375461)) (node (node (lf 18143619768341) (lf 94566456492076) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 7231790286609372577804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1974509) (lf 85770967449628)) (node (node (lf 35736342700049) (lf 100064014549046) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 101165002719252) (lf 1613893) (lf 1613893)) (lf 7986798647) (lf 9328918604))) (node (node (node (lf 1122313) (lf 8456421400) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 6443155532) (lf 11745468587) (lf 11745468587)) (node (lf 1794259) (lf 130854635896942) (lf 1794259) (lf 1794259)) (lf 3424565)) (node (node (lf 11879456909) (lf 1026906483659112476) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 8456700000) (lf 132504104607889) (lf 132504104607889)) (lf 1603336999258325028) (lf 3391859)) (node (node (lf 711654513434574986) (lf 98961818484788) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559197) (lf 6272640659568023879692) (lf 12953559197) (lf 12953559197)) (lf 16175194343) (lf 94567060668460)) (node (node (lf 11208532131) (lf 100064014827574) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 104465953898518) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17248952513) (lf 1080983764853276679)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897923174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 1035947767908483130) (lf 15369281699) (lf 15369281699)) (node (lf 12175202411205714526218) (lf 104465953931290) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3195149)) (node (node (lf 81000834017446539126980612) (lf 774704903586414620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1080990361923141708) (lf 130303739076749) (lf 130303739076749)) (lf 120410617757850) (lf 3195205)) (node (node (lf 14161207443) (lf 8486322023603420708908) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 7305586267904576503816) (lf 103915996995733) (lf 103915996995733)) (lf 135805726941383) (lf 85770966892568)) (node (node (lf 846764701413228692) (lf 98964100350004) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691323553) (lf 909804097522712588) (lf 106115691323553) (lf 106115691323553)) (lf 141303419117745) (lf 981884783653765174))) (node (node (node (lf 872488965) (lf 98962489376792) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 105559559340096) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 828753601907441700) (lf 7449747535) (lf 7449747535)) (lf 3326231)) (node (node (lf 1187979) (lf 85767007715356) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1080989262411497558) (lf 12819243183) (lf 12819243183)) (lf 105784551419033653416149022) (lf 3244369)) (node (node (lf 30238650343447) (lf 94566053675052) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 101164197412872) (lf 105015777091751) (lf 105015777091751)) (lf 16040960227) (lf 9060679704)) (node (node (lf 12819095707) (lf 864791192066850870) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 828750302298767380) (lf 5570601027) (lf 5570601027)) (lf 1859763) (lf 9328918586))) (node (node (node (lf 11074183301) (lf 5771984920) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 105561170116672) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 1071957877524906022) (lf 16040845519) (lf 16040845519)) (lf 3195179)) (node (node (lf 1140957193) (lf 1080949679992700956) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 1035947769519194202) (lf 132503030849709) (lf 132503030849709)) (lf 15369789635) (lf 3539301)) (node (node (lf 1261025489527685140) (lf 1035922480751755308) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115288719541) (lf 8191020978444014092300) (lf 106115288719541) (lf 106115288719541)) (lf 16175177901) (lf 1035913685262712860)) (node (node (lf 87046201075363972919787536) (lf 1026920777310273590) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1459221259480481796) (lf 6125039690877872898070) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 206716307161192) (lf 9060679756))) (node (node (node (lf 1188963496369373188) (lf 125351037239320) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1417261) (lf 8053768268) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 114361558171728) (lf 14698569875) (lf 14698569875)) (lf 3408183)) (node (node (lf 14026940553) (lf 85770363469852) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 1080989263351119972) (lf 3959857203) (lf 3959857203)) (lf 129757741859012) (lf 3424633)) (node (node (lf 981871590588432522) (lf 1035926877187440692) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372719) (lf 747674510937079820) (lf 106115691372719) (lf 106115691372719)) (lf 16040911055) (lf 98965375107124)) (node (node (lf 11476983971) (lf 1080969471201902650) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 101165136936982) (lf 15503777987) (lf 15503777987)) (lf 3195139) (lf 125351037239307)))) (node (node (node (node (lf 1597573) (lf 8456699915) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 131948912312378) (lf 15369347237) (lf 15369347237)) (node (lf 14698504387) (lf 999903581216423962) (lf 14698504387) (lf 14698504387)) (lf 3211535)) (node (node (lf 702640716170477700) (lf 774704906270769180) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488486540) (lf 131949851967564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 745501) (lf 3162439)) (node (node (lf 1220629) (lf 1035922479140782124) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 6125039683181291503624) (lf 103915996881045) (lf 103915996881045)) (lf 1108016365720846534) (lf 9060171800)) (node (node (lf 1302559) (lf 1080962874669400116) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 6493929535256949604372) (lf 106115288670369) (lf 106115288670369)) (lf 9445818464107209818288) (lf 100064887046198))) (node (node (node (lf 1409392645) (lf 100063611633688) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 105561169952832) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 792723701350400036) (lf 6375989319) (lf 6375989319)) (lf 3277083)) (node (node (lf 1695889) (lf 1035913683047759900) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 131949449314390) (lf 16040452267) (lf 16040452267)) (lf 14967062686) (lf 3342685)) (node (node (lf 84023517438318590189256710) (lf 981879283209945132) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 5682263784414951669772) (lf 105015642841255) (lf 105015642841255)) (lf 16040878251) (lf 810733704162213916)) (node (node (lf 14966841503) (lf 1026920777310109750) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 720657311219318804) (lf 14161584323) (lf 14161584323)) (lf 8523817079) (lf 105562176585792))) (node (node (node (lf 73735) (lf 131948912148504) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 1026926276613275712) (lf 96768164659336) (lf 96768164659336)) (node (lf 12396716465226540220432) (lf 101166479114282) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3391789)) (node (node (lf 2214731785) (lf 1026906483659030556) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 1080989262411497568) (lf 12953460909) (lf 12953460909)) (lf 15504007331) (lf 3162479)) (node (node (lf 1269787) (lf 8043600170231632674868) (lf 1269787) (lf 1269787)) (node (lf 105565532897460) (lf 828744804203675660) (lf 105565532897460) (lf 105565532897460)) (lf 62129856897103) (lf 819749693805658123)) (node (node (lf 105563922088092) (lf 100064014630966) (lf 105563922088092) (lf 105563922088092)) (node (lf 15369543875) (lf 7674566193072293806102) (lf 15369543875) (lf 15369543875)) (lf 2105581) (lf 126452897726550))) (node (node (node (lf 1138699) (lf 8456503320) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1080983764853276748) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 108864402686022) (lf 52232641372183) (lf 52232641372183)) (lf 3391803)) (node (node (lf 7674638256168252833928) (lf 1026906485403975708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 131949852033136) (lf 12148170915) (lf 12148170915)) (lf 129757741613220) (lf 3539321)) (node (node (lf 2214830107) (lf 981883680853770292) (lf 2214830107) (lf 2214830107)) (node (lf 105565935550622) (lf 7305676342096147333132) (lf 105565935550622) (lf 105565935550622)) (lf 62129856913489) (lf 981883684142137396)) (node (node (lf 15235113123) (lf 119852807847994) (lf 15235113123) (lf 15235113123)) (node (lf 1630405) (lf 891795196571336726) (lf 1630405) (lf 1630405)) (lf 3326211) (lf 131950455947360))))) (node (node (node (node (node (lf 286725) (lf 9060728928) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 8053686330) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712325) (lf 6493974574551758274586) (lf 1712325) (lf 1712325)) (lf 3383707)) (node (node (lf 1155211) (lf 1080990361923141656) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 131948912312396) (lf 97318390292645) (lf 97318390292645)) (lf 6376087579) (lf 3375425)) (node (node (lf 5570256915) (lf 8043591158634331406380) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 8191020976244990836744) (lf 1482805) (lf 1482805)) (lf 56631493189671) (lf 3383707)) (node (node (lf 88521223397525) (lf 8412697181293080428596) (lf 88521223397525) (lf 88521223397525)) (node (lf 21475369008) (lf 999900281742016524) (lf 21475369008) (lf 21475369008)) (lf 1657386792662138928) (lf 1026919677798285323))) (node (node (node (lf 1335435) (lf 1035913683047514136) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1080990361923141690) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 891813892027105312) (lf 44535388872717) (lf 44535388872717)) (lf 3195157)) (node (node (lf 385041) (lf 8412526031313100505116) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 119854821228630) (lf 3288719399) (lf 3288719399)) (lf 1826911) (lf 3342663)) (node (node (lf 10537312403) (lf 864785694508711980) (lf 10537312403) (lf 10537312403)) (node (lf 846777897163456660) (lf 8191075019440519381000) (lf 846777897163456660) (lf 846777897163456660)) (lf 9076870067985174806694) (lf 9060483096)) (node (node (lf 6375596059) (lf 1026920777309962294) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 6051225691885624573972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 811059) (lf 100064014286859))) (node (node (node (lf 4630814725) (lf 131948912001048) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 105561572687936) (lf 12416508069) (lf 12416508069)) (node (lf 14966989007) (lf 104465954029606) (lf 14966989007) (lf 14966989007)) (lf 3309861)) (node (node (lf 1433735) (lf 8412580074508629049372) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 1080983764853325914) (lf 35737416622125) (lf 35737416622125)) (lf 53332689952801) (lf 3318163)) (node (node (lf 100065692762246) (lf 1035922479141093420) (lf 100065692762246) (lf 100065692762246)) (node (lf 135801968320663) (lf 6493920523659648335884) (lf 135801968320663) (lf 135801968320663)) (lf 130857723052202) (lf 85771235721244)) (node (node (lf 35736342732825) (lf 100062001283126) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 104465953882132) (lf 14161633475) (lf 14161633475)) (lf 8523800663) (lf 105562176995392))) (node (node (node (lf 1237127) (lf 125351037157400) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 1080969472141819968) (lf 32438613270563) (lf 32438613270563)) (node (lf 1728595) (lf 114361961480272) (lf 1728595) (lf 1728595)) (lf 3309873)) (node (node (lf 5436219409) (lf 8855419025868775440412) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 126452293746784) (lf 12953460881) (lf 12953460881)) (lf 1603338648727339076) (lf 3457393)) (node (node (lf 87421711769747) (lf 864790089602433076) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414162721943142426) (lf 6272613637970259607564) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 69826438291503) (lf 981879286095626284)) (node (node (lf 2885984291) (lf 1035927978309894198) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 855775198732140566) (lf 1630279) (lf 1630279)) (lf 210015244697710) (lf 119856096346202)))) (node (node (node (node (lf 286739) (lf 125352782102539) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 8053768250) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362498449544) (lf 828753601236353050) (lf 114362498449544) (lf 114362498449544)) (lf 3260681)) (node (node (lf 42334217805837) (lf 131949851967512) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1080989262411497548) (lf 97318390243469) (lf 97318390243469)) (lf 122060489244874) (lf 3522881)) (node (node (lf 14161191059) (lf 819749695282135084) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 6493929528659879837704) (lf 169328347742228) (lf 169328347742228)) (lf 131407143526599) (lf 3539327)) (node (node (lf 103914654638229) (lf 1026919677798645812) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421857) (lf 7453376395475658784780) (lf 106115691421857) (lf 106115691421857)) (lf 141303419363505) (lf 100064886734902))) (node (node (node (lf 1597603) (lf 94564442800152) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 8456699962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 104464342908960) (lf 5436465227) (lf 5436465227)) (lf 3227927)) (node (node (lf 647199) (lf 819740900531290140) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 8053850198) (lf 7449468967) (lf 7449468967)) (lf 69825498701855) (lf 3342667)) (node (node (lf 12147925125) (lf 1026915279751970860) (lf 12147925125) (lf 12147925125)) (node (lf 1396180759362289686) (lf 891813890416492552) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 66528037642341) (lf 125353654517784)) (node (node (lf 12819112095) (lf 8412580088802280210486) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 6125039689778361270292) (lf 1597507) (lf 1597507)) (lf 2023635) (lf 6442926087))) (node (node (node (lf 10000375941) (lf 1035933474257109016) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 1026926274868412480) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 936849888703545382) (lf 16040714443) (lf 16040714443)) (lf 3309863)) (node (node (lf 1695919) (lf 85768350040092) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 8855464095949909688410) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6913040483) (lf 3391845)) (node (node (lf 13745439023113) (lf 1026915281094344748) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7305577262904345001996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1941733) (lf 85771235885084)) (node (node (lf 53330676293657) (lf 981884780768084022) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505150531) (lf 8191246162823429537812) (lf 55530505150531) (lf 55530505150531)) (lf 7986667575) (lf 125351037075467))) (node (node (node (lf 9739988966106397196292) (lf 119853210615832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234467) (lf 125351037157452) (lf 11611234467) (lf 11611234467)) (node (lf 1728707) (lf 108864000032838) (lf 1728707) (lf 1728707)) (lf 3473717)) (node (node (lf 14026940557) (lf 1035913683048071196) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 1035953266674679908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1603338648727093284) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 981883680853688372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685058221) (lf 828753600296828940) (lf 12685058221) (lf 12685058221)) (lf 16175194319) (lf 94566456066059)) (node (node (lf 11476967587) (lf 105558217064506) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511622) (lf 891813891356016662) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 17248944320) (lf 119856096542810)))) (node (node (node (node (lf 1106053) (lf 131950456012912) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 1080983764853276730) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175256455500754599946) (lf 909828290133966874) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3244301)) (node (node (lf 95118293082253) (lf 8043555121041219354652) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 126451891093580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 999919527894007962) (lf 3227973)) (node (node (lf 12013756563) (lf 94563100737580) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 7674521149379438624776) (lf 99517816152213) (lf 99517816152213)) (lf 135805726941351) (lf 94567060045848)) (node (node (lf 846764701413228684) (lf 98964503003188) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744817) (lf 999876090070286348) (lf 141300197744817) (lf 141300197744817)) (lf 1153054011731837136) (lf 100062001020935))) (node (node (node (lf 1409359877) (lf 100060658843672) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 1026926274868248640) (lf 12282290339) (lf 12282290339)) (node (lf 5302214727) (lf 855777398694952996) (lf 5302214727) (lf 5302214727)) (lf 3490073)) (node (node (lf 1187975) (lf 981870486714007580) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 125352782102614) (lf 16040468655) (lf 16040468655)) (lf 105785658228184424664121374) (lf 3260753)) (node (node (lf 47830836387863) (lf 94566456328236) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 999903580008464392) (lf 105015777091735) (lf 105015777091735)) (lf 16040960203) (lf 9060728856)) (node (node (lf 14966579355) (lf 864791192469504054) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 7305631310497920057364) (lf 5033746499) (lf 5033746499)) (lf 1728691) (lf 125351036928011))) (node (node (node (lf 13221798021) (lf 6443073560) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 105561572769856) (lf 12416589961) (lf 12416589961)) (node (lf 1712209) (lf 855780697632538666) (lf 1712209) (lf 1712209)) (lf 3244331)) (node (node (lf 2214731789) (lf 85769960652828) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 1080983765792981082) (lf 12953460911) (lf 12953460911)) (lf 15369789603) (lf 3359079)) (node (node (lf 1261021641035644936) (lf 1080958476622889004) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416639157) (lf 666609717644263436) (lf 12416639157) (lf 12416639157)) (lf 15906676909) (lf 1080949681536499740)) (node (node (lf 106113677910173) (lf 1035927976699232310) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459221259950268420) (lf 6493974572352735019030) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 206716307161192) (lf 8053686283))) (node (node (node (lf 1188963496839159814) (lf 126450683084824) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055131685) (lf 119853210615884) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728661) (lf 122058139566174) (lf 1728661) (lf 1728661)) (lf 3424567)) (node (node (lf 11879587985) (lf 8486529180390187106332) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 125352782266468) (lf 3557187603) (lf 3557187603)) (lf 129757741858980) (lf 3449251)) (node (node (lf 1286173) (lf 1080962874132234292) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 8781397853597086302220) (lf 106115691372703) (lf 106115691372703)) (lf 16040911023) (lf 864790088797028363)) (node (node (lf 12013854883) (lf 105561169854522) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 891817189890899990) (lf 15503843527) (lf 15503843527)) (lf 3227907) (lf 126450683084807)))) (node (node (node (node (lf 1138823) (lf 774704900767711256) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 8053850170) (lf 12148056197) (lf 12148056197)) (node (lf 981897982089117834) (lf 999883786651680794) (lf 981897982089117834) (lf 981897982089117834)) (lf 3244303)) (node (node (lf 774698310208405636) (lf 810733698726395932) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 8456699980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 794701) (lf 3211591)) (node (node (lf 29139004497941) (lf 94566053527596) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571364) (lf 6493974564656153624584) (lf 846777897163571364) (lf 846777897163571364)) (lf 1108016365720846502) (lf 9328607256)) (node (node (lf 2214846491) (lf 1080962875072053300) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695649) (lf 828744804740546580) (lf 141300197695649) (lf 141300197695649)) (lf 1153054011731607728) (lf 1026920777309929483))) (node (node (node (lf 2483134469) (lf 100064014286872) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 105561572606016) (lf 15503646887) (lf 15503646887)) (node (lf 7449731143) (lf 999900283352629284) (lf 7449731143) (lf 7449731143)) (lf 3178785)) (node (node (lf 1302667) (lf 1080949679992553500) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 131949851967574) (lf 12819226791) (lf 12819226791)) (lf 122610177917086) (lf 3162463)) (node (node (lf 84023517546408279781031942) (lf 8412697176895033917484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 5903624713299868942348) (lf 100617327796375) (lf 100617327796375)) (lf 16040681643) (lf 819740903148535836)) (node (node (lf 8191210140627843104918) (lf 1035927976699068470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 828753600833699860) (lf 15235326147) (lf 15235326147)) (lf 8121147495) (lf 105562445021248))) (node (node (node (lf 188423) (lf 8053686296) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 8855473088855513284672) (lf 101166211170440) (lf 101166211170440)) (node (lf 12396716473473078771728) (lf 104465013997610) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3457325)) (node (node (lf 3288473609) (lf 1080949679992782876) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 125352379449440) (lf 16174686381) (lf 16174686381)) (lf 1859779) (lf 3285391)) (node (node (lf 50031738724379) (lf 819754094670823476) (lf 50031738724379) (lf 50031738724379)) (node (lf 172627285393450) (lf 5903651734897633214476) (lf 172627285393450) (lf 172627285393450)) (lf 62129856897071) (lf 94561892663307)) (node (node (lf 105563922088080) (lf 8855464076158700388406) (lf 105563922088080) (lf 105563922088080)) (node (lf 1876165) (lf 8191075027137100775446) (lf 1876165) (lf 1876165)) (lf 2105533) (lf 9060679766))) (node (node (node (lf 106507) (lf 1035953265466703896) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 119854821228620) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12618104422856248672278) (lf 122058542219358) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3440955)) (node (node (lf 1204243) (lf 1035913684256079900) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 5460866824533992112136) (lf 12148170899) (lf 12148170899)) (lf 1892455) (lf 3187075)) (node (node (lf 15944730714125) (lf 98962489655348) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935485086) (lf 765688909446594572) (lf 105565935485086) (lf 105565935485086)) (lf 62129856913457) (lf 98962489376775)) (node (node (lf 8338730055520019054755) (lf 6443073594) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277897) (lf 8781541974282720559126) (lf 13356277897) (lf 13356277897)) (lf 3449251) (lf 8053850119))))) (node (node (node (node (node (lf 548869) (lf 1035953267681312868) (lf 548869) (lf 548869)) (node (lf 55528357404677) (lf 8456339514) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027366537) (lf 720660609754202138) (lf 14027366537) (lf 14027366537)) (lf 3178761)) (node (node (lf 1269899) (lf 126451891093528) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 8053850188) (lf 97318390292621) (lf 97318390292621)) (lf 52232909840411) (lf 3408193)) (node (node (lf 10134659219) (lf 810742497369554988) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 666607518621007880) (lf 169328347856932) (lf 169328347856932)) (lf 61029808136231) (lf 3408255)) (node (node (lf 88521223397517) (lf 8486484157588052852788) (lf 88521223397517) (lf 88521223397517)) (node (lf 21475368992) (lf 101164465848332) (lf 21475368992) (lf 21475368992)) (lf 1657386792259289136) (lf 98965107179572))) (node (node (node (lf 1597579) (lf 1080949679992307736) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 126451891093562) (lf 1368103) (lf 1368103)) (node (lf 5436448781) (lf 999900283084193824) (lf 5436448781) (lf 5436448781)) (lf 3227925)) (node (node (lf 647185) (lf 8486313007608072929308) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 125351037239382) (lf 7449485359) (lf 7449485359)) (lf 53332690034775) (lf 3162443)) (node (node (lf 12147925139) (lf 94563771973676) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 720650714149552136) (lf 1499191) (lf 1499191)) (lf 62129454243941) (lf 6442647563)) (node (node (lf 6375596055) (lf 100063611666486) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 6272586620770541846548) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 679987) (lf 105557411708939))) (node (node (node (lf 9463472261) (lf 8456192024) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 981890278326222912) (lf 11208532105) (lf 11208532105)) (node (lf 16040730831) (lf 882806693175001126) (lf 16040730831) (lf 16040730831)) (lf 3162407)) (node (node (lf 1695879) (lf 8486367050803601473564) (lf 1695879) (lf 1695879)) (node (lf 35737416605713) (lf 119854821277786) (lf 35737416605713) (lf 35737416605713)) (lf 6510223393) (lf 3490145)) (node (node (lf 100066162565254) (lf 1080958476085887020) (lf 100066162565254) (lf 100066162565254)) (node (lf 7010591510958326464662) (lf 828743704692031500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 129757540335786) (lf 85770967367708)) (node (node (lf 53328528777241) (lf 1026920777310191670) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 936849887495585812) (lf 15235375299) (lf 15235375299)) (lf 8523800631) (lf 9060401228))) (node (node (node (lf 1368199) (lf 126450683002904) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 105561572966464) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 122058542874718) (lf 6107619411) (lf 6107619411)) (lf 3375413)) (node (node (lf 9731940489) (lf 981870488727535644) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 131949449314400) (lf 16174817457) (lf 16174817457)) (lf 1603338648727339044) (lf 3482023)) (node (node (lf 120407194837147) (lf 8043645206227906461748) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559221) (lf 855774098549407756) (lf 12953559221) (lf 12953559221)) (lf 13503521126143398363182) (lf 94564442800135)) (node (node (lf 3422855203) (lf 1080963974181027894) (lf 3422855203) (lf 3422855203)) (node (lf 56630687883331) (lf 7231871356900223533078) (lf 56630687883331) (lf 56630687883331)) (lf 210015244697694) (lf 1026940568519524359)))) (node (node (node (node (lf 548883) (lf 1080990363466727526) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 119853210615866) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 828755800259641370) (lf 1663051) (lf 1663051)) (lf 3293449)) (node (node (lf 80999653353768227677749252) (lf 8456699928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 125352379449420) (lf 130304007577741) (lf 130304007577741)) (lf 122060489244826) (lf 3547567)) (node (node (lf 10403111059) (lf 8043600165833586163756) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 828744803935240200) (lf 101716973740197) (lf 101716973740197)) (lf 131407143526567) (lf 9060483083)) (node (node (lf 103914654638221) (lf 1035926877187604532) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 891789699013197836) (lf 106115691389105) (lf 106115691389105)) (lf 132507191877809) (lf 864791188308672523))) (node (node (node (lf 7158066364012550996100) (lf 94566456066072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 105558888251456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465223) (lf 8191246169420499304480) (lf 5436465223) (lf 5436465223)) (lf 3277079)) (node (node (lf 647215) (lf 8412535038512355262492) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 8456503382) (lf 11879702699) (lf 11879702699)) (lf 69825364451415) (lf 3178833)) (node (node (lf 810733704834072708) (lf 1035922479140929580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512780695877238806) (lf 936849886690279432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1621357445551800420) (lf 126452897726488)) (node (node (lf 14966595743) (lf 8486367065097252634678) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 6272613642368306118676) (lf 4765294659) (lf 4765294659)) (lf 2023603) (lf 9060483130))) (node (node (node (lf 11074117765) (lf 1080969471201902616) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 1035933474257371200) (lf 12416589989) (lf 12416589989)) (node (lf 14966972615) (lf 999900283486847014) (lf 14966972615) (lf 14966972615)) (lf 3326247)) (node (node (lf 7600842271574581133446) (lf 1026906483658948636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 1026940570264436826) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15504023779) (lf 3424613)) (node (node (lf 18143619768329) (lf 1026915281496997932) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 7453151215494289850380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1941677) (lf 1026906486007955484)) (node (node (lf 87045020344130017658339344) (lf 8412697182392592056374) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1459208065340948484) (lf 855768601662275606) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 16577781943) (lf 126450682920971))) (node (node (node (lf 9739988966106397196292) (lf 1035947767908483096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452195) (lf 126450683002956) (lf 11745452195) (lf 11745452195)) (node (lf 1728659) (lf 1071965575314260038) (lf 1728659) (lf 1728659)) (lf 3522869)) (node (node (lf 10805715081) (lf 1080949679992864796) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1035953267077333092) (lf 1466419) (lf 1466419)) (lf 125909316706469) (lf 3375481)) (node (node (lf 981871590655615114) (lf 98962489573428) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058205) (lf 7305658327697637818380) (lf 12685058205) (lf 12685058205)) (lf 16175194287) (lf 819754091852234763)) (node (node (lf 12013838499) (lf 105559559241786) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 936849887629803542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3162371) (lf 125351037239303)))) (node (node (node (node (lf 1138821) (lf 8456699911) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 125351037239354) (lf 12148121765) (lf 12148121765)) (node (lf 13893198019) (lf 999900282681540634) (lf 13893198019) (lf 13893198019)) (lf 3326221)) (node (node (lf 95118293049477) (lf 774704904257503260) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 126452293746764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 794715) (lf 3293509)) (node (node (lf 14161240211) (lf 981879282807029804) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 8191029983444245594120) (lf 103916265447573) (lf 103916265447573)) (lf 131407143297191) (lf 98965375057944)) (node (node (lf 846763051944411276) (lf 1035926878395613236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744801) (lf 1071933684510949388) (lf 141300197744801) (lf 141300197744801)) (lf 1153054011731837104) (lf 100064618610742))) (node (node (node (lf 2483101701) (lf 100062001020952) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 1035933474257207360) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 765702103586127908) (lf 6375989323) (lf 6375989323)) (lf 3162395)) (node (node (lf 1302673) (lf 85768349892636) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 126451891093590) (lf 11745452199) (lf 11745452199)) (lf 14967062734) (lf 3342673)) (node (node (lf 47832447000599) (lf 94564443144236) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 999873891047030792) (lf 135802505339063) (lf 135802505339063)) (lf 16040960171) (lf 810733698323546119)) (node (node (lf 12819095703) (lf 981884780365316150) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 7674566191972782178324) (lf 13356277955) (lf 13356277955)) (lf 135255098540210) (lf 9060679738))) (node (node (node (lf 7231862348606289805445) (lf 125351037075480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828759099600830600) (lf 8486529200181396406336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62128917192781) (lf 792726999885283370) (lf 62128917192781) (lf 62128917192781)) (lf 3260715)) (node (node (lf 3288473613) (lf 85770363306012) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 119855224127578) (lf 16174686383) (lf 16174686383)) (lf 1892579) (lf 3424615)) (node (node (lf 1261025489527685128) (lf 94566456688684) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526455) (lf 8781316788803793485836) (lf 12953526455) (lf 12953526455)) (lf 1957999) (lf 85770967646236)) (node (node (lf 106113677893777) (lf 1080963973644025910) (lf 106113677893777) (lf 106113677893777)) (node (lf 1614019) (lf 828750302432985110) (lf 1614019) (lf 1614019)) (lf 25233924214) (lf 9060728908))) (node (node (node (lf 1122437) (lf 131948912312344) (lf 1122437) (lf 1122437)) (node (lf 26941055131661) (lf 1026940568519524428) (lf 26941055131661) (lf 26941055131661)) (node (lf 1613973) (lf 1071978769453793374) (lf 1613973) (lf 1613973)) (lf 3522871)) (node (node (lf 14027071633) (lf 8855464061865049227292) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 1080990362862747750) (lf 3959873587) (lf 3959873587)) (lf 125909249589412) (lf 3473785)) (node (node (lf 18143888236565) (lf 98964100186164) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 828755799320117260) (lf 864796144030826654) (lf 864796144030826654)) (lf 1080995317645164718) (lf 98961147199499)) (node (node (lf 15235080355) (lf 105561572507706) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 999903580947988502) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3252619) (lf 126452897726560)))) (node (node (node (node (lf 1204359) (lf 981870486713761816) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 8456503354) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921925) (lf 828753601639006240) (lf 44535388921925) (lf 44535388921925)) (lf 3260687)) (node (node (lf 774704907278172292) (lf 810733699934355484) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 1026940568519524438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 794653) (lf 3227975)) (node (node (lf 10182728842672787832836) (lf 94566456180780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846777897163571348) (lf 828750301493461000) (lf 846777897163571348) (lf 846777897163571348)) (lf 1071983720075411622) (lf 9060401176)) (node (node (lf 2214846487) (lf 100060658876470) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 7674521155976508391444) (lf 141300197630113) (lf 141300197630113)) (lf 1153054011597390000) (lf 1080963973643681803))) (node (node (node (lf 4630618117) (lf 5100748824) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 105559559422016) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 101166076461092) (lf 7449862223) (lf 7449862223)) (lf 3244321)) (node (node (lf 1433739) (lf 864776895462899740) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8456699990) (lf 16040452263) (lf 16040452263)) (lf 14966964382) (lf 3211615)) (node (node (lf 100615985488019) (lf 8486484153190006341676) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 6051198665889813790732) (lf 105015642742935) (lf 105015642742935)) (lf 15235375275) (lf 819740903416971292)) (node (node (lf 1318945) (lf 1080963973643862070) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8191102047635353419796) (lf 13624729795) (lf 13624729795)) (lf 8121147479) (lf 105562176667712))) (node (node (node (lf 319495) (lf 8456339480) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 1035933475465379904) (lf 101166882275464) (lf 101166882275464)) (node (lf 16174948559) (lf 104465954111536) (lf 16174948559) (lf 16174948559)) (lf 3522861)) (node (node (lf 5435957257) (lf 981870487116922908) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 125352782102624) (lf 106114751766673) (lf 106114751766673)) (lf 1859747) (lf 3342703)) (node (node (lf 50031738740763) (lf 98961147248692) (lf 50031738740763) (lf 50031738740763)) (node (lf 172627285393434) (lf 6051225687487578062860) (lf 172627285393434) (lf 172627285393434)) (lf 69826572574799) (lf 94567060308012)) (node (node (lf 105563922071696) (lf 1026920779055136822) (lf 105563922071696) (lf 105563922071696)) (node (lf 1613957) (lf 720658410730946582) (lf 1613957) (lf 1613957)) (lf 1941693) (lf 9060728918))) (node (node (node (lf 221195) (lf 1080989262411497496) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 119855223881804) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 12618104419007622332438) (lf 3473723)) (node (node (lf 1543675923) (lf 1080949680529866780) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 6493920521460625080328) (lf 12282388643) (lf 12282388643)) (lf 61029942616135) (lf 3219847)) (node (node (lf 18143888187405) (lf 1026919677798563892) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 855780695619272716) (lf 864796144030826654) (lf 864796144030826654)) (lf 62129856716849) (lf 98965106982964)) (node (node (lf 1351717) (lf 125351037075514) (lf 1351717) (lf 1351717)) (node (lf 1712327) (lf 936831192845123606) (lf 1712327) (lf 1712327)) (lf 3482023) (lf 9060679776))))))
set_option maxRecDepth 524288 in
private def p23195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a2341c7050da9128e34184a28d871a0c36f46b78d061ada34cc6830d311aee36286d88c8b1b1432246938dba1b0a320c6dd0c8117ce37f85f28bf71bfc34945a98dd216a2251c6bb0945004e2fd80128beb17d400945f38be6004a2f7c5ef002501b606d805b00d933e602f8cf89a1b040c02e8d0c9977022465d441d8116107204fc085013d0906033824084e302241384c978112325a0a3c065028d052603281488133021404c414580ca05120a1c065028505b6043816c82d7021c0b54171810e05c263fc06718fd026e0c5809a839f0b046a2406d839e01b2682c0651a09369626e802e8cbb1b9c32e414180ca06ac0a04657808e039c687409b810a03a404d463b835e07621fbc06907ed0ea632b863a87430ea42ee83a08d5b1a0c35646378dfa18da30fc1ab019d08b602f822c8163187c0584da384e6368602380e71a2d367e07c8d9d8886033a6cdc0f91b3311140674d9785aa033a6cac57f08b5364e34d86069abf357c0e94d91876a105234fc69f016133e61548cf89b1f03e46c54d8d8d3a1aa637f86a89b17022415780ce8c33016c05886190dfa181c038800519f50b8e17180ce9b1303d40ec4d218162348409d4d87867e0e026c2c0670562033a6c1c3270701360601980929aff037421a85f69afb10b402d83b507d535ee357845a8c47188c0584d798162186437e860700e135de02d814f0275328e2628ca29aeb182c35945f780b617da6b9c619016133ee67d822c9ae304ac23c46eb8e021bac2d44d6f80b635ba03ac05b00e935be01b806c9adb053c06d82a50c99349e02d8d129a07131422e464d80b6349c362864d045600340028d029a4f016c30786311a4d1a7e34f82309a13004c0588d090be5196636286589ad701940dc81428d2b1bb434a46a58d061a9230dc61b0161328e058845d194618626b4cd5b0711073e6a081ce9acf016c069808f00de359630586149ac711dc2064d618e0e19ee380867a9abf18b431f46578dba195a6aec6b70d06185a6adc6f30d1135661c7837899a716ec2ea467999a619e2379c6f50de5188631080b09aaf0bcc1844cd9870a336433c4d5599ca0c1a6a9c5c50956179a6a8c2f3060d353e0d983809a9b19bc34786fb190d352e337868f0df6175a6a4c5291929351e17b835e8e071c143818cec9a8b111c06745f981ce17e2679c0b7017a33ca6a1c065036e0cd40a04d3b85e634ea329c2670162342432946518dfa1942325c6ed0c95350631f860b8dda182a69fc14f039d34f602e80b11a4204f269dc30703ee0d7a69cc7050cf134de06583809a6b33942ea46638ca6198c1674ce799ce1752309c6ff0c2533de67b82ce813b021404e4d3399161b2a696c08100be07a469682671a3f192468dc6ff0ca51a7e68f864a813b03b404e464780be34b22fcc085008e02622f8c6470c9a17c42fc86070d46346a30ec61d016117de05886190c3a17c42fb86070d3e346e68d80709a631bb434f4d2f8c9a1b143514d2d83d208b2695c3b508f60fba694c0f703b9349e03680030271198e37f86629a4b022c691c441019d347668e80b08c5b1bb43164d218c5a347e376861c9a3b187c31781388ccb17e43324d1b800e0faa68cc04f1a2f021404e46298dfa18a268ac05d006e036c0a78d1380da33d60588cf50c0d344636e863a9a1f021404d4cff99fe191a686c1a30271342e37e86468c731bfc31c469b8dfa1a6a684c6ff0c35341e0d682b307260df231ec63d03a105be043816e9a0b041c0a04d03827201b4680c62919ff1bf430346258dfe189267ec5f90c9933ee32680b10bf218820b9c08702e533e60f4822a82e7043c0b942cd859a33de058866119eb1bf430c4cf3809a0262665c0b70dcb02e41c045ff8bfe1b92647c21f196119de043817286f716ec647437986f603241bc46038c0619da0fbcccb0cf107d60fa81f70b6d33c6113832a99df335c302c6050e0533b62dd85e69983330433c4ceb85e633a62eb8ce78612339637886698e0219a22fec6f30bfa338e34483848c0b181437785d699c30be418f4cdf819a12fa66ec11b0611336e2dd85d699b318143424cd78b8e179a66ac1cd070d334e3028685070d33461c3832d199f1a14338c7050ce119ae33583870bfa1a22666c70319971c143334cc985e20c22663c137065933164a1849d1259330e08b81150b6d18d607b83aa8c03180431a4cc18e0a1bba65fc5fd0cea0cb235cc7050d7132f637a866a85b30bac16c80ce99770ae413842cb8596072c1c44cb9879e004c34886fd0bdd32de2f18583196b1c0c38286e09967171c1954c9f877e327a658c359195f0d9c18e4a93820e04ba545ca8b1526149c2968a9495272a642948a9295172a3c546852b151532b616786470dfa1982655c0bb01960762654c6a10c5f1b7431741f18182031c01741ef83de07c42db4ca788a6033a35ec1af0971077e37e86bc83b7077c05b81da994b116434d8ca38dfa1aba650c2b50aed327e04584490839327610f84fa8977022c1dc8c9c896f12ec06584b6993b110420e4c9b86e2178264cc36b0bc1325e0f98270992b17542738c938de21b3638086cc992316d42d681b103660d2a647c5d5191b17943778c8b8e0a1c0a644c5bf0bad321e2e085d6990b11b4237802e99070b242c34c8185ee0d7263fc1f3056e090213ec2c904f9) (q (ReplayFast.packedGroup 6 0x200c390811d0ef51d465b18c090e7f3704112473b811602246e0873b04e6021400b8089004a08943a8820516ca30d238bc3590fda022c04487170e7e1cec6e08751040a35346a8472d9a9a355a38bc023002e0d6409782731d1e022c0428089004a021c5b087e9174a2ea45ac8b5d02961c5c6e082250e5a08145af47e986b20574401877b02ba008c00b812f04e6022c0428089004a1c846e0811d044a1fa41028bab02f22cfa5d4c27704f205fc602824f18012e960428087167609dc13c8ba9049e2e925bfc27904ea2dfa5b3c6f10cd235425b1c085010e09e413a8b6296cb2d9c13b8c3896c302245b08b6502f205f45d74b6596c202140448b4302ee2d92605c11b032d17362e68cc69007022c0438dea8fdb022c0438803092e1fb2604c0850112021c5af8c0904ee302a3f6cdeb0fd9300e16d8294974f0db4748429b8aa60a6a5b0c0850112021c5b08c0302fe2e9a706c4351c193a1e1968e870ba93a4610b829c9d1f02f401181489d1717047454cbf997e1c22746ce8706593a2e1968e898bae3a1e30186fa99a3170417b8cd09d0b0214043819483f307e40fd85b69d0712fc05b84629b1b363420a4e8181f2118a73fc05f03c617ba73ec1031a4139ee04184370d9139e607582871a2d39de2e185e49ceb03d4739c1ad019d39c607a8e6f835e033a142c2af050a39b60f682709cd70e4c1bb47038e061bba734c52d1ccf13b464985d49ccb108420f8b4a9cc716142ff86f69cc3387c6434dfd9bfa0fa272fc41d0a91382607b80e916a10cc62178e0907d90ca619485a30661397624384109cb7145c1204e5981120ae40674e5781fe040c59d45f38be61822690c05d1a41395602a802e9ca713642e785b69ca30a8c0f2827504cd393e21e84ff07d539360d8810f0291392e17c836f063d39260d982b906ed0a3e14780eb1a2d1b2e26684e68d07142c34186ca9c8f085c18e4e45821205aa721c54b0bc139062a8859e9c7f1bc466d4e3d88d611e271dc5eb05ce165a71cc367043e0c9271bc2f1065938d617c83209c670d9c18f4e318cfa32f46ab4e2f894a123a716c5df0bba1652715c5eb05ce0eaa714c2b906f9389e2f585e09c4b0f2c27247f9825211e226ac4d509a600ba3e7c46b09190b8e3e787f885a70b4c1714e238b7e38862eb8e1f9ab60e1a70ec12b0645386e26884f486c70bcc1b147cf893a1f3a70cc2db0745385e37985d686cb0bdc1b24d4f8572353a70ac05f0d4634c467e861d001208b2709c08501d2033a708c0ed1c1f01446874bcf979e068c7074bcf979e069c60d4e0f834a2fda706c3b51c170fac704cd9300e1381e0d780f71b311b9e02e847b0dce32a409e4e058072380e06e80709c03135c2a04dff80720fac6fecd9300dd050608781409bf706c4087816a9bf315ec27f85669bef04540b54df5821206a40c2816a9b8315346e0466384ea07943314df38c0e01c26f8c0511a2d37be0dd84be9b4b137c6d24ded8a1a144c2db4deb88d6124a1e0c3c3078216da6f4c36f06390e7e67f822c87330e7c1cc85e0872b0e2c1ca85e09b570e4c6d54de7894e07426b7c1e31ade33fc1154d2f9a5e08ba6f2c2f90639378e22783f69bc310c43644ddf809a345a6eec033084a01bc6b2cd650121376e0dc81489bb30e3c1bb4dd789a213ca30fc2db0bf1164e032861e8b23164c2c885e09bab0aac30e428d81d6013c1468d169ba70dc42a9829c9ba30acc0dd8d9a994f06ec653465583ca099c32a820c9b9f15dc6e6c4d70a8d372e1d783e89b9315b40674dc78d86193a0e7c1b700ca073a6e2c03302f201b26d8c4531b61370e15285010afa159a653c2c1194d370626885469a5f34bc1f64dbf8a96151a6decd4103a136ee179835c9b7310940484b8d971a140c5c944c189261302149c0b9016e0df2148c293052217826dbc2a50a0215f4656ccad045936d623d813c8c7b1b2431e4d7b8d9235ea6d9c123042200ba6d8c2c10aed36be0db81469b5b0e0c1bc4dab835a0df20f7c1ef044936a630580709b4f140c38286469b3f0ebc1f54d9185820a6622880ce852b0a642ef82949b03153c14b46638546198c1334d7f81d2345a6bbc02902220c7c1124d738c1601d26b6c19d02ee00d40364d678a9e0a6a696c0f703b10ef6346838687770ef41dd85b69a5706943644d15809e0a4c68b4d0380de34046864cfb85820dfa32ac6430ca90d3e0a78d0c8137013404d4347868e16bc1a747059a5e0faa380c05f19f51a7e02f869e8dff020c6bf45f180c217c237ec19f1a291bd606f84588ddb10c468146e981063642373c4371a551b7e03e8d668dbb01a46cf46db833e35da36cc19f1ad91b5e03e8d808dab0aa4696407180b601c2039c05b00e501be02d806e82c301fc0b0422b80be08aa049c07d0125099e040826682c701fc0b143eb80c20faa047c07d011d104e041841287d301841f443ef80c20fba1f6c06107d908be02f822e8463017c118413d80ba04f209dc05d027504e602e81388823020c208409180fa0242134c08104d1105604184148da31bd436b46758dea19d2367c6f50d9d196e380865a8beb1bb42fa46438dda190a313c6ed0c4d1b2637e8d728bdf1bf42f746a78dfa1b6a347c6fd0d4d1a36347868c8d031a3c340466f8d1e19ba32fc68f0cbd1b1e36486c68d8b1b9c36845a98e0a) (ReplayFast.packedGroup 6 0xf2c08d847891ab3d4c46a849d11e13d4e250849f150d3d460708e7c9ddf321c73086ef09863bba7a6cf4d093a127c4674f4f9e9e28cc25088c29e9f127424f88be9e9b2a0425088ea91af235c54484a111e5235e24e849f11ad3d2e56f8f49893a2a427a3cf4712de12844514f47893a127c44f4f4588d63d0e02a8f4180a611e279fc5fd0ba93cf62ab85989e7711ec5a94f398d761a8a79bc2051a9313342de8d489e6b0b9c1d14f2d8aae3cb2799c5cf06993cc61028d559aaa321a797c04f013d3cb616185989e570814794c2f1060d3c9e0ff8e969e4b11340674f23809e343a790c43f19ed3c7e16182969e3b14a45af40ed81da343a78dc2610cae0a7a78cc3bd0e1935561788d549e2f07240e288729dcf0da47734f159de6175a672cce50bb13b4e045802f025e3b4a425c84b11893c4e2558a9e9e2316ec70b4f0f86ae0d1a786c1b306f93c2e0ad83629ac336ec6b085e69e130bc41854f079ad2175a782c2dd053d3c0e2e385e49e0308f428f41f783ee36ea77fccd3198236ea77ecd5719ca334a379c52b1dea1bcc3844efb999a179277cc5590a560dea664cd550bb119ae3358cc89def14b42c24ef58b8615642f14ef38a461bc2778c4af15513bbe6458cd69af703946bd4eed9ab61752775c2df053d3ba61b181f71aa11c0e38185d69dcf0b6c14f46f38de6334a772c1a9019d3b8e10d84f49097071c4254ee187fe147a76fcd471ac217926d9c5a70611301606f8c0499df171c6774d77843a36ca5bfc1071aed1a0e293868296c314a45b0400781be001a5b2cb7f16c93a0e2228e828663037c19846e7834e1b9a6fcc43d1bf13a9601e8ea49b7303646dc4e75856639d276ec1af097d377606c8ddc9adb05446b646ed81c61bb236fc0330dbd3ade2168eb6897b06d425e40d5807603526d4c5eb1b513b6e0d58142978706dc5e14c11821e304276cc5270d95396e15f8e5a9daf154470d4e3986b238e236bc0d30dad325e15b8c969dab013c1124ed3877211e2768cecd0f693b3e28385f09d9b01fc04083629d970d843b847778f0212743bb4ec98b7e174a763c5b30a413b162688ec38a9a13d2760c0dd0be337342f84ebf8b9216fc2e28af89d7b11ac2474ebb836a391275cc4db005d3ade1d8841f0821350e02284e307a112f62258345891612f219ec10f1a8507d60458065068a0cf40fa85b7078e00ba604c1eb04811a0e26686cb0ab21a0a5b0c5bd099a2d842ea46438a0e3022106c6150c86083238dcd470e35181630285e2830306040e84eb58ad6147a759c1a71d6311ec09d4eaf85920e225fdc06900ca2fea754c19f01b63aa206ac17f01aa0242756c3cb1c793aae28182a501c238541f7800b00223152754c14f1b7a01ba753c60700dd3a9613d80929d471bdc2ec4ea1830e343a74fc5591ced3a760f487008c8f0aa43234e9b8e06334a74cc5530bc13a5e26784f49d2b127c3ab45238cd20c3228fc5230b56147a749c0c3016a0772748c59104bd2ed60a68bb49cfb078c62a4e0b834639f26ffc669060d37ae26684e49bbf08142764dcd802200147054dc58aa213ca6d4c36905c20eaa5cec06500c62e7265bc3af1bfd17ee2fd83ce9767170c2ac8cb6973b2c545ce8b0100ca018c587c14b161d2e760328b1500c62c7a58acb15029e05445ce4b15976605345eb4b03962a052c5814b17829e309a582c06500c62c5c592814b1609361e66b8d67870a3096346870c973f053c0a88b9e965b01a4032806317da2cb40a78c249a9b019c03282f90699001e30686a107d2001c0374cc78a7a14fc28d4c55854a1c022f8c5f1045930e66678386986b04540858192982306c40a14c0b83c63026156822c980b11646d486b298071a543554c0189ae15225e1c2bd1b0d2f061dc841c975f01740d3862097570f1c2db459d8916327a2ccc5990bb616725d4c1891c8913e61f1805309f12e960e68b799c3e17625b1c0650286008c0674b618de21b342724b5f8b7a174a336c5a50615168e29685a30d8a139c2d085a50baa339418545a38cda1bdc18585a30ba92d760d68e5896b3177c0ca8ddf03251fb626784f287c30bf4093832287b30f641f0802e8fd3022c0448dcc8f270b0c2c2478d810a0224601472d8e5a1e343d9439f873e01c23c6c49710061eaa396c72d0fd91246045808709211d260ce8dc48e7704dc5f8472d8e5a1cec3a488030e851d2640187458e9212643a247739916179239dc79b0b820dac0428087032e046c0958ceb0f051cb624f873b10061cb424b87488e5b200c042808706d6065c08d812b092e1cb43bd47698a8e15242a585768ea3155c2f2473f8ad6165a0aec15d0e7e200c3b284970ed11cfe16d873e8e87128424d87c88e7f0da404280891acd1c761b4808501120b8414d4717810a021c0cb415d8fda05743c683590e3a1dcc17887170e8604746a683088e2f1dcc1788085010e0dac64386f10cd2302c184415d8e2e057239dc803092e1e4a38bc35906d63a141cd83910e2e1cec042808918aa09ec5bc473b86b20dac742839b07221c5c0448c35011602241398017004a1cfa38bc2730116021400b8089004a2dfc39f8b6482bb0d64139808b002e0224012871707360e4439d8b590ea2008c00b812f010a05743f48b4904ee2f0a5acc3910046005c0978089010e30440ae8bc10fd3))) (q (ReplayFast.packedGroup 6 0x1ae402c81e700d20194294852b0a02140c3f887fb17fa11fc240901308ca119c252853902ad08a6646880482af12343f140598e96016417b87ae80b32c4c3fb8bfb07ce079c282874b04521c943ff85bf0ba61be430086f10cd21b3403286eb08ca11a45cc815700b2036c0a9811b08f210145ff40598e1e019402c8be50be600d401c830b09d21dfc3f8821f17c1055e387806900c6016422a815717ca17cc01c84e90fe20f742064be5806e39fc6f94b9980ca018c58c415781be038c0ab4b13a0221ffa3a5c7ff0e9640443fb4b0b85e61eba3a5c7970e4a1ffc2df85d30dde1ae4378866903ce030c05a806900ca018c4028b0b06aa0d5c3bf81dd0e962c4c5ec847f02a236ca3a5c7ff03ce1d2c4024b0b80d201945f6874b8a0e0dea0f3c06500ce2f8c03280670ffe1c940318b0b0b7e079c0a88bd31d260e445f241e780ce0194392806917d2018c58580c3016a2e6423b8be7075e00e40f3877f06b204ac3e081dd0e9607145e941e78e4a0194031806716161ffc38780c3016a0164744879706ae1f040ee8bd31e2a33a40e581e705ea17ce2f980709d130bc4744832ea03711ec003501985ee0caa80bc5530bd60b842cb50158b6e11d4191501387ba3712808c06900ce147c2ab837b1009403e2e78d4c8fdb15441ee87ec8d07170c3414ff78a963fda7ddc3671f753a9606b8ea49bfb041c76d4d1d80ba3472382c5070e0a190a36dc03900dd001e0a780070c5e1b6c00780031bf9391e1b68e46a01b0db42f0500b81ee3512804c1ff09d9387e70f85d4a00f0bcc802c11d19d1400e15a8e709dd7025477550018bba167a7ffc2d70ae21662269c5ad0b5e04621edc4d307b613ca586c15102962c327fec5b30b560d2a7fdc23503f93fc631c8608956f16ec55b4fc18a2a16da77dc1bb06f9389e1b58e269d7f173c290467788d611bc33b4ac7835219da552cf61154a2b1a62dcebf1f81048e1b78199032a048c7f84b1f85f2394a58acefb1aa1166e2b78fe90b352c3e61f8b8704f2316a580cb15163e2c3c5804ff984ea0e124fdc9fb141e12644fe49fb892e12744fd4ff78ad6150a7fac2751b753fce24e8a049247248424e89229fe3021c0174fef8bba06621dcc08b07713fb622284be9fd70dbc0918169032d3f0e0b48fc29fd30abc15a85429fcf0a142a14fe5855e09c26dcc03f1b713f8e0d9867687730ee40174fe181fe04ea7efc34d069206dc0a14f7f816e3dfa55bcebf156d3e1e7c3849282cb05940c981ab0231382e23d8e0a9fbb050c1a34e8d8b763a3466d4fdb8b9e3f442db4a0d943a12ac5064fd9869a3f5e08985b69fab151c2b782709fa70bec17e802e9fa30bfc180802e991b16ec64646058b7618127e4c2bf048139de7e48f7a954b12ac552487187c20c8c17d802e8bd317a473b8ad109522b8a430c86110da12bc431486b90e2129c4354fcf8ba216da086c6750e11042e085810d0b6d3f3605d80cb03b93f2e18083489f9306bc0c941f783ee3542771c4d10a9e3b8a7e3cb6719a53f1604a81949f8711cc2474fc18b7a2ae24ccc5d519a626627dfc5bb0b8227a26ffc2051bfd2ade2e18ab69f7b37c423c4fbb86b238aa7b5c2051ed53ee61028cc9999216947514fb79f620c7232fc3cb16c10a0e32f82829f6b1aa43584fb3893a25c27d3c4971f4d3ae668b819489b3136475c47038b761c0a751cea309cd3cd62f58f349e23354c78887089f470b2464184c707111b3e3678cbd061a0c1c08d85a51f4611e27d8c211043a00ba7d7c5cf047a13641f985209f5b32540ff8cb09abb357422c4f8f8a5a3e3a751c6c51d453eae072857f054e33da3b9c2e908c21662370c7730dc11a4e058869309653ea60ad81929f4f12744944fa5839a220a7d1c3cb09d52a8e25484ab15453e8624b8ad490c312a425588608cbf197c3694f9f8cd23374375468b8592320c34583849f3b0fc41e4429980d20a627cdc3c107ed3e6605d84be991b32342eb468b8bfe1a2a7cbc45309713e5608981449f27087c27b4f919afe01440cb4585859216126bfc1931afe065a7c7c2c91e7d3e361138f8b85e2170419549998b7a26627c4c50718a93e1e22584be93cb16ec2e085bd13c93e1609284789f0304ac10f8322931712744bc4981893a25d24bdc97b1316129c4c0497b895612a44bd4f5f9f023d7a7c1cd1703313e0624e849712d93a1605980bd03ba3a127bfc0bb09713df624e8a3a9353175c2e085bf13513dee0c9819701d207724dbc49d092e26da7bcc2c907093dde24c8ac49eeb0f240174a9d893a2a7254cc49d1531333666683089ee7075c1d34cdd88ca169c66e4d679ace17927b8c11b061219bc37d8c889cc7398c6694f6f8ab214ac2c14f6d84ea161266eccdd08f124ee49d8499125527364e6849913713dae2dd8dfe99cb33941864dff99a6325437885a51bfd3da602680989e2712a47894f67893a125c53b466b823a07143354a879ece126424b8a869ecf2b1c24e8a7c9ecb092c28f4f638b9e136c2db4f61895e12a455648e791ce2b1c24d88f091cf125c24f88e69ebf25bc24c89829ebb262c24b899495132a2424b8a7f893a29fa4e1c49d13852a2654484991591291e7ae8a330932291a7aec497093a28c27adca8109322b027acc4af154d3d5e24e88ec9eab175c0ff8ef291f323e42508a8e9ea7) (q (ReplayFast.packedGroup 6 0x20ae0248a92905311241df83f68ebf38541f5873b8016004438041c78e76295442881c711911cee39d88f3038a21ea39dc1cd039220a235fc5511c7513ee2a6873a89eb041c0a244cf926613ec498852d0a5624b449784cf0ebe13dc0ff84f489f724ac27d8933124e20ac4908c890df61a3466a44f59266249c27a89030b7e3c5408d847908d61afa27dc4f5120624cc3af892711e224b42a884fb03fe32243788669177d23c617384f5120624cc41589270a5224bc64486f10cd223c44868357047a09640ff8bbf9aa22452478c927026e13d448182f11d1624ca3b0c2bf18111d7e499875f125e14a41ee892c8ebf249c49984f512061d7c48682f1105604dc745475f8d7e0f5c1ef87610ebe3f442e7846b177d230e216845a8d7f1afc494405580aa089227ac933118613d448688f1125a14b44988bcd124224d4777892a979b1d7c3b0836705ce3eec1ac8f35035a2f342b88380979b1dcc2cc845f019e0af45ccc51f0802097a478c21f11e113d649984f51187230c49744f586aa0be43af87610b9e08f41a4834d036e13d4496852d12623ebc5cc8fb102262efe26b85b6973332c45cc44f5843e133c18e85df09e92e6612c82d706f9230e294852b125a24c410f8ed6914704ac72546bf892e24aa259c4b302c618e435f452581de0762214c5250a9a230c292842911d6152c45188ee91e3133c76148a391e214b4451854f112d228e4788cd30de219ec2dd8dff114632c440285b5116e22b46a38e9b02b612142528b988853230c0ff854d11d623c42dd854b11de39a4296854f112e23346ff88a306b2087404f8429170d2ee611e85cf1743135c28e4b99891e237a593c2631b752c4e2b68542960b0dd41d0480586ce2012292c8b70a4a23ac58286f10cd2386c0ff821f16251d361b3821f1009149646188f10b762c143778c8b0a4a1d342f24b17883612323a6c8f10b762c9c5cc88ef112e37fc451874d160a1bc433d85570ab223b426b8543116e098c1ae474d8b4a0bbc7d6452591862e644778b2711e216ec58286ef0ce2322c378867b0cd21d3402c836905b62c5c773829704c609b445b837b1d3e36ec2ab88ed1146135c70083591c8e379419282ef0b5e0bf4456804d065600bc11383bf0a492e6e11e8258962f07fc10b8b1697330b9c2f588f10b762c143778c8b0ea2165a593c8f1164e23ac294852d11da23bc39fc5eb05ce1cfa593cb050de219a470d81ff043e2c5a592c66f1aa12c5e45b8b139aa2228a585ce9f1a663b62582ccdb11e1204e1a98ce0900b0d4c6f247ff80aa0ee23fdc48718191fde1528ec08fe3171c65f8cd68fc706a404380f71a451f660728d948faf016c6bc47c7806a04040bb80db02c63fc403747c581e6018c0dd8d988f8310d41da83e883f709c40fd85408f6f0e5c1c685e08f0f069c6da474b82a2053c5cd473b89a2150a1f3c5bf19d50c2e1b5873c83cf0f9c0f380591e220c2a392c06900ce147a2f1c69507a10f9e392805886a31efc377430b8e9601620f3c7dd0f0e1ccc0f380590e7620620f3c7b70e66031c06184bf0616016403281e70f421f041a883e706ae2fc21f3c063029a0d5c59843518f8620642e2806900ce01945e68bbf07ce0e442f183508f87019458287c31772053c5d047c3829a05445ee47c180b2030c05a806503ba1f0c58281cd177205345ee47b78236016440c87870f6e355c33387bf9916354a2f1c06900ce16cc3db8d570cce322c2f185570a0e1494408473b8f0e0bc409b85c5197e354a1f3c06507ce1cec3d043e78f0e20640338065069a0bbc6668d52866f127c02c430b86160f9c3df80c7018612fc3e18059016a1ccc0ee81cd184e0d6c19b8c2a8f7f0f9c0f3805887cf0c2c3e087bf06161f041f3805909561f123e0c05907ce130c3ddc5b91c411e2624e87ba8e232fc458b8b3087cf1c0c3ef830b016a030c0ee80590b72031c034806700ca018c3e085cf10261f1425f87890e221cd40e68bdd184230bc5928f070262140c1f3814d01ba2f9467247c1861602d406181dd00b2031c1ad87c5097e1cd40e68c268e0b10f40f187048e7b17ac721430b80b21c9439e870306151ebe1028ed88f2f0bc4802477f85e60d7a39ec0590e7a1d2e24e87c68e7b01642558725893a1f5a387c49f0e790c2e18587868b53350403745058a0a2052234c15b1a8d0c2e18583570f421ccc17884688a0b115c3e944698fba1e8409b80590b7201a4033881903ce174428f8557197e178a185c7dd00b2031c06280c300ca0c2c40a84bf1032079c5f88733026e1e842e788110aee156463b430b80ce018c173825e83cf206425587dc82af0dbc19140598fb2016418587f703ce1dfc0ab85cf06aa35320f3c30b0fee079c3cb80590ffe16fc03480671d7e11a439283570f82175c58586fb19d21a340a5838686170164185815782ae1e5a185c0590ffe16fc033806306160d5c1aa87250f821dfc64486fb0d1a0e141c382c302963d5412d44e9829a052c593447f83fe3392185c7ff0b7e019c031825f05860c2c3e0847f0ff614ac79f447f88d2019c031825d03fe1ffc8098d490fe111a6033806508cb16cc2d5834c8617019c031825f0ffe0b9c4028ef90ff508a633482f319ba16a20f3c05902af04dc392405980ce01a402c87f70a3e155c11487fe80b31ffc2df85d70dde) (ReplayFast.packedGroup 6 0x3cec5a64d6f83e62d0c0f58b3f005a00940109035169a11ec5a98453194e06ec6b78edd1caa03ea81ac45107ed40b607a8592a05310b41d884129faf2d2c1d790289e73092c8168b44980f301c6d3c24d168d301e6038d9188062d326bdc5811185301e5a08b550a0610245a583af1b4e2d4c21d83eb0d4633f43238b431af62d1c5a4825304aa06b459f8c07168935ee5aa840b08062d4481a8b4c98ab3ce42984c07857602240778063180e2d4482080ce8dfb1f242818501169a36445ab44898912188a328c08103d2315219fc57f1af50cc60408517169a01845aa80d1017602dc05c80b306622bf407980ef208e2d4459e8b45085e16041518275208a33da198c0d1006e01c43038651066239445a2433181f22d44198842f08662d3428b8b56866303d459e80f916a2034405d80b7006e13f40409053169a0cc437e82ab16922d5c2878515067e416459c433f867e05240888fd68dfb016c37e86c91672067459d8b49067e3932829c0f916a200dc81b84fd03fe181c3078d0b0d76414c5a0851716ae2d542bd852f07f63a22829c1e5055208b267fccff00e135be07c8b5120a603440788afd01ea2cf46b78b41017602e482d8b4d20aa09045a4833b06823e6a82dc0f5167a03c457e80f916a2034405d80b7000e416623d9057897e2d4a82ac02d01760fda829c42d085e41465a78829169935be0a782a91ade0c9c827cb47209b35645a44141834e06940d08b391676050459e4ca38862328a825c3ff16a137666ec8b46a093159c59f504780c603c40674df9885e10c45a68df916a5363e15282a9168a363c5a14e55888e12fa1ddc3bb1ca90ce65a383391671369e03180ef081206bc5a5840308162d345a883af085e2d543e4903508a6033c15082bb057e2d0c6d38b40a08b066c0cf819d16722cec821c10f028541060f182a5085e0394229844d16a62d3c0419041167a068481f8c54a083020c217806120821a8c6988cfd0c3a08ac0d381a5064e2ce40a08b3aa0830ed41f5903f8a062d5281ec0ef1c122bf481dc037206d40e601b8e0c9e77329c79d47c588761f145a9503781be01c2813d02707d540d62048b4b075e2d5c353857b168a09448145033968a40c612a8b46a05f03942c0845ca05b1a9c5aa502b86722d1a814c4ff1d12393c813cf390a5d40961998b469d3b020474e50238022190a810c0e5055a2fea3e2c435085e2d3c5a8808b0f89371e2be8501054a407c0048dc6a03f0a9402f870119ee07840f4827319762d0a660c501073e33022b3c253168d0cf65a886a7169a327c19e8b4889131b0c2b3433d96a21a9c5a683bf00d2066c3e4833d1676068c0d28b3916a612244148143028e006426b8fda867b122c5a981a716720cf45a3461996a213f4152839f0f9201ac1618619085e10cc2188b4d16ae2d4c0348df901f6329c5a4439f800200241cf5005810610b430c4df9889e3b726e3c5671b8e08b2353c57f054e03942178df90d4e1abc8025011968a0a9c0728bfb1682404480ec245168d40465a2857f085e039459f803700e2184435b90058fb2127422e50038336051a718ce310efd29de24d8a768bd317942dd85e89fef23ec24d8ace9c43154c16e8e209fe330241304fbb96c221d27d6cc8713bd34fe06d8d3e9bcf03843314d11875e393a461c41f118533061568618974f068c3178d110c8204ec6f38162974315ac5d0400f801e0fa23f2c95d122208144e947cb8a963fa42b785968ef31a341c24745847a097a3a1cc87024733046404027810a02245d3401d803a02140138017004a200c3a1877902461d123e4c8030fca1f2c24b87c88fcb126424e87e48ef31dec24c87789ba702140448dd29eab0dbc09587169e3f04ac0ec4f079e32335a767c5dd1d093b1e2a787e89b2700cc6c98bf09803022c0448c009d8716bc2d9851a85370214044829a9d83308c0a78bea9d7f16cc27b4ebb8b5e3b1a744cb3f09c62d2a73fc0bf017a0df23b4c0c1017e022c04487689c330da470c415d86ae05726e7cdcf0a892c362498b0d091922d673f8a0f093e22d273fc49b092e22da474c8e9093e2b22723c49d094222da6e0c08901163702710c36d042e0a5a649cc931db1221629488848d7b122c35e422f83c608ba70fc5c11a6a3ca270dc5a5060d10a621488f29bff364c0394df38d361a4236dc0df0db537962108c049b6b170470f48fd91fa149c47f486b88c2167a430c86110d621ea6d9c54f1b33135c2a14d9586b23cd26bccc81070a098c78f4095812a0a7a6afc10b005d35061a4834d036e3f640a14d2389263aec2464cdd825612844104cd588a6400a666c35b04b132fe229844b1c0132c606e80e101ca2c8a601c3b10826300c1e84c7789ae3fda617c3551bc92ece2938bb2984315ac7004c0781120aec8054bff9616223a5fec2a50ebf140c3af4bfb887a3b3a5f8c0d300e12fb666c8c8097370d5c5cd420d82fe05f4603403d807a09ec1068ea4811f00cc0474be9893222525f3c10302752f96081816284df15d4137854297c30dac0ca4bdd83f209c25d1c14f17452f360fc8cba977f00cc0374b0d836a05aa57fc1b9028d1d2e3a58b0d15fd2a4e5ce8712925b067c4938d5f0271249e0a58b4691db020415182750599231e34c8616904b23b441281cd118d248607781ab03b923c67bd81ab0325)))) (q (q (ReplayFast.packedGroup 6 0xfb6011801f000e070c0678439167a38240af8b57205a2d142bf843301a22d241f68b41021e2cec03f840f203d10e60af8b570046007c00381c3019e10e421f843316a62d442308e82881f103c5a68269169e13f44144439821e2cec0ce83ed1682057c5ab8ca907da2d040878b3b00fe0b7c011801f000e070c06780d10d5a2d22207c15f16ae008c00f80070386033c0688b4907da2d040878b3b00fe0b7c283843d081e2cf40ce86ac881f03446038bfb15f909a61348b4d02be2d5c21c840f0046007c00381c3019e03445a483ed1682043c59d811305be00ac1fb84fd0dd213045a9426982be2d5c1f68b410a0e21ba0afc023003e001c0e180cf01a22d241f68b4100be043c59d807f0226044416f802b11c62d3c6c184951b1e16dc29d838116860c9c0f48cf90c92192c68d86a90c3a09a40af84ac892b001c24a8b489b07001c08881131692238c5a784fd1bda21bc5a648e38a7212542db486f8046007c00381c3019e03445a483ed1682043c59d82df086a21bc0ce8b3d180e17c457e486f80fe1a7c1938dae8dd301fc0d286ad9b061a7a256c4d7082a40d41da8b4c892b0d0c1c041c3895a2d241f6810f0226001c09d8d4516a21114220849503862bf406e80db168a2cf41c98d2883872cec09d8b5108822d3c2228b53090e110c5ab8c070322147c6038b3d168204ec5a88443169a141c47181c310dd12b65a484ad168e0cd480144ad88560fb45a0805f021e2cec03f82df0c4218743118cfd1a621ab43748b57095a11245a685072046367621583ea895b043c59d807f05be10ac1f68b4100be188c35686e9169e2d5c215807f05be017c31186ad0c3a34c4256848716a6113c5a68507076a0faa256c42b082a0ed41d884ad16991ba6215845108a611345a68b53169e121c3744d8f9b1a2d4c21d90351699363600384be9a8b007c011800701a204ec067844716a132a62808b548bef10f421c905087db40ac1f6451995fa17dc288c4ff16a90fb60898111005209041f68b4d0a1f144428c85b687db044c088802904820e3c5ab84fd021e2cec16f83e507da369c57e8ca90a1e06945a9844b088a2d3c5a88d45202132a621e813b16a211042228b4f16a60ed42438d8d07d5143e1c78da715fa2d5c21e84fd00fe17da1f6c113022200a4120838f16ae007c0118007019e0fb457e8f3901e62d421f6c023003e001c06780d1022604440148241071e2d5c21e84fd021e2cec03f82df0bee008c00f8007019e06940ce8b53167a3824738901085bf00a415082df0a1e2d5c6c7824107da2ce40888113071d0fb601182a1003e001c2878b5700520b7c6c782410ae6033c27e8ca9169a02bc07e8d9d1b5601e457e8dc3026e053c1f68b47167a1a941228611207a2cfa6e1c0071d66415a6d5c0070f0e415a6cec2a1000e143c5ab802905be363c120857309fa32a45a680af0c661a9469390569b232d4470480f3167a2bf40a780749b1f3cec16f4d45969a090412184fd1eca2cfc81c8afc99530b7c651850f16ad328e01585172069143e28782de925b007c01180f31b39143e153860e827b04f465487c0871f143c7e042df96820a945a2800700460a841c78b49003e033c1548b43005232ec16f8e28871f007c5a08ca316a20aa45a182a5168a2d241568b57014a0a8407e800708a62d4c1c08dab06fa0c9c1808b3d07060e3c29d84c51fb20d0c4968b3899470ab45ab8007088e363a361d003066a2d22327c1a11945009628082ad045a193c35b86c300493406219843d08722d445a68b4f01161b725d3c2b51a89001e5d38afd000e36425d3cdc3167a34045a8813b1d122d4c5a481b70366411459c8b3b1cae01d4306817b174d04ee06f80e3027514be22c86b103371aa420940218102020c5a1853d169d001e297800708f6396a003cd0116a2370c59e80e3085e00845a0805f03362d240d98b3b00fe3ac4003861d1a620fb2003c02116820a945a28d0116a2370c59e842f01c6001c7054eb1804240fc5a04e0ba0622bf2680cd0108162bf2680cd0101b6382a680c3ff169a2d248228eb11a0201d2822c1ad036e2cf40a78b38a0830a145a14cc1855a3302802c4d70a7a147272dce8916a500867058d030042053c297cb39036e2d221a7c0e101ba04ee59e8c0715f900865a3824d16924014314834f033606dc0d98eb11672395c5a6852f02762d5c0108e5a9d63066c0db81b303762ce472b8eb116a540163038d030c1e037403a434fa03a2cfc3078da715fa00dc19380dd00de181c3148b49035a06dc0d98b3d069e2ce279dd02516913a260dd8b489c172cf46e1c1ad169135be21e843320962d32693c47b07d914be5a481ad167a14bc0a78d039b4e2bf2307c6fd168914be6d381bb16a610fc0d98b3b00fe066c57e80db0c1e14bc5aa434f869e2cea37ec249168d183e70586fd169914be06580b70192030c57e80a505560a9c5a18b49168a07cc5ae81b7036606ec59e8b391676395c5a9814f04862cfc01b806f1a06181c30783270c521aec1208eb309fa2d341fd8e890a5e0ffc2bd8b508dfb01fc6938569807212b61fd8b4a866301a43e480cf1cb20a8415e82b316862d045a281e90dfa08b432786c31b850096156842b089e110c224856916a62d445a780df200a12b422e402183e62d0c0f58b3f004a00846b785170662) (q (ReplayFast.packedGroup 6 0x8c0038b511c0e111459e80cf033e12e42458b4f01061b243038d90822b007c011800701a204ec067844516a1002e0af8b4100160d3c307400b81622cec5a4800b064e00a40af8b41057a09046a78b43010213f402f8b39034e03ec5a6805d05be188c3528d268017057c5a08b49057a017c59c81a701f62d3423d80b11676045c08a82df01fa00a43c386330d4a04e469e80810106002c5a18b4f07de13f4120853f068216da09cc0fb169a35145ab85110271057e0af8b4501f62d3412a8b570a0e103c003822b02720c9c19e422b81f62d3412a8b570a0e017c59c81a708f60b7c115425582be2d1402f8b39034e03ec5a6847b05be03f400382b51a8a008469e8255064e2cf47358b4884ab057c5a282b51a8a017c59c81a701f62d3423d82df01fa34840a7892704aa2bf20afc05f1672069c07d8b4d08f6057c57e8c07167a3aac5aa42538a0e08aa0afc34f00be2ce40d380fb169a11ec16f822b0a0e2d5c010805f16720b7c0d38b4701f62d3423d80fd000e348469e814f064e057c59e422b9c2a1cec1f740b1816208ac5ab805f1672068c03f80fb169a0b7c07e801f0046001c15a8d4504a6033c82380f501f22bf459e8b51029e10bc5a38d1d064e4132129c22b16ae017c59c81a300fe03ec5a6805d05be10ac22684530c462d3c5a986a5076a11ec1f440b181622d241938253098102c65a2825301622d0407d8b4d00be2ce400f8023000e2d2424a842b085e1f140678e0915fa1b6459e4495968a0d3c1158b5700be2ce40d1807f01f62d3416f80fd000e34f423d8b530667114c25f4253892a08ae0588b4100be2ce40d180fb169a0b7c283843d04560ccc5a4422b800e08ac129834f168a0cf66ec8b4884a703ec5a6843d01622d04283805f1672068c03f805d05be18843118cfd0d4a094c2868b45067a190c57e8011000a0fbc09b8d128a1b017c59c80b116822d1c07d8b4d087a068c16f807f00ba188467e8507049e302c59f425381f62d3421e805f1672068c16f807f01622d04283869e845703ec5a6843d01622d04283805f1672068c03f82df064e1a7c09cc0fb169a017c59c80fd003e008c00380d10276033c5a8844508822d4c3738b4e816303ec5a6805f167203f400f80230052001c09c80b101a204ec1a78b51168a0ac46c28ba71b3609042208b5716a60c9c5a78b5509fe1b9a058c15b027208ac02f8b39034601fc07d8b4d05be02c45ab8b47049a1462058c07f00be2ce40d182df00ba056c09c822b016218bc07d8b4d01fa00a415f8241064e1e1c5a984531b5508ae07d8b4d00be007c0118029000e10ac21e843b16ae2d4c15f8241019e0c0408c84731efd04e60ad805f01f604e41298b5102b62d2415e822b00be2ce407d8b4d01fa007c0118007088e402c0678b3d1b2203cc3038afd0c52053c6e14253847a1bf45a2815b16920af4115805f1672068c03f80fb169a017416f842f0c4219945aa85811b5a0b42115c0fb00be351409cc4d31d86146c2d8811881f72d2411580fb168208ec28640fb84a62bf411584fd02720c9c02f8b3901f62d245a380a3033e068c0998b3d16760e447248b430c8e342c303807481f70b7c07d822b09fa2d24199850d82720c9c260c00707010cce15982b9168a2d0c1a78e9c84a72d241988007045603ec02f8b39180e2cf40cf8333125a2d4409d84fd168e09541298b45167e2d5473e8dc700fe2d5c59d85130a1a330a199c4fd056608ec15c8b4516822d0c1a786508663369c5a040fb81f6100c57e40fb82720c9c02f8b39000e03ec0a78d6f168e0ccc59e415f86622d2207dc0fb014e01d207dc06b085604e419386071a160ffc5a88df902be2d042608b49168e356407d44c1845613f400f80070c8e2d2472c8b42873f007c0118dd1169108ae015822b07ed0cce5a48b5706630e4467d422b82720c9c02f8b3900520334215844f088611441208b5316a22d5c5a081a70276100c1988afc8273017c59c805d05be04e4215844f0892110c2288b53169e2d445ab81a7010604ec31186b707f62d2c5aa857b118504e609c862f0c1a100c57e822b16820ccc5a283fb1c0a2d2a0afc43302bd0cce00384c1056234040af422b88062bf409c862f0c1a18c467e82df066608ac5a280a7098108ae16f822b00e10cce701822b800a08aa09cc05f167204e40d38d8d16a5070e0e18b5682732d2402f8b3905be03f4015801f004604e420183f715fa13f40a783fb07fe2cf45a38b4b16a22d5473a8039027637e45a2839f0b022d043eb8517066616643cf439f873e1a7a260c40f00be2ce416f80fd003e008c00380cf208e034407a8afd167a053c0cf81391a3a18bc000860d00dd12b637e8b4082bf328c5ab405f82be017c24acb5708730b045a4405f82be017c5a2840f85662d2202fc15f00be2d041f6c2bd16910cf61a785071cfa4122198ccc116a9017e16f800700be10cc21e85f716a22d3427e83f908022d2c57e8e050c0e342c1188327028d017e02f834f0662057c0878b3b00fe0b7c3108cfd1692033405c82b9168607a4321826916990cc60af80cd0172043c59d82df003e008c05180ad034a06745a98b3d1692329c60382bd16ae2bf45a0826917f62d32134c00703870cc45aa415f803e008c00381c3019e057c5ab8269169e10e459e80f7205a2d141f6833d16a9) (ReplayFast.packedGroup 6 0x1bec36686690cf61a340e98ae91e6214b44a584ed06e207fc2a785e10bda0b6c14b8263143e0d8c0ad848f0326124c0f5c44b1db9074e798894b06e2154c2f08f290bd607fc52a8d79143d070e1788f71155d057e111812d0645052674a80588283155410d8e96827b0b04739413b81c20ae208bc36b074d03ee07d8c5704f230ea07dc27b04ee30da056c2b50b1e0bb2018c0e31bc100961b38812801715dc2268546800f036c80d400396920acc57e800b1672000c5a3814f167a0e4400340039692002c59c800301a20acc57e80310706009430680ad0c822cf40cf8d3f093e074a056c391168d00c65a48007800602e4003837c804b000c06882b300ea2bf2002c1eb0775000e0028b4d00060094227803116a500960028b4d0006002c59c8b49015a001c0d18b3b010e01a40d38b53194e070a001c117168600145a68069000e000c72c8b4880070acc57e805b004a0d3c0018b41054a00145a68449169e113c5a98e7b0cc203ec5a8845116ae15fc1688383022e2d0c0038e291691045e056802500062d0415282b315fa0d3c02d80810c3a0acc57e80fb16a2182c08a8b4b000a0fec5a64115807240da07dc0fb000a2d340348443000e1f2416f40fb96ae2d240028b4d088609a4056c005169a412c1598afd015a00145a6802500062d042168b4f022e20a2005c00b000e050a002c00b000e03ec0568143000903ee1598afd004a0d3c0018b41054a03ea010c4451db9001608a8b51004a000c5a082a505662bf41a78b39168e001427e813b16ae1f242f8843b16a600845a48ca707223a4a09dc02500062d0459c811516a20a941a78007087a094c23d8fed16a5001659c802500062d0415282b315fa0d3c02d813b16ae141c21e825305c61c0434f86c9000a04dc753413b822a2d44012800316820a941598afd16aa140c37f8b4f0a7a2d0c3238d0b0c0e38142028b4a822b00940018b41054a0acc57e834f085e03ee81f85f08007000c15b8b43057e2d5c012834f16aa15f480e8663167d000e033800700062d446928b4f022a03ec5a6411580062d4403380070886045207dc00316a2019c00380fb16a6111408ac7c9019d03ee0018b5100ce2d5401282b315fa001c3e480cf088e2d5c27f82a70dfe00c608a8b468007019c01282c305662bf40038b550f92033c018822b169a1a9c5ab814108a611341208b53169e0c9c0af833908f604f43e080030d4a184481b403185662bf45aa8025069e002c003813b169a145c227844916ae2d4c5a7823d046e052407d803082770094353857316ad045636180fb834e2ce2012cb45004a2d5201bc6070d1e104a012c4ad004a1f2400385010a062d5c5a682b505310096827802505662bf40338b4101f60c9c01b8b3f049e2d1a01bc22f006e33fa012c4ad02762d5c1598afd000e0ab40128d8b168604543238d0b0c0e0b345a6843d0be10b361598afd0ad201c2012c2ad0f920acc57e8007019a10ac16685f1169a1b745a8857b004a07a45a1828503c62cfa166c2b3022904ee3e482b315fa001c02f82b516a2033c09d8451089a2d345a78d7d0d4633f47068037167e090c5a0864720810ae6153861c856740cc2b3833316ae1f2403182b316a203cc00382cd0886033c59f833116aa0d3c0f18db704ea2d0c15c8b4886671f2403182b316a203cc00382cd08860b7a166c2b316a203cc3e48063000e0b345ab844705bf10e406742cd969a0acc5a88b550afa159c2038fd685670cc400580070566050c59c42b3854a0d3c5aa8c07167a067c2018b4d085e1d7a12ac42f1b3d05065ab844d169e114c5a9808300c204ec21581eb03e62cfc5a182a30282188432c8e508283057c0a0422b968a16041a7822b03d607cc59f8663168508ae2248b4f089e2d4c2288b57069e002c120815f0062340a0afc1a7067100c602d8083054e10ac19f87d71cca00c41db81f0822f11541a78618822b2bf407dc0db167a0d3c5a2813b16a2001c5a3839b1a5102c60d08e7a80bf03e45d34021967a2bf40a780a7015a02bc02f806700422d045a28b4716923564193864c80bf1f24003805f056a366a010c439000e019c0108b4080bf2d145a48b3d15fa017c5a08007087240941c0405f8872001c010c6d9064e0e045a4400b805603ec5a680b11676002c215843b086a2d4c08b8b4e8017002c5a9802102760d3c5a8839f1689008607d8b4d00be2ce408a8b4100162d4c00f80230042067c59e8b49180e057c57e8b570456381c5a89021168a39c41c98fcc8457033476e4021822a2d0407d8b4d1692008415982b905822d145a18b57010207a47c4402184aa04545a08021064e2d2407d8b4d207e04545a080b11676017c59c805d05be00a474e87011686078c65d8e49167e0a141398383059a2d12010c0fb169a04545a0822b16ae008481f82df022a1a7c5a0422b845604545a080fb169a0b7c283869f04ab002c5a980b11676007c011800701062d3c225848b1efe033a115c00b16a602c459d8007019a08ac0418345169d08ae08a8b4100be2ce402e82df0c3a192c1158b57057633e45a1422b81f62d3416f8507046104561f6800b16a6001c08a833316ad045608a822b15fa03ec5a686fd202108ae07d8f391699057e2298edc8273112c35e41178916107208ac00b16a604540588b3b00be2ce402e82df003e))) (q (ReplayFast.packedGroup 6 0x2d9e095836f16af11e42da831e96ab0f7437f4b53899a149c27247898f1201625a8c1d71f892d3e2df85c10f212d36435852d1e990aee2a0854705762f7259ec4a11171007e015801f15aa35dc617400798ea31b421d8c6d185231cc5f9800716652c7e1d38da09307021c772497b92f62cf44c14473884a00fc1d782551be60f4222ac087192211cc22a47c58b7e1f122bfcc8508f111ce2db847188e611c401743c5878a2c7a22ec4330afe1172214c49d094210a25a5c1e90552099a5a4c54f09be09b42a14b4798fe150a435c86b11a6127c5424b4588e604625a1c0e51af52d0603f8d2a967f034c5fd4b3d932a12bc4be4b3b9eb22b7a59cc0630092357a57dcaf915f6149c57a4b2f806a036c0a8806e95fb0204151861c95af020403e8b7a95ab0d547254ac58b6a11b42378fb104552abe0ff8d50954309b426f8ffa946308d412e45898b120e1a4e5c6791a8d271624f89c492ab126c4aa49c5892e1274465481f892e207a4aac499119924b645b811d1081249e226841c852b021414a48ff870e356c66948e384c636ca460c8e31182126445f48e38936128451848c78aea3802461c20f043200ba459cb61142d21c672389fc90df391c4fe849f11650ce619c888a90d7127425088ee906f2eec2748bde904f319462f857f18d5204e5e28c2302962faa3f2c877109e072441347d982ee0e1a3e3c1b31bed1f162e085bb13951e7e5528ad68c8703dc321479b839a19b21ddc21f0775134e0ce84d28f3306ec72a47938876349a3c3c36b1ee51dce21987d88ebf0dac775448b8bd6122a3a8c42f1b95057e1b6815e815b03e405644db835634a2137c4db04dd1cee0698bbe8e0300cc5f846ff8a9a375a37ec54b184105ce0d881728dd7152c7ea46e988663eaa373c01916fd166e2a5859a8dc316ec62d46dd85fe3d8a36ccff104bd1b0e0748e0e8d7b03a475046ad83462f9a047c277011d1a9e0f68cba8d3f04a409284d88cdb0e1c6ad8cda8ccb0de463446538aa6326a328c675065519361b582e503ae0eaa175c5eb05d6154443542b3835e0aca325c2f70b9919262e28385184a179a323c11b1f5104c609a81311a11190e223813c8c63406436a8c808c470714711421b86d217ac10d42298b7a2d841e58f1d0de208a437746219d822caa30cc1a11d35183e2a38541057615da2fbc6e10b0517c604086528b43307c5f1814f1651163e15e82408b1b129475e4589999e0caa2b4c2f70dd5159e74d84c316f11556217845a8a7f00fc1e788c70121111610284448a4b081436686691c36139a28cc4cb0b421d442a143bd99b61c0c37d84c30779145e102851396ce336a16cc2d90bd6045a288cda51b7d143609484771ee913de0cf81d089d716342c485e089a705443e344c1887611ec1f744b188821072256c4371cb906560ca804d03251256029804f032d122e1b48e9888ab04240b640ed809a03b2228caa515d50a0e14184e6888b1b34334866d09cd10f62a982191e0910e60e28db48827152c6108c77193e331a170c5eb0aa60b842cf440f8ade37221f6c36d10e10eee75f8c8e87730d9c402805310250ede0e28b78874f0dc40c9439f86da085c617439b91be128453a43918056006c097434f92aa252422b8932867f022c03382bf1e490cf6045844b1cdd03ee07d8b8116d209d45be433991fe04744cd43338bb6177c1d1433197de2f1c0a68b2e85bf129c55e42d1954212ac56142cd958a2a8c56a42b98352149215bc879093a2172159ccab097d0a962d685b50695086e17083a2800b019c00241c385523a720abc21b038616e40ab8a0905ee0a9408d812b19d625f2152c5b90b5a11e41fd8cdb191a1bbc2ab867119e2147a115c36f1c39055e10d81c30b5a08ac420813719121bc436682a507960f7450b815709d61694746415783fe16b42dc81c3043608ac420813719120a9437786710b5e11dc71b815712c50a9623c812b12c60bc4746422b8436070c134822b10c21c0a115c5ad0386086c66d86f10cf608aa14cc0e119ed09a617b822f826e3a32115cd4702b638bc381421b8386173c10d8cd30de21b3411589d3045e24447dc895d06de16bc2d6812b08f20c8c1e59008845f173c4e285ad045e0f2c134422f8b9e27142d6822b13a6070c10d8cd30dee17fc378867b0d9a08bc134c479023604ac4ae83e7134508be2a78c9b06e2173c1ef83d709ca169427681ff045e17ac4eb827b04d2268a13dc54f1b660a5c2ab879284d30dc43cd80590b5e16b4131826d005e11dc0b283e1028e257478584d2845f173c2f68c7704c60d744d1422b8b9e16e42d585ad0455086e2e785b90b5616b410d89d304570f7423c84f7023604ac0ff8f1512b9086e2e789c50b5a138464486f10cd208ac117821b04a7101423c422f8b9e14b44eb81c3138a20dc64486fb0d1a1e543cc82730aa6326c2f589ab070e0e14646870301c2070415384b119ed08ae0e185cf138a322437d868d0a5a275c18589ab070a3cb4646421b823604ac4ae87e50619074e1f983c88387074c4ca836f038616bc7c041d3838615342e789db05e216e40e185d70de219a4793830683872b7c2dc85ad0b5e173c4ed8a89038626541b7812b064607fc23c83cb1cd22ba47a280590ad631dc2a58c210ee607b41dc82171be23faa0e1caaf038611e41e58c890de2) (q (ReplayFast.packedGroup 6 0x1cbc3a7c49d15191cbe7a6857f0e8e1cbc7a6823d06ae1d3c55a897f141616ec6758513092e046c0ff8a9f04ba11ac3a9c40908f11d3e7d9874f1e22288a3a7c2f30b7e3ebc11e85cf06d61f241ab85d719d21bc408d86691aa207fc5cd825d00ee0a0c1a4834d072630440c9474d9e8a07ba3a3c49d15151d0624e88568e6b1274536472f9e921cbc398c49d14691cbe39881cd0e5d1cce2be83848e63323466d857d1ad11cbe4418f1110c91cae17c80250e56041c1a6460589561812395c27d10091b960d686e503b11c961b38d948e3f106c2a045a79eaa169a2e6c13705ee1c7c2e64469991634e42348cd68e3f19cc3f8867b08d31294234471b9e0e272c252815b1d7911a62348ebc8e33155c33d88e31b75146613185188e2b1b547c541c385ee16ec6468c871cc21bc437786fb19de068433d86710d1a10fc640832b070a03840e1457585921de22b9c5730aea0312114c4cd04511c4e08d83e68e2304dc5f9470f8a5a21aa111c36d08f202bc237846d044608540174705876a1c120cbc2a31881016602c81968d8f073461c864a8d8b3044478469f9c9a23c22bfc12b15a901b6019806c87770b941dd400d801a15fa321c00d13051156006845488e3003423845a7801a2b12288c00d11851436006869e8a0b003432144f9801a144226cc00d0a190fb600683ec867b003419e44d5801a136216cc00d05b1103e006840e8993003469244b9801a1ffa02fc00d00bd04f6006813c87c700347ed43d9801a13521ddc00d1b2d0e26006900a866f00343f14331801a3352169c00d1fa50a0e0068fd084fb00347d8424f801a3b4a118c00d07b108360068b5c83cf003472c4149801a39d2090c00d05a5033e0068e12818f003465340c5801a033a017c00d005d030e0068c84816b1974362827d09ce098c265854281330f8c27c8478811b00342388b17005d01a62db8067801a3692032c00d1f6d018e2a785e080b32b1c0cc4015820e050a006c00d002a0d640f3401583ce052400682db002a02d468b808d06d60b9c063806900ce0194031812b064a38cc0cc8ebb072601647408099066214140a4823118d10266399824f18d102360f38149001a0b9c034806700ca0d6404680251c7238cc75d80990e6620543ee87a110162e7409b871f07262fe204cc149001a0d641b3808d064a019c0348e331d76030c6fb81ff1c7208c404c839318d102660a4800d05b60b0c5ce8a930e2a1cac39784cd050608340c18bba811b00341ac814905ce031c062808d0e9a201480781ff0aee0484118809918f104860a4800d05ce205440588191616204204cc08d001a019c0328f0f06b205244028393201e08c400a80b50292003416d809905ce04840318389165a2e1c19b8b328713019c03280630b410cde1568b3e849f052400682e70e620d6403380630a5a097410f872a811b00540068359016a052416d809900ca093c399876b0eae1f743d0813716b602343e94329875e0f3a127cb4f0bae1bdc2ff87bb001a0d6405a80c300ce0194031805903b2168459684770776127c0a4800d05ce0b0c3aa874f1dee155c28387250ea508c610f800d05ce093c1188807049f14a4296880e84630034173821f101105260a481e6845b17ac7204149801a019c031835904bd048639987310e6a3be439740af88fa0c8a053c12b0b4d003638883370652003439785bd0bae1bc433d81490186079c1b783550e3204ac38d8f7a801b02bc3c48059039a030c05a81dd001a052406381e7014e094c116823108d60482057c78900b2073406180b503ba003419b814903ce029c1168c890df21b1c118847b015e1322118c06900c62ed459040af866e01643c481cd03ce0524053822d19121bec346800d026a030c05a81dd015e018c217838919622ff42748bba845b0cdc388878906aa39843c84153885e0fa2090c4b908f61f0a057c00d02921e2406180b500ce018c02c81dd039a2c6c0a68bad014f04ac0f3400d80ce019400680c3016a1d1c0ee8bd2801b1e24389824f014e02bc3a0870f029205d43d186f10df219a43008153006a01c430386091a161894118822d001a078c79481208f470ca419b8c890fb5093e3a0870f066e1c4406180b500d201943a381dd17b21fdc5ea824f17a2078c3d18c89190e34ba3d1cd690f111d1e38987888e831e2438980c3016a019403181dd16111c3e3c4870f0e27073402c470f818602d403480650e1e07745ec470f8a06030c05a806503ba2f7a19bc3290e221e2406180b500d2019c03288110e66079c02c81dd0fba0d540e687a1026e2f4c5ec850317bd05260a481e70e220d5402c870f066e1e2402c87470e2604dc0e68cd10e81169e115847d8b6a11e2194c059065212743e9437f842e08aa194c32900ce01a428f8557191a1f7a194c06700d2147c2ab878919121bec34686ef0d7219c42df84fd018a030c0328063191a1cd45c0837f0f4604dc2e68b1106522fd42d3847d08761fdc1c24b818e220d540f34b7f843e3b125bdc55719192de67fc8c8096d30dc414b48078a56201a38fc52d0a4e2042051c0a300dd1c4602c87110e3e1cca38dc15b0e351eee02c849f0e251c7e38f8f110e691c460f380c3016a07743c480c7018601940318b9d165a04ac02c81cd17ae1eec3ee847b097e1c423ddc059039a398438787bb1a99) (ReplayFast.packedGroup 6 0x27765108af310fe27741348ab28a43148429a851e85c30b846d44acf96261072563c5710b1d0e8e11e83a294f31b941d042d385a629e2562c86118e92ad61258eba9557153c7734aa3954614042818c6e9547312427f8c5284f32e1461e827918b108ee2b9823b1c02105c0624a9f8016150a2a2c5430a8a022c033481185ce0982170c71d05c11b9605c80c903b10e8e1b382f90b9e0d241ba82f90b9e2042001c0350066000a16fc3ab0dca0e8a166c2df059929e63c4831e859b2aac57484af05990b7e55182df05990e060668d36837706ec6f780cd070123964728a79092e2a0a25dc4bb11a12a4e46f884b093e126c53a4929925212845f449299122126c49449ff967a27fa536ce5309aa0f8a3ecc77f0fb2355a526c1ff050127366a889a092db046c756429d8112021414e40959ba6048404a80c491bf128424c849d11bd227e4b6889e936f27e424e8a0892db12844b643ed842a0fb2465c87508ae21621ecc129024a0f622cfc9b7139904c6098815488bf117c2cf465f8cbe0592419c833093a20c20b2c5a71ae104460a2814702220592425ca6d1195208e4118f17109629324fbcf5513ed23ae1b48b5088bb039422e408f81a6023a462c1b302dd04c602e813089b311d426c45f380b617ca259c1a509651e5e2e0879680630684018469f89ea1a7a411c8c510460734475496d893625b24dcc4f5028a0bf47194521879216b4290446f8b6a11bc236827d06410e3e0ec80ef01ee0e3c12f48c99192128451e401d816602f40ee801c91e73d544dc422b9eaa029c4da822a91d323a424b849b11e51e863c4827d064901961ac83670b6a11bc23680648f0f02e405b83810f0d0abe11b825904ba07f4157807905d90dfe1bf80a707c20bec1ef87a0952321cc3258a16951b3d9c7ad4a8b8e8221ca0cac0b7032929ee2ed85dd052d29de579852915ed277e24e885a910b277c4eb4693887e1a4a118c5b305f60bf41188f928ef3221443f43d38ef2128453b401380261a641e94a6d892e23324e3c5bf0b82271a0dec37903b606f2528cc8d11ad2916789898090cb304c6318b2b18ce308c5e2848709a510f61b88097087912a6294886485a30b442548ef093ef0d644dc48c38816166215ec2e704c2097c60482bf057a230a3e3c7c70366391418f49b982560dbc5b3831f136b0f7c1eb82d2926b24d424e894a915b26d452289f70c9621422b8c2e70bd63cd41d581ad070215c411d8b991ffd0b6605c80b70176075c1c082d8915726e4455849d1159293e2508f5691cb126424e8ac291a7293c469849911c9293e250849b14f5048e09185d693bf12744df48fb9522128447d48a1959e129c55a489f913e126445049b9893e12844dc49ad935a274c4ef879b107128ae51588228feb1fd450b49bb93a612744dd4a2b8942215a511c8af094226ea4e5c5bb0bc9259664386fb0d1a323421f8e610e630e140d08298813b1cc404e8198904b25a424e89648e63013c0298198803f2d5400f43db8a9a0f6a31ac21f185d15fe1108213005d15b61b983468a0b3a0431a84628977126c2508a78891315b45e041c9904a07140e4887485c3405c1708505043508b6173822c8397336c37d868d0de219ec2898ff50709007e25d801f0af212243988adf149a272c2bf898d10e62a9c64486f10df619ec3468a170a2619b41c28dbb0396198a398c4890e623d2a4e5c4891e991cc61de87308feb12744ff4731891212ec39847dd95b21e6c43e44898a5212ec3ee801f1396293c57288750b761fd417185790cda1c0c64685d70382072c21f86fb0d1a0e14153848893971f744e5852911dd282e24e885893970ef425d87dd0a52127451b48ef893a2a5a25dc01f05ce17ac25d88198a96167a404cc8d151112ee00f880911de007c2f5872506ae0b9c79a8e19074220641b58cab01ee07640d481af03563c3c7fe82a5046a123c37584bb130711e41c8841c91df007c47782e70b3220263e4880893032cec560497f9d7a112c40a48f19bfa0d1a477c35711dd06560ea836b02ce065468b8be091df007c17388c291bb07541d248c38bd60ccc2cb41fb83f6151240cc5eb0ffe0e8a40ac46b1a45204619a834c901f02dc7cc480b8a9615ac2ca423f8b9e08fa404c37506e6117a11fc349069608fc09f8b62900f11ac2db47ff8bbe40023fcc979093a26523fbc0c307c5117e22f846101890e3e1c78598866b0be419a8143020e0c7a3c4c12d0f111fc625f87e3836a124a261c4c30e051f7e24e8a3c8fbb007c3edc5cf047a2e823e9c49d10bd1f0e204800c8f771cc4526474d88d61d323d1cfb313191e861eb802e8e8f04240b8472f895e33b200fc72f0a5214b400f874715c11cae22982b50189007e397852d003e173c3e4823d1f5e1e8455588770b7e1e8c1ab872b1436401c4c847a38a5a21dc3118a508f43127c00f450d86a6228a00fc72f0a5a007c28688ef1e222372387c3df0ff114365bd823d0b9e1f24780851d0b6214341f3c3fb08f1007e397870f0e5e14b43e4801f15d22af44ce8a2b07ce046c3ab8fa08f2326044c84789824e00ba3bcc8e10932233a397c72f154e3d3456d852b15b2007c4c687c919121bc43348a171aae046c3ab8f5a8ed705a45a2401f8b9e0dbc17c87c9003e0d5411e8fde8eaf11ac23c83df07ae1d5626b83e28e5f))))) (q (q (q (ReplayFast.packedGroup 6 0x10241fd82af02320afc25e88d510d614b400342af88a2051c0658bc0837b019419082af0f11003600681bd05d90ad615a832085db111c23c8211043a0c520dec01d001a06f211dc2330a86325c12c41bd8626177c096812708ea17442db80fb89be03ea006c01d0bbe1fa40de823b04220874006423b837a111a119cfe905d906f600e836d0636019418984d7055e177c3f4836f025a030c3c483f3069a0f240de8417046601e411d831c846710347408260801714f4005823303f90ad600e836d0bbe01942d982fb057a02e47f482b5168e0962228ce4d15fe3af2223c47d06410f8626b88c71cda151a1e3c31508f103ee03380fb011215121e0c3c103e23e6a15ac2b51f9209621d6cae3093a2a5200ec8f3003903ee033853b0a6602fc07d42b5856a0bb21d1c5c70bca194438442d185a211421c0c41b07910d661df83f10c1d0d2e5788af51d3e2bb21a4c803013e1e8219fc88b110e2ffc440432586922bea0e4c1c9064a221c293888a864b14b43bc41bd89ea1d1c25b81bc857f0de40ed82be863f02b420643158b621da406142bf9046308a0e3c0670ad63f3a066c8d50e0621440e38e6110790076066821d0422019400e831f057e10245ab42bf856226d4006401d819a01941088305062a11d415f80790806091c00e8789069a0c7627a8747096e06f419242bf88ee11d40668315024e0afc108806505621e2410e8217088e10342c8825f192e390c2a5858b0a890afe066821100ca0afc18f8475063a01e42018247063e049c19f8803161a106c3c4433f863e13d43a384b7037a1f24192c78909ba0b647e7431d857e0c7c23b847500ca033410b821105621e241bc84f503b63cbc223840d1d06027c3a3862110c2306c6158b3517ee0e045c442bf80ca0afc4da840905610afe066831516ad0ac61bc83a2819b0c742d9832508ee3e4c06682b105ba154c78d42b180ca09062f683ac819b03342058a2104c203e415840cd864a0c7417d812d07c211840668241192e092c2cc82bf078d090618e82fb04b23f94275854b0a890336230840300f20c940328477063a0bec2d985b507c217b42f080cd049609046fb81bb06960cfc1e487c90f410d2e25b837906b1090617d85b30b6a02f4064878904820f2429a834a819b0c740328461080601e42da8ebb04b20d9c1768df7019a06ec25f837905bd11861928477063a0bec23080b301721e24206825d07e60902230c31d05f60ac412e8261192e0b5c1e3cc7704810ac6032825d04c20ac417643ad8a9e40321d1c8031d1e076c3108729092e1c8216fc2df18d10e3e2a586eb0a810b7e16f8c66813f00ac04f4381806605e440f8ea886cf032405b82ec83930de40ed8c2d038e1f944118b0b039221321acc827059a319a1a6c41b10290d2e1f98ec2869329dc295852d15dd0b7e2c782cc85b315cc28f42bd84e22a7a04fc41b161901961ac806506ce0c7c012872d0b6a26d423c406586ce0d64032809f0bd60b9c7158f3506ea3c7c2308818813f04ac04f417191e20e8207dc4dd0a8a07c42bb409f88ea11dc093835900ca0e8c07d821f06ce027c0b883750f8e06ec0ff886b11ae3d3458588e482e307fc15e8347044e090c1d0817110d6235c7a6868311c90af62d58dfd02860e841d280c9050a176c54f409f81f6085c10e809f06b201941d1831506ce0e0c15e83750f8e050c0dd834d048e0b7c16c801f11a90b7e65583971f36141420642d9896e053c4308b95166e30c43a48c1c857b0d246fe834a80cb0d9c1ac872d00ca0b9c7158f35057a0d9c1ac80651e6a38ac0d682e701f61cb418a821d0422030c16f42bd85b20e042b8813d11860af216fc1d90dca0e3c03c86d88463102412f406593ee01920ddcf87091d019603285d1024e0d9c39680fb04220d643d0831515aa201c1e3881480cb019446a41719bea0acc75e406581f6019410f8b4c80cb0d64118806506ce0b7c1d087c7037605c216fcdf5056605c675e88e680cb049c1b3872d01f608441ac87a107e601941eb821d09aa0f241d689b90462085c20d8f2f096e13f416f81710bb6130465d85450aae0dec47444c187422f3c63d8c6117f22e2c63e86e500c210ec26080d71cda34c457e8c5c846327dc11842d3829e2b12118c0fb0e5a084410e835906ce08c4169414f966630a40a78bf28b1f163c16885271e262282168c2d115a6129c55c458f88a2149c4c0445185a22b92118c0fb0e5a019418a8231088f0fcc1e18fce84630f5c12182e504a2103411885d11756205456a42318a3e111c23140fb86b20d9c4028caf05f603ec1738725158e096207dc81101f627dc11842fd954a11443cf84a7157d08c61ac825906ce0c9465785af0b660bec402872d05fa2ce42da82df0b1e176c4da83f3052e331c1e440fb93ee0d6465785af10220d9c19285b305f6201439682fd167208c42da85f9136a100c1e48259192e106c07d8b4d11cd03ee07d8928902327dc1ac8caf0b5e201439682fd06ce0c944da85b305f62ce440885b508060f2420d8ad490230fcc55a42fd86b220441ac826106b2201416a8a79195e0bec17e872d06ce1e844da83f3081a3b0c570c4471d012b5643588d511ae3be447243498692090c1d04a79995e097417d82408b1f163c53c8240906f20dc0a88ba295672f043074a218b220982274c4e91631) (q (ReplayFast.packedGroup 6 0x3d3c7a686f10d9a1bdc04e86cb016a293c497409d8906024446b809d0cda07340574091840e1bec34686f70bfe1bc432d82c919063abc7d1827f01c6060c21380910946185a0e2cea31e9905ee229860e82cb0d54013413385ee3a2a091c423190502be0e28896813b20b424f881c804f2dfc013809d1c42098c13980650af202bc0918aeb143a27643fe8a5310f220042e38c8105ee2fb433e86810cf619d4386868720320cb466b8f03070e0ab4099843f0531048e0578027013a38841318123143e1d0c4ed412380ca009c04e8e2104c602bc09182730af21c0c6468cdb087e1bc437d867b0d1a0e1c1c280e1054e0b3c33081650e860d843ca8b4082cb268c3d687b112c9048e52a89ef135616ec09140ed9c2e19f2057c0af004e0274710826300ca3df40768a2d111e27ac0e68679190103b67f980ed039a0e1c34386850cf6322c6408d53139103b6076883a815f02740138e2104da098c1b6806505ba0a6c05783bd138639843a181cd108d02be3ef8703094a3d3c523843d1f86023204ec09d00ca02bc5758a1d13b221e454385cd155902be7be80af1fe62a74076c49d092e217453e81cd0e3502be24e89c0813b03b40ba8065013a27942eb86f10dde1bec33d86710d1a05ec0b281c703c62b9450f894b015e276a0f1c06502ea27942eb86f10dde19c40b286fb0d1a0e141618027191a155c2cc812b0b4e094a0e3c9e50bae1bec34683870de219ec0e684c3105e211c41e80af1111059633d8165146629544f78849135612643818c8d04d20bdc6a3843f1d1a040c259417b93ca175c37d868d0dde19c44d687bb070e0e14070817b1522250c43987ef0fe62b7c54082c503821c0c64684990d2505ee7778fa4813b03b41b7800d00ca009c63b86fd0ad6325c802851f0b72055c2eb86ef0df619c43468165070e0e140df82c30b32100412d8319013905964568f11020b127451740ed80ca009c46a810513ca175c3778f4d01da3d3c46b88ab1dde11a443840ed93ca03b42eb41058dfa15ac63b8c97200a16e42eb86fb0d1a3b842cc82c3070a3d3a076c6f10df63d3c45a88ab11ca24a433d868d015f2de46a4402796fe02bc03280ed020a085c1b6854f004e0dfc46a4105860a04144458a6313ce28a457386c7157504160b28325145a2be440d8af512ae205c53389eb099a0b2434585cb17da0e1413286870d9a19ec2b48ed916a6351c1d982070846041465c416582f605940e381fd0b86156474f84cd0a4e2c2c38387090e1617dc36686d10bfe2d4c28585090b0a011421181e30652082c322869683fb278c4a882f705920e146c386870d0a19ec234835f090a2b420e3ca27123a156474f8527196a16120b2c34b02ca25320bdca5f14b226cc49289f50ab23a7c2938b0b05ee1c1c385867b0bfe3db41ae41658aea1c32076c065048202bc4f2806501da071c0bd8325111a2bcc53289e916c210e41e58165120105ee03280af13ca03b40e381fd13ba14a478e8d4916c223fc37886fb079619ec3468165070a0384331823319020d840bd88b0846721140e288bc83fb26c44f9884f04d2290a0e3c0650a56175437886ef0df61b34645868d1d3e07f426684e5079605944648385070e0b2441781c5113503b64f281c701da08ca0e3c9e5064a3bb40e340ed84761f7429685d50df61a34076423b93e221344d78269148108ce51289e1038629720feca5b1ef2253a0e3ca6112a63de457b40ed870a0b2448981c3123502be07680af06de1c5c0068065038e084410e8245061e059434f83d7046609f42ab876b10122a1a0e3c0ed015e0dbc38b8323136a0592057c0ed038e085c1b68ec7015d071e076800d038e084410e824503fa08ce600851f01860f9a0e3c0ed038e07f62ab8a5111a9071e26b8c01038e325c2a185df015f0c8c4da80ae838f147428f85ad07cd03b6095800d062e0c4418c84d700ca03b41268409080617b428f85e10a4214dc0fe87c90f1103b611d8065001a0c5c07684d7062204b4093837906320ffc80a85ed1d0617842a781c7046e092428a8c01011a23541198b65125108ee23b800d09ae0c44096812700ca0c5c18c840d07e611d42f6850f1bda178412d8c010a9e0d9c017816b03fa06ec13188d5046722ac3a188b483930f5c3c441c784b602b428f41bd906e13a458340cd815a08cc206401d9132126c4a0400d839210240de800d003a071c2e8806506de076c0e48379056226d423785b704a638b429c823b019a12943e788608477204c7268aff10c908ce4149035005a0f0c1c741c9838e06f417641c788ee00741b7812d06da00342ef831b024e0c4c0de80650392071c2ee85df081616520e3c4750f92071a0e4c2b104c209740338c7f1b7e1514414831e837b00742ee836d001a15ac63b880b192e3b82006c065003a0dbc1b6800d037a0f740ed8379046608ec4098065003a0dbc15f81bd039207fc15a423b80ca3a3c0a389b501920d9c1908c09046108ce032801d06de00341e581bd07ba0f7c0ed85df024e0abc11982bf11aa3d3c46b88ab1dde3eea119c127003a0c6c189800d07be0f5c032837906da177c31080790f921e240338233047609640058c7f0a8d0abe7268e8f1a0a376c75e806701962aca0dec01d06da00341ee83d700ca0dbc0ed85df0fd2135c4da81bd06360f8413e846f04a6) (ReplayFast.packedGroup 6 0x133a0a7c4e31e1101b66148b33029e2fcc5c3819f00d9096e1f98358849b030c03441f59aae191c3bf41e3893a251a0e4c2c503c60724117836b03ea25e454d8a070bb21bdc2ff86f10cf619a41148d51152e07fc593827a83eb127416281c903c609342ec86f10d9a276c2e081f4849b127457441e3859e07241398cd303c6093437785bb093a1ae433882d305e2096c41f8ef9140227e430281370956155c1978481044e0f9428f42d3845e153c64d8cd30de219a416d899f106a144c6ab81ff0236167c71e8451081206f41ce8260859f334c0f186ef1916127414dcd5312d5093616281c904e609344ba89bf1406096e66986ef0ce21bc433d825a849b12740f1c2c5039209340f1425b84521c546dd424d99a61bc436685bb03eb1cb4117824d03fe08641078e69079607d2126c22f0a9e326c39682db06d62aac14b809704da030c0fa83cb07ae1024272802f0996098412d839d18fe30d40ab85b683eb030c23c812500ce0c0c2db81570ba1078e66986ef150a071e0e38f76839307240f1898b1f7224d20f1c24d132907260e48f5f1f72078a0e4c1c903ea3ee466986ef093a0b3a0faccd30dde07d424e829a859f2454234890c8393334c37781c91f72246423489108393334c37781c903e90b16185822e857f324c5af42af96e6141c5c742ad87963e7a117c00b042e07fc7a38d551155085e00582171d8a23ec10b8ec5045e0ab400f8165146a25c44678cd3055e27fa117c00b042e3b1447d8ec5042e08bc00f84a111b616fc15f85d4845f12847628217114a22bc46d88fb1d8a085c178822f14550afe3778c8b0de219ec45288db11721dfc3978ced02b6163447042af8de21bec334867b0d1a1f6210bc00b02ca085c157801f11ae334c37886fb1e8e3d3c43786690cf61a343ec856711990ad62ba86fa842f002c10b82af003e0afc723822911ae293c77f826306f6155c6d942b18a323bfa10bc2bf05620abc139801f056a128444f87390e6e22a42358cd311fe1bc437b86fb1d360dec33d85ff0d1a129421f81a10aae0e1424780e1054e1ba40ad8cf71ede085c4718360857f0abc7a3801f1f7212742508896856b128444e42b182ca3d3a157c00b055b05941568f4711563d3c46b8eef119a19ac42a42ad80163d1c24e84a111560bc446c88d7045e208214dc46912bd0a66005835b0cc909f671e8a0e82cb3b140b28f4c849b3ee44a54165849a14a4296816504fa21ac00f854b0e7e21644688797137909f6005897504fe25ca126c8d7049e0e0c66986f10cf610a4126836905b6153c4378b27052d093612686cd0536127c13e829911210a6e366892b14ea0a66222896d1bbd093e0058f46803700ac00d824e84ff15ac2a58e3a84fb237c4254223836e088a126c49712a909262da8454847f0c0411f4245824a1362120c00b199907be00581ee8477038c327423390061d5a111c3351b5d0236248808c843f152c2cb41a983523af210ec80308d60f8a10bc8a70efe22ea108c4d10a9a151c24484fa841716c41ec847880b300640948058840f06e475e41fd83aa2c120fac959093a25720f1cfa7127507260e4899483b7127448141c988d2258a0e3c9d7143611a45744165870610a209fccf91a3e2d2a096c4951afd049e7aa812b04460f7c1eb83ed005d02562a980948247170417b8e86819b27b424e89ee817b041c7ef400b82ca23cc00540b5951e127456e40af959e0e3a056c23504720af204ec0fb005d01965cf8b028017002c46a402787be38f2005c00b073e009a006c74b17622c740a68bd48017002c01386350bbe3274005821f004e0d5423b8e348017059400580650fb60032032c02702ca228c0568211043a0c54057800b003e019412f809d0636049c1a4840b1e7a02f204ec409078d01960058165004e02b4057821d0422152c03282d705d2094414280b5024e02742a281c9019902d64518315003e33841e384051c5a155c05e8803038e02d4207813f068d02be056802702ca007c0058c97048e090c10e8211062a02bc67082530ffd02be03288a303b60c54093809d09f202bc0fa84b705a503ee2388380815b009c0b28e3500160194096812701f602b4205825c815b152c64b8545081602b207dc02702ca38d4093812d00ca027403382f91bd230bc2ee800b0a96007c2cd8123005a08d46a085ad038e03ec2a0841d01960df47ee41c7816a3f741a381b91bf63af2091c02702ca38d4093812d00ca02740338c2f0bba002c2cd82f91bd2152c00f802f04e20d342a280fb8aae02f637085d30dde322c2f48a88815b02b413040b59e1a3bec24740af805e106c27c409f8a8a0224033871f005d027605e8e7f0ed2050c7fe400b804e0be40b2800b0b9e08f426b8d4080170594013800b00ca02740ff88a3003e230437085d30dde322c37b85ff0de21b34057809f1fed02be27686cb11a624a409184ba813f027c74f88f7076e21fa04fc8f510fa188c558409d88d6200c005821d0422009c0b288a3003e027c3c483c7079607fc3708e671e9902461e58dea8017009c61785df02ca38d4093812d1146007c032800b07a61b842e986fb0d1a1bdc2ff88d3118224a42c285570a8a02d413180911f462552005c065004e007c17c8c2f02ca38d409385df025a03ec37085d30ed2228c1a688150f12002c2a2826310d6))) (q (ReplayFast.packedGroup 6 0x2c3c0bc82fe803b30446fe882b1b422f8200dc357000a01e4003801d024a006c08e825902e20dd400a846506e6031401380670a21009e00e801b06ae001408e825903fe001c0b8811b03c616e40138357096e2a1c00f85d5038a31d200ec01b06ae001403c825903fe001c0b8837506e603146558e4504ae0bb417b84b711ce007c02c8c7480370d5c002800700ee08d411c82470186006c19d8341003a0494034401d80f20dd406283571956391412b82ed003a0da478d401d8bf22f3410b801c8037091c11a835706660e846fe8ffd00360dac04b8f350159006e1ab83a11bfa0ccc03b82350186091c1c882b30572123c0f883571ffa08d464b80af06ae3ff4056400780ee1f0c11a811d0ea500161ab80050b9e08f43a282cf05b609741818224800b0d5c00d8005023a0154036837507760054232800701ee0a140b28419091a114c2a4416586ea05ea07bc01b06ae0972036c35705ca0b6c1a38c111bfa081c083806d06d604a475c406d91ce04bc029816480ab0b9416d835700aa0dac0fd839303aa0c6202ac2db06ae0e0c02a837507160e4c12e831701ee0bb40b5802905d1015616d8357068e081c02a81ab043101560a184790052015412e401b83fa0014121823505b6325c00d8129024a030c036833b068201a2036c129024a0b9c1ab806d0196065465085db0a8901b60948477024a00bc16a82e506ae0eec00a83f11ffa0914264840c80370b9416d83571ed2006c1ba81a880370b9416d8f6906ae0e0c00d821b040e03ec00f8c2900da060c5c340fb86ae03ea10dc3570436239a0d4c3bb1c8a25fc0b2801d896e0bf413c801c80370b9c6c481a9003507f6002824305ca0b6c1ab81fd07160e4c0fd831e83fb001416d824305ca0d5c0fe836b03f6075414a824c83f7064c0cc81fb1f790a56176816905290936543821b803e31a210cc357096e239c00f8c29166631d45e5815110c107f60028243063d006e1ab801a800b0d5c002825e838b3bcc4bd411d8b5a0c4a02cc2d1059a0afc1694005823a0d0419d8235000a01640948125049905be7dc87f880b3001408e8375000f39141768a92800b04741ab805904ae0bdc5e1834106760dd4580816f06d6064c0fd825308f209841fd800503fe1dac19f84b7003e001a0b7c35716020e0c07b8807099609840ff833f003e071207bc16f0551016608e838d072e0d0419d823506ea0d5c07b8c990a9e08d41ab82610e9a016207bc38d072e32ac0ec8f9b01ee018c1308055081904761ab825f06ae0e8408e81fd03522a4a0f8c09b1dcd04761908357063a3ff41528239046a0e841308219023a086c0eb8125018a019c0f8421b99560e4469683f71ac504761908357063a0a9413082190436094c23c83d70a220a0c08e876b096e0b7a08ecc69003e23e46328bc5060223f419c811d0a4e232a190c357063a0a9411a82e904c10c7e10b88d4863b0d5c60883a10356050c08981bb096e006411a8261044a086c16f431b989210ec6274319868e097418bc6e702850c1600f837a855312dc58088611662309c60b8d6d179107a60f482a90be1082e1ee820b09e50bfe44a8893095e226a17bc5eb05ce0dcc1ba845e815b02b42b682bc85d3089402a8f4080b3089476a805885a729147fb40bd8b9e02f20fdcc910ced006e1ba80cb0192002c2bb801b0a9e0b6c58281ab054a3ff42a08ab31305006e06580c90aee0dd400581fb0bb6177c1d281ab054a0d1c7fe8235192e397c00d854883f715dc0fd841d005a137415e42578bb6177c1d541a9856606a20f7c2ff05ed078e38781ef04b105ee1b582db05ca0e4c0bd86771fc604243878f8282f70b6c172839316b20e52033c41707ae3e72013c02706ea0bb40b4806706e605ec20c841b018a00bc11a825682f70dd4176816906d61cf400587cf02f636c42ed85490756078c0c2829484af0dac39e800b0c9a01e42ed825684b730440dd419586d60dd446e40fb91aa0c14543836b0e7a009c103846b032a153c16d81fd037605a403382d3046a00bc1eb825b01f50b4e013806705b6153c1a3823106e62a7c136802f04b60c420caca87004e11ac0ca81bb02d2019c1698235005e02341eb80fb089e12fa169ca87004e11ac0ca81bb02d2019c0ad82d7156e081c005834706e60b4c172807904bd0b4e54380c508321f3c25280c70bce1524383867b05a63fcc1744257953e078c12b40278252009a18aca9915cd0c4e2d885b51a81081e608820705d90c4671e8129024a019c04e43059f5e173c167830301861d52181c23d0b9e006403b83df1fbe09742da8f408603266c293899685f734cc5a942f7841e2a82176c46b03750ba650e877f13250b5e54e8aea85a7098c1b042959c7a0f7c1eb8409146200ba0f1cf4503c502f605e8f3283cf1b342228f531bbd025e14a8369053e025c061840908f2100c09281e7005d0a5e04b805883cf0b6c1b8854f00ce2aac3af82970792062c20b8b0503ce0e8214ac0890529015e04b821900ee0f7c0948056859f00a417f82351fbd01d66ba8074858b19a433d81f484f70a1412e41e383da08920bdc17b0a81071e00581c6811b3f0c04641c7845e078c0e381c98bd6194a0e3c1c90a5a3efc2eb86ef191609ec24e81c684f72a1454d8d5314e1078e117830b039214b43c8852d03c63cc444241e383c6) (q (ReplayFast.packedGroup 6 0x10c46298331189d01266288b6d188609642c087c9084a03640118c1f000201243b9845b18a610ac09e8c448093109401f80d90d661ac434a8613012609cc13b8c41015a13841ea402380d62ca40118be302962ef420184090092102c6248c47189a0ebc00580e301e230340338b6d02f2039a033c02317c6052c5de806b165201242048c47081631342018c49075e002c07180f1181a040c03f842f033e0174009cc510002345c0098c51188609642c080670512065a009c2511cf230cc620804509c6079400940f1821204bc0ba818916da039e212853e804730440358b2901e2102462380e70046102c2018c4d18a231241d780d501e7000457f801f01e603d60638c4481e731246298aa31c9e15ec62a40d5880631242058c4d085e038c2048c47181a2ef40bb81bf189e131406a8b6d163e195a073c0e7028503c60838d6b189e3af4083814518a2007c17e406b80d606fc2d080e700d606fc10840ef875e364c1f440e98c221c02073c1b7188903562128d5d1b7103462018c4880f31024594407789a63032036cb29029a07ea019c49f08b100c66f78c44802b10cc0bd4001901e00040798c4d189e131460f80ef01ea097a000cc4f0002312400a8b6d00ee307c0778031046a312a018c0ef165200cc01880f3189a10c460280f5188603bc594807d00c203cc626843101a202dc212853d188e3104151806d1a36196430d8baf034a2f8c8218c0c80db09dc151806104ce39440f08c33097202cc03681a5034e30340878be280ef01f403080f3189a10c406881a100f208ec30e8077165203c4621858118a101e601880f3189a10c406a8b2901e2310c1518c4100f21acc3588d310d5214f462583b508421f04256841108f63034241817317c503560798c4d0862034403b86b3084e116203bc06b037e02dc073403181e6313421880d10062312c1da84210a5d00c662980d5188603c459480f5183e01840798c4d016e00c403b86ed0d66039e305821880ef035462180f5183e06840788b2901e6313421880d1017615742b08077188e039c36084b509062f02073c0b71a62182c3c9873b03fa2f8a018cc1f00fa03cc62680b70062181c10d40d580fa01840798c4d08620344153845d0d5e1b245a081a701573034038cc1117c5005607580e704bd0006627800100e2312c00a8b6d01d602aa00acc4f000201c46258015165203c4055cc43054e0a8c07c8c52802b02ac0798c4d0862034406a8c4301ea307c00a8bbd02a205fc6de873a81ab01e435980b38c161c0200ac0f3189a10c406880150c221adc10f401580d602dc00a873a80e303cc6268431016e01c435986b10c161aa430980b3188603ac07a80f116da307c594842101aa1cec5de8015802a1682059c0f3189a0a8c62280b316da03a4623870107fa2ca2074ceb71b72120c2438175118a3032059cc4101e631340738b29207630cc14486a680e303cc62680d108b210845b680eb0472310a000c0f3189a313c218807116da039c07580e9188601e4594805b183e03cc626843101a21abc0008b410b423044606400180b61acc357860b00620004037407981e608e4626407181e63134627843101a201f40388be300ba069c364822480e303cc6268c4f0862034405d80b9016601e460f80ef205a2ca4621803300e2184435b8239a05e314211acb29006603cc62684311bc901e603e80f3189a313c218823500f200c211ac0f3189a0344112c6af043f116421283fb188d01e602d8079165103e629e8c4081e703e4079825e84372ca460f82198e7608462d081fd82a200545de41fb88ee2ef20fac2c304c607b20f9c1bf03e907c606d863c83db154c5b441e392d226441648906838b25dc24e899283530da46c04195810237520c1c57b1c9e13fc81386a3038e1aec298417b8af6116a0b8cdc102d7002c00d416583ae0312086c5c70656043466b41579e32354a027ced70dfe013c108412d8a5223fc77f8fb906f63a6c79f80e103420aac2ac8f20823b007c7b540fb83fe3b12072c0e501f604742cc4003800601ba07dc0e501f638b408ec539202503ee76284eb0aa213447f340f789a2404a072c4050dfd02be2688dc4813f018404184350c39014e3e484d718ee1bf42b580531742146c0f983bf082611ac387802f07f63e12029c0d70ad6152c00f81c718ee02bc0958129024a0d6c072809f03e6014a072c5b901ae15ac00f81c7015e04ac1ad811b02ae1bf463b8c9f0a3e325c16e8599081609840ff85d70dde322c78a849d1eba25ec66b8958815f16b423c856b18ee0fec057851e81af1f6c0e38298815f325c16e84050b31014e2b58c770a3e3b84201827b0b31013e06b80ad009e014c0f68271015e02e406485eb03ba3fba06bc089017b154410540af83da09c4142856f043d02b60f6800b0449025e17d8ef480ef1094652825480db035c57e4069885a107c37a406781ca368c67b400f8c521a6c23d843b001e3aca02cc291025901565db8b23029a2f6a013c37100c500764a3849d1261006e5aa8004800f34d41864005800a01dc1ab801b1f5e08f414180bd000d006e002807706ae001c00d82db0496094400e834706ea0eec013817b08321f3c229844f01f6007c6288c3f18e231e43828c6c804f0e4c1ba8251025e391430f802905da32ec25b88e7003e31d460c8b871852) (ReplayFast.packedGroup 6 0x2ef40088c4f034213140c080498006311c008863f0c161b6c59480d10022000c623863f0c161b6c5948d31189e004c60f80230ea2011e03880d4802f004c60f8003004601d471e8c9e8027008c5de8003188e010c000801308820ffc2318c490816314400b80c90092314c0238d108093022c2074047965200446ff4017802611041ff8c490006311c0458023177a0044000833d066e164c627831b181a2f8c23d810101363aca009c08b189a004c0238c490892005c62240478022000c623801316521b6c30580df00b601645b6804717c63b6c05581ab0032303403f8049034a07ac6274049885e022c000861d054203142268c53032a0a9c6208e791885011e21780470022000c623801316521b6c30386290c16037c02d80011d66313c25e833d181a0a8403f81a30c39011e0118bbd01fa03fc024401380b22db40238403189210bc0018c47075e0184628808b00462ef435e8c0d00fe040400981a50346313c0798be280b3008c0018bbd00b230340be803b08162ca404580110dbe09cc03940598006311c0118bbd002202ac5f180ff0272313c02c83ff18920c6c057405981562f8c09c8c4f034e008c5de80ff00ba01f40018c47008600440008c4d01b202cc2188c490892190c20182a119ea0162059c42f015f3acc23d809b8c661a946e5400380462ef4008809b16da0fec6248405189a00ec06c817f02fa307c60684091652000c30380ab17c6003c09c8c4e8157043c76d409b80462ef4008800100a2343c0ba8409165200d42028c4d01be01bc3048625013501de0ba8e0e80d7008c5de81ab036201dc60f403b81562ca46268023177a00ec008806a815710246268023177a00ec0088c471b721854313809b823e008c5de80ff020202aa035c42700d501ce0118bbd181a05f4594803500b6040403f80110002311c6ee8c4d08820ffc2318c49075e1b7c39d8c510c0e182434d86370bde184c72781e100e6314c0b085390b1609943e58271188101ce0118bbd02fa00040d28c4f188a112c106814900e501d603a809388162ca203ac09b189202bc303869b000210146238c511a22314c0498075099102be0118b2f1779026e0118bbd0022102c594803501b616a42058b2901b6008c5de8c0d033a05dc00881d1092e134a049c2c1188901c623d8070811f008c5de8011037206bc0da8be3183e30340bb84f680d31b6c6ba806880eb06cc62240739882023c621406d8346004431486c91a1a0a841938377188901ae39d80d31ac9019e624801101b632dc551879918890166594801100e5012e071801100e900fe59480111ae500e642b885d0a522162011c03908ee311c0118c4d0022108c429403980463134008803910ba16fc2eb86f10cd2004442e8477188e046c628800b003e20c437f8835029e215a01cc4770846311a018c0390db6107c1d885fb0c11008e01884750056008c3e7403188ee0044000844108c60ffc0578c51189200fc2588eb5002a081c5f1847b0062313a01fc41b0057004425b8861189d008e3f18fec802b219c2548868802300545b6802b165200446268023183e000401f81d90c7606ac6278be307fe1014624831b188e11ec077403f8046307c0088c4d002a2db40158b29007e063423b8c471d220ffc3808c5104be312430383af0d36393c5708c52807f004462684050046307c0158b29177a05345f181ab0022313426d801516da311c1ff870118a2097c62486070f92017c1dd83af0d362a8c6ce401580560054146825c802b00446268023183e00540c58bbd00562ca41ff8c49080a311c1d78c51029a2f8c01f831b030e303402581ab006a01fc0808085188603742f987d71b9a0a841c48aa2805700442058c4c802b008c60f800103b2195c5948023183e06ac00a8be2802300440118c1f000207640d68c44802b053401540118022008c60f800103162ef400a8b29029a2f8c0d581dd188a06ac0c78085028e088c00d403f835600fa025c023183e06ac0d28c4f007f35ac089825b096d00ce1c18b2901be00cc3db8c44806701440008d15186637c4147828b188623b46204015802a312403080110046307c0c58bbd007e00cc5f18409188e0ebc0238187181a068c03f842f0202004a01fc011008e008c60f803d051e0e6201ecc1f030e063c0c5803d072e311201ec05904b100ce0118921183d005620180110046307c00a802b81362ef200acb2907f6311c06f8023183e05345f18edb182200ac6068c510066378c4149035189e312c6298487083e3adc7da80148067008c60f8b29029a2f8c0d581471db60044042800107ea08fc00bc14904bd00460088c47002e2f8c204806c802f005c0118c1f0356051c0a1803306863112019cd071f95005e0088231188d00465b68425007e004400b8033007a022c62583b1079d00f65948425007e008c60f8067022a30143048613093e36e2019c01116522db434c80e8802f00445948c4316da02cc21286150d561acc36b877304ee314c620853d2052312a008cb6d084a00fc01980170032012c6198c5109c601ac6218ea5007a185400885e280d70344212803f0046307c1f283af08e60f44551869106621a6c627875108f6012676d8be28067008c60f8c510f9201240338b6d04a230cc21280330d2a350c1d780d08067109406c86150d6600cc6dc40678866)))) (q (q (ReplayFast.packedGroup 6 0xaa01bca1d143600dc4f7801f0076002c4b1803d142e11fc762403d8076002c4b185a30412080c4fe801f007a21bc42089fb08d6049409487ad0f621ecc50485bf1d9233a437886f70df21bec2d282ef05ea1b342ff86010d1a139453682cb079a108c50c85f50be6160c2c3815502b2156c09a813a807b002c4b18a090b7e175467386f10b4a1b34334830d03fe27ec7628e3d1c4a285a01dc9fd02361264507827d04660f2c1ee88b3143100de00587b3003500ae5b084a11432014c45b40238ab214ac7314021855e2e5a00ac2b7002a00844ef8022802b00ac00f8015045d00ce0ff8216802b00ac5aa801f002a31dc029826310721d0c421401580562d5400f802313ca005401b85d70dde322c01940378056008c2948a0a805700ac76b81ff2026002c4198ce50236000a015c02b0e82008a019cd53110500c64298d5310bd00ae01185d90de200ac10b81ff0cd2002c4198d51006100ae019805311121b842668b61192a0f2c0ff80a7005500ce01185d90dde322c019403583fe08aa019c49d1aa6214a011c02110ee03dc4398023003e14a4117805310e9008e431802110ee03dc4398855004632243778c8b0de21b342a580330796139442082b110f500ce24c886d1c7a1c4c42040218042218c64486f10d9a2d54439852d10f600cc27683cb1082144c419803510c23a6a01ace3d19ba2152019c02116aa21cc43d852d03fe0dec296886319121bec34687270e46157c2b08033109219b41c280e10c3218f40ba821680671ca40e38805003500c624e883e805720cc1148846804300843e94023801620ca010c49d10a616ec01083510ba5008624e852d16aa215a00cc5c31acd005e2e185c9157d004627a8f950221003e0268109031204ba001c5b109de11e2000c00f165200040018c4b00220ffc1fd8c4d0062311a007c4030003003c60f800103563b6c0558113037600aa000c003189631241da8435001e307c0008be30032005c23d8c4f035e18ec0ee817500420214205800b00363134628803d03060cc4629402196da102c01d4017802e000c6258c49076a10d4010819b0c5500860018c4b18922f8c00b8021076a10d41f78023177a03fc00880011d661ab46278c0d188a021c063805a8043000c62583b5086a066c34e401997c631240018c4b00462ef40088b29006a006401987c080332ca400b8be3189211ec6278023177a00d40018c4b18920ed421a80110032313406f803700dd00660078021183d005e0118bbd17c603fc0018c4b189210d40078c1f0022005c6268019188e02bc0108c4e80671a84352862f0c22028c7f0401997c6005c2028c4c802f000c625800f183e0004210841f16da311c02886c31be21af40ba8c0d002e037c03c40178346008c5de80ff1892003c60f80031896005c315862d0c72027c0b182a1090e313c0d780cf08a6314c15382ab18860a1c62040178346008c5de80ff0006312c624843500c2003c60f808300223acc62781af08122ca401a806f006601b4303400f802e003c62684c50006312c008803f18920064623806908062ca201fc03f0032311a01fc00318960ed400b800f189a131407184370022107c034845916521acc0238d3102a50066007801916da005c62684c501c606840088001081200fc31f807703a1003e00b81a10006312c0118bbd002201246238043001e102c1ff8b291892036c037860b013d003e0078092808f005c2528023008d003e0528023177a012462380430006312c00b8437002201bc30383ff189232dc0078be3009601646288c430f92017c551405b9546314202cc003189606c43fd806a8097000415182a7188a31046298089039d0126024805d181a021c02581b100b2000c6258017086e06840118bbd0022000402d803501b601bc303860d0d361a3c058864105420744062844318920ed43e084a70829012e00b8023177a00445f18407165200d406d806f0c0e003c025405d802e000c6258023177a121c2698059880e2ca2025c3f9189101260118bbd02ea05fc7088b6c802f005c627401980462ef40bf803a802f00640018c4b002e31241da843500462ef40088001080a10246268b2918a2038c01a806f0f92181c34d83eb01ea2a8a00cc0031896005c6248435188e00642058b2900ce314200cc017188e000c6258c4d083e038c6248c51081a006460681b50092155435986b11a621aa412a8eb71546120c7cb40498f9200042c0857b18861cac62940198006312c626841f00462ef402184350022012400c8c3309c6300a024c177033a038c35a8641098e074200cc00318962d0c1288c42802f000c625801107f6311c1d883ff189a10b420f8403165200dc36d40138fe212da001c023177a004c60f800316da05fc00b803a8007004c60f8003188e008c5de80110002005c62680e300b2032c2158449089611346248c4f0092314c0d084c503a205d40bb86571a1e303459480190db632dc025816d0c0e1bb424181df0ab212d202cc0590026307c0118bbd00ba312464f859d0906100c60684d31651017602e8b291b42195c02c8013004612f41d3405d802e31340098c1f098e004400b8c4d0006311c36d860d0c8210bc03080590026307c071808b00462ef4000808f018a0a8402e83451819017603f819d02ee07c202cc013183e005c62680e30046) (q (ReplayFast.packedGroup 6 0x2a402e8f1d0a5a3cac656405d81021e94640867d00ba2032023c0511c7e0096012867b00fe02040058eca804b19ec03a402180a2023c02381c70042002c01287850ede1dc43c5879100fa0204049867f0d0219743868e9f05c605047628a4d0eb100960238051011e071c012805119b601fc040880d00f21ee2023c051004a012a010c025011e0144010801f008e020c406807b1d89020e028806706ae0b843b64021804a023c02881c70042321c3ce40218bd60bac2a88ec519323c8c771822d0d7e084c37f84d104fe0fe41c78761004101ee2f5808300fa0bac2a88c991e4603945c94025811e009402881c700f61fcc24e87cc812701fc040836480f73b8c03d875b0de219ec0408c810eb901ee049800b00f5024e378865b010201f414081ff0cf63b3402881c71d8a1ed203dc051038e1bc432d807d01021e145268ec4804b0144047809300ce1bc404780930cf60254378867b004a01d67668074804b1bc436680930eee014400f807b00fe020c03e83b906a60be44028025042a07fc36584e705c6132c2e785b7013630545c181890491026e2e7810b078a00ba04ac4e100fe01f4040875d1d9a1d641dc8353100a00940568b77181e2ea40c48cf281271bc40b8867b00163b443c2408f811e024a03cc0791d89023e378867b0016023a049c051190e176400f878e811f1dd476687a6810b002c3c5407983fe3ba203ac007093a1ea2010c2e300fa0204010807916d62dbc29e84ff16e90086171807500fa02045be853d004101e603e85010a062e4429e8ad680eb020c03e8b8d16e10146400849d0fa900e638e8072806300e40e3803100a212744d58007109209a452a4051838e00c44d486ef191600e45198d53147900e60e38031020a28fa018c039136e00c424e8039045e071c03389370a9e326c02f88f3001e08a40288aa8807300c40338039093a01d403b882d045e071c2a78c9b00be23cc007822900a221d203bc137026501d611781c700ce24442a78c9b00be23cc007822913aa014602985ec80730124018c22f038e019c018852900ea00e44cf891506e2017c0088711107d00e678e86ef0ce21bc429484cd0b7a08bc0ba80670072002c1148958807319ec6408d47203215a40918b4b08ce0ea40284031807200c403aca6b174a214a018c03900ce16fc2ea86f10dde19ec3388031121a18c448a4031838e08bc01d80390b7e17543778c8b045e014c50089bd15061b1c0184039845e138429680750072014c50189bf150a1b1c42d4039940226f454186c7007101d6537805314e1019e03a88d700ea01dc03388ef00ea014c03c8c890bb2014c2968abc80f3002c03a86f10cd201e400f852d133a3cac4f44079801601d40b7406780ee01d4572805315d214b47dc806680ef197c03a8f370ff101d603b81c700ea143427087c9000901de03b800b019a01dc28b882480ef002c66d80770dde001c3df89b680ef072c1de800e80eb08bc08e824e80d301a400740738112022c05f80c11b9d01963a78ada80ab019402a402d805a153c26f826d00e3150c493854680df192c162867280db1274497406b80161e42034cd57000d019e005800e80c735440034061893a003a02fc00b06b5017665e80fb1e51016e0e6815680b30dc414b40178b7a005a028c1a317c901361b880948097007c2ec4049893a001a023c01f19a5011618280438aae2ee2007c993007a00fc771800f131900f67a3803f0a9e326c2f68783007a263405e8f46807b264c01e8043131d00f601e803f132614a4771898c807b13f44b4803f04e61df44ca85c31326266437886ef0df619ec64586710d1a00f44ae8f0319ae158c0038387070a320480c81a101c207a201ec03f007a13f44c989990df61a343778c8b132a25a4139877d0f020c1467685630aca1cc41c3403d89fa264c4cc86ef191600f201fc993007e263c4ca804513223d1c379802303c6003c4c684a51d8a0884109808d1ebd01167a380450bd6003c4c685511931003e00781c6808b241c01f8783008e02f44c6898f1a9208045b08045003e16f42ea83cb106625f437d868d0df218044b489950f0225bc7af83cd1c7a046c646838511fe158c2b282c703821f5c098404792d2263c07b898d1e3a1bc437d867b0d1a25746a48b79000d00fe4838b55131a00fc4ae822f038e17044b48f8f00a62642021c0531e8d00fe4838b55131a1f6c4c8800f12d226542dd8f8e807b3a7c4ca400f89c21e0c0024007801e002c4b1800713462d5450b8a1d038e08bc798891900770dc42f68062801f28740078a17000e071c0058963134635546438f3103fe1bbc48c867105ba00ae7c68240801f1ecc2a8820b10dd001e0058963006e1ecc50e801f0056001c50b8fb91232154c01d86f10d9a19a4291830903fe169416e803d0b5a16ac2e7821706e210f414f89fd0932139450783cb1c7a0494007849303de20a404e403d8016258c50e802b000e285c01d86f10a4619a418482ef0b4a00f401b8a1d0016258c00f8fb912320b740ff803b0de21b343d98217087a07b44fe849909ca283c1e5846b1c7a07e409283c1062100f601b8a1d0056001c50b801f01ad00ee00f8cd3143d001e01b8a1d003e002c4b187ed1dae28640ff85bd000d00ae01b800b12c61ecc0158a17017a24b2015c11b006e28744fe89fb1d5a) (ReplayFast.packedGroup 6 0x2144374001803a0004235803c80031384005802d0062001401282170002009c0f7802d003a1c3c24c80090bda014c103803506220f5c23b82830ed600ba016c01d100600f2012c031003a07fc005801f00961bc436684ed079611e408d852300c10076000801d0a9e00e40e384e100490076019852d009e085c0ff822f00961bc436684e709963324000854f003a16d4236846b00e200b444f808900a10076019852d009e085c0ff822f00961bc436684ed0796139c2658cc91a923d0c23c800b00961bc4334821703fe007444f83910439013e00080330af200ea026ce3d001100ce02780010066019c02981c9009a1ef451e8a2f146e334c37886cd146618142ab8b49148e00d4048831080cf013c27087d1147200940e3403380ce280c019806a80cf0004027848b117e127c519404f80ce013c5034067809e01340368066806700cc117406d9536035c1148a9680cf013c005897880bb05a473b404f809a334c3778c8b009e0174005829b001d017666982f301523f1a027c0071e2227e2026c01f006100765008d5112e5000600580670002076c01f4001800201340e3804b0de2152c00585eb0cd2007c64c8217155e0172000c06700020072021c48d00110006021804d038e002c033804b0de2007c03d806d0002001c22b804e80030d5c33d832709c201f4000894480fb002c24b80091006001203dc04d00ce071c0418229123d01b602681c700961bdc2ff801f0b06155c03384e100f601b4050407b809a2ee40e34043809a071c005806700961bdc2ff801f1216020c484807b0086160a03dc00b007e115c481404d80ce013203ac15b00df3af4004404d924600c402586f10cd2007c005893500ba0ef4026800e80bb001c24e804e809b1d9c0268062809f2454292895e809b080c03a404794e628144e0806f12ed011653d826b0099010666c877e807b1264004403588d620a43e7844f002500ae0528a228033336c7d64009808e00ac0538035003209cc0278ac1014e00ac543805d00120064139804f006a292477789ce803300d400c8a111dc600f200cc03d006a011400c8ee30081011601a805d1dc6292201ec0350056029c027893c80332a1c2dd802b014e00647e38eff1e7e07fc0fa4019801200d400c8ee3139d006602e8009007a011454382f3006a00ac2bc8ee30fce0062022c035127e3b8c565403d85e600d45438009005613f463b826306ba07dc340867b03fe1c343438ec519da272c1c28387127a273c21f81a100fe01ea01aca8700620026004803d150e00d4025403d81ee00aa01ac6f10cd200ac2bc805d1492002c50880451309002603e8a87013a2a1c01580a700a616ec02e800715861f840048d49006a00f204ec04b0dde322c24e8d5314d101f602e8a468083002c4c2402b801600ac4c4805d14962a1c020804b0de2285402cc669008b0bcc0548306808301740158a4b13a22d545668a87008e170400589890fd6285400481c2805701745238a87008200ac0228fb9008e334c3778c8b0df602ac101807d00b2243c3b1891700eb334c37d868d0dde322c378867b0efe3bfc47f8ced070a0c140d282ab01c210fc2f84059950e011c015804519a61bc433d866900ea029c1b8854f053a027c016809d0106284c26b80591f5e1fda04ec02b150e011c66986f10cf619a402280a706e2027c37d86ef191601f44d0404580562a1c0238cd30df61a34378867b00ea002c02e80a712ce02741b8854f008a256c6bc8960808b011c0058a87010601144c3409d80ba002c4b38a8719a61bec3468f79120901060238b550016261402e8a4900562a1c50880411dfd00ae5438b5500ba007c2968a49139e1704015809d127900ae543801f16aa14b44e7800b130a017402382f104e600ac508407596aa002c02e8a8703fe01d42968a490146011a03ac1ff00ea02ae5438b551c3e33244e7804b0de219a46a88a1081472a1c2dd801f0a5a273c4c280a31e51017602e80ab158201747b380ab81562a1c0e3805d004902ae54381c7003e002c023877b0f56019c7e3876503fe1e3202ec075150e05c402385bb1d8a07fc6a5805c80f3155c2ac807881531bec34686f10cf60e1c1c28de706b9029e4e2839a814b0c9c11740a38cce19a464586870e661792020c5bb06f63bf47e38f3f0ac2010413a8654805714ac2dd802b14ae01ec36a80ed1b7501ee7c583a30e3219ca015c52b00561b547c583a30cea15f4671402b9b762fb4340857d0e1a272a00cc02b00320e1428080a2805716ec161802b054602941d18589021a10fc07081a100f502961138501048207fc58a402b9b7607dc33e81ff0cea00aa051c6890cea3e2a050cad900ce2512000c23d000204fc6dd409f83e623fa04ec2b50bad01f674f807c8137001c3258aa68067012c37886690066354204acd511aaa2692049c36b022e0e940ae83ba811f002c3d140858cd235447a3406380c6003a03ecf0319ae10fc178868d0cde180c1c283871e5232cc07081a100f9020e2ac830481032b7c033894a80130024096407f80123d4203ec0091cf901ee0048cf680f336641d6407580163d7a02ecf29139901460af80c2808f29fc564402580160012010c5c71dbd002602880250de2012c02387b9010a020401087a5190219f465e805117da009437885c10baa19cc80c80a10012))) (q (ReplayFast.packedGroup 5 0x9c005805d0032005c2a7805900a6012418480258cce322c69c8025093a354c01a402b80860cf2009c01b0025009e3e4816a80430f5c03581d2802701dc65f8012802f0c2c022400f80361b3a003c00f01020164005805d00a62d5402b8067099a005c00382f300423bd404b82ad0e0d008602b80530ab200fc0078073094a00ac255806f02b600840b5802c800f001c0318bb2801f014c5aa80670a96153c01f8057001e149c02c400f80b2002c007806900a208143d786d3164a001a007c5591766160c02384ab004e1b8c00d81e7001d009e01380308087032466f402789560012012c02700ca00b2003c00708ae0092011c03d02310076021802300e201b400e40819c4e011203fcc23165618840a88d05178901f600d86dd0b9e135c2a68099057601ac3fb406599023c0c131806480d3003c034879080f7022c004407983aa0592027c019061100ae0278027094e00aa03bc01b00850026249800880e31064004406d82ce0022035c41b001101a622b803680330bcc17880188093012401240398062127401c404b806e081401c40478906012a01ec169001100ce019849d007900fe01a849d007d0006000804680cf000405a4065800201e2031c0011419017600081c480b3000418a405780020eb2029c00105ad0146000834e809f00047b0404b80022a1a022c00111a900fe0008aac807b00045294039800224ca01bc00112ed00d60008a728067000451d403180022522016c00113b100ae0008abe804f000457540258002281200cc001134d001649c8001803200040028b550055001600c821703fe012c378800b0009008e2478008803f3f0c004401b88d6002200cc01906e23b8c0008a8d004a1fd42a7801b138e175c37886fb0cd219ec3468023012a07fc6bc89ba8037006400d83711d0a009c02b81ef011a17b43ed803506220f5c23b805d005d00665aa80250002006424e88570f363d2a00cc00116aa0064032802d003e1fd443989d300ee2a9a016c001198a009416485fd0bb1009600d80010f7500665aa802d16aa006c01180010f7615e45aa8001004a012c00c40238002023a00dc001003600c4019836b00721cf401e803715b6020402586f10cd2002c034811b0002250c01f80630cf62a3471e8f9102b60d8c13a80230466028201ec03100fa00e60b88030806700c400081711e9900c65aa80310002006c04089d3000e2a9c134887280631f1400085d70dde3d2c6458d530065006e000801b1dc61f142eb86ef191619c454580310066354c7a5403380021cd2018c0010136274a00dc00b0a9e00e400d402d80021fd2012c0590de100760908044800b) (q (ReplayFast.packedGroup 4 0x15fc002c047008a002c002800f00ba00043298ecf00a6004c0338049007e0dc4329801b0b8a001c00682c303fe360400e8263094a3582007c3710036000411588f30256049c18786c50045002e01c800f00160172007c05300ce08140088048800b005c0298013002a003c018805b0009003e00b804900a6019c005800f00c208140084017800200ec022400f80ce00d401b804b001b34ec007815b0e120032009c001006500466a88667191634ec0ad803f001b17142f384a5095e01ba003c6490082129425780748003011c022836b00361c3c00c800d004e1cb400384d700020084017400d807a04946bf4001802e002c013805d00b2003408d8001009e014c0128048800301140068011004e176c00080b70176332c0494001808a0034008811b00160064013801506d62d640ad800100c238c40244011803606140eb806f00560022006c007004e0064396801b008a0dac3878d7f08f201b41fd800d002206640eb823705b100462ed8df1051e1e1a006c01b08f21024022870f06d600646bf806d04a6009c39680150022005c00385e1002609bc0388079018a01547f781bd01d601642c0800c803301141b5801b0e1e001c00c811b08f21c5c1eb854f0026010c016802e80870dac01e801f11d600ac0c9402d85b609b410781a88033) (ReplayFast.packedGroup 2 0x47718004800301140028ec5000a0f6c00280470036002c05e8001000e013400184f1001a00a401e801f0012112c76e81911b42346405c80b705260af403e801500be01fa006c005008e006c005857e800f011c00d80070017021c03d4007824a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23195 : (runProg 6 (evenMask 217) (s23195,get4 s23195 0) p23195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h64 h76 h84 h93 h100 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23195 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4667 u112 112) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z871,(R (R Z5537 u93 93) u102 102),Z871,Z871⟩,⟨(R u100 Z1851 100),Z7293,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3337⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4892 u76 76) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5732 u102 102) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2214 u44 44),Z3596⟩,⟨⟨(R u1 Z392 1),(R Z5055 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z6738 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2620,Z3875⟩,⟨⟨(R u46 Z665 46),(R (R Z5389 u107 107) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6990 u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2897,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4744 u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R Z5574 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1928,Z7420,Z1928,Z1928⟩,Z3388⟩,⟨⟨(R u7 Z302 7),Z4944,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,(R Z5791 u107 107),Z1129,Z1129⟩,(R u62 (R u46 Z2368 46) 62),Z3647⟩,⟨⟨(R Z465 u42 42),(R Z5236 u102 102),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1338 u122 122),Z6786,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2663 u116 116),(R Z4020 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5423 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1653,Z7050,Z1653,Z1653⟩,(R u57 Z2939 57),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4819 u76 76) u93 93) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5620 u107 107),Z969,Z969⟩,⟨(R u71 Z2007 71),(R Z7568 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3472⟩,⟨⟨(R u71 Z326 71),Z4983,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5817 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2453 u107 107) u127 127),Z3753⟩,⟨⟨(R Z540 u76 76),(R Z5290 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1385,Z6888,Z1385,Z1385⟩,(R (R u117 Z2766 117) u125 125),(R Z4066 u93 93)⟩,⟨⟨Z764,(R (R Z5462 u102 102) u124 124),Z764,Z764⟩,⟨(R u65 Z1700 65),(R Z7109 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3022 57),(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4868 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5646 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u100 Z2075 100),(R (R Z7703 u31 31) u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3545⟩,⟨⟨(R u7 Z342 7),Z5030,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z5844 u112 112),Z1223,Z1223⟩,Z2560,Z3826⟩,⟨⟨Z620,(R Z5332 u93 93),Z620,Z620⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z6920,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,Z2834,(R Z4212 u102 102)⟩,⟨⟨Z811,Z5500,Z811,Z811⟩,⟨(R u100 Z1754 100),(R Z7213 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4621 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4682,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,(R (R (R Z5552 u93 93) u107 107) u112 112),Z884,Z884⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7308,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4897 u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R (R Z5737 u102 102) u112 112) u127 127),Z1108,Z1108⟩,Z2332,Z3616⟩,⟨⟨(R u65 Z418 65),Z5203,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6749,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2634,Z3883⟩,⟨⟨Z683,Z5394,Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7006 u31 31),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2908,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4750 u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R Z5584 u93 93) u124 124),Z932,Z932⟩,⟨(R u46 Z1942 46),(R (R Z7451 u28 28) u116 116),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3422⟩,⟨⟨(R u7 Z309 7),(R Z4951 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R Z5797 u107 107) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2404,Z3663⟩,⟨⟨(R u106 Z484 106),(R Z5260 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6808 u28 28),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,Z2668,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R u71 Z733 71),(R Z5434 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1657,Z7057,Z1657,Z1657⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4831 u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),Z5626,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2016 71),(R Z7590 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3500⟩,⟨⟨(R u71 Z330 71),(R Z4990 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R (R Z5822 u112 112) u127 127),Z1197,Z1197⟩,(R (R Z2479 u44 44) u64 64),Z3763⟩,⟨⟨(R Z545 u107 107),(R (R Z5296 u112 112) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1389,(R Z6892 u31 31),Z1389,Z1389⟩,(R (R u117 Z2771 117) u125 125),Z4092⟩,⟨⟨Z774,(R (R Z5479 u107 107) u124 124),Z774,Z774⟩,⟨Z1706,(R Z7134 u28 28),Z1706,Z1706⟩,(R u57 Z3032 57),(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5717 u102 102) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2099 57),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3564⟩,⟨⟨(R u71 Z362 71),(R Z5035 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1227 84),(R (R Z5851 u112 112) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2584 u58 58),Z3833⟩,⟨⟨Z632,(R Z5345 u112 112),Z632,Z632⟩,⟨(R u126 Z1541 126),(R Z6957 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2850,(R Z4228 u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z5507 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u36 36),Z7220,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4702 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R Z5560 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R Z7334 u31 31),Z1893,Z1893⟩,Z3359⟩,⟨⟨Z269,(R Z4926 u102 102),Z269,Z269⟩,⟨Z1119,(R (R Z5742 u102 102) u127 127),Z1119,Z1119⟩,(R (R Z2345 u110 110) u125 125),Z3632⟩,⟨⟨(R u65 Z427 65),(R Z5215 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z6755 u31 31),Z1317,Z1317⟩,Z2655,(R Z3971 u127 127)⟩,⟨⟨(R Z700 u110 110),(R Z5400 u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1638,Z7021,Z1638,Z1638⟩,Z2920,(R Z4334 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R Z4788 u76 76) u102 102),Z35,Z35⟩,⟨(R Z942 u20 20),(R Z5600 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),(R Z7486 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3428⟩,⟨⟨(R u7 Z317 7),Z4963,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5802 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2418,Z3690⟩,⟨⟨Z497,(R Z5265 u102 102),Z497,Z497⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6845 u28 28),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R (R Z2691 u20 20) u36 36),(R Z4038 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5440,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z7071,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2961 121),(R (R Z4395 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4837 u76 76) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5635 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2022 71),(R (R Z7595 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3517⟩,⟨⟨Z334,(R Z5007 u102 102),Z334,Z334⟩,⟨(R Z1207 u20 20),(R Z5830 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u121 (R u117 Z2538 117) 121),Z3780⟩,⟨⟨Z557,(R Z5305 u124 124),Z557,Z557⟩,⟨Z1393,Z6896,Z1393,Z1393⟩,(R u126 Z2809 126),Z4100⟩,⟨⟨Z780,Z5485,Z780,Z780⟩,⟨(R Z1735 u36 36),Z7188,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4544 u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4882 u76 76) u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1070 u93 93),(R (R Z5722 u102 102) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2126 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3572⟩,⟨⟨(R u71 Z366 71),(R (R Z5040 u112 112) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z5860 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2605,Z3859⟩,⟨⟨(R Z650 u93 93),(R Z5367 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1546 126),Z6965,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2858,(R Z4259 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5516 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1792 100),(R Z7254 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z3318,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4730 u124 124) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R (R Z5567 u93 93) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1911 117),(R (R Z7360 u28 28) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3382⟩,⟨⟨Z294,(R Z4935 u124 124),Z294,Z294⟩,⟨Z1125,(R (R Z5750 u102 102) u124 124),Z1125,Z1125⟩,(R u62 (R u46 Z2356 46) 62),Z3641⟩,⟨⟨Z436,(R (R Z5228 u93 93) u112 112),Z436,Z436⟩,⟨Z1328,(R Z6762 u116 116),Z1328,Z1328⟩,Z2659,(R Z3990 u76 76)⟩,⟨⟨(R Z704 u110 110),(R Z5411 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1646,Z7040,Z1646,Z1646⟩,(R Z2927 u116 116),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4807 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z5605 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1993 7),(R Z7513 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3443⟩,⟨⟨(R u71 Z321 71),(R Z4973 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5810 u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2449 u107 107) u112 112),Z3716⟩,⟨⟨Z514,(R (R Z5283 u107 107) u124 124),Z514,Z514⟩,⟨Z1375,Z6884,Z1375,Z1375⟩,(R u117 Z2757 117),Z4059⟩,⟨⟨(R u71 Z749 71),(R (R Z5457 u102 102) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z7079,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3018,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4854 u76 76) u102 102),Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5641 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2052 u36 36),(R Z7649 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3524⟩,⟨⟨(R u7 Z338 7),(R (R Z5022 u107 107) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,(R Z5838 u112 112),Z1217,Z1217⟩,(R u121 Z2547 121),Z3799⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5316 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),Z6901,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2830,Z4191⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5492 u112 112) u124 124),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u100 Z1741 100),Z7195,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1082,(R Z5727 u102 102),Z1082,Z1082⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z7768 u28 28) u116 116),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3589⟩,⟨⟨(R u71 Z370 71),(R Z5045 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R (R Z5868 u124 124) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2611 u122 122),Z3863⟩,⟨⟨Z654,(R (R Z5372 u102 102) u127 127),Z654,Z654⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6973 u31 31),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2878,(R Z4272 u102 102)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5533 u93 93) u102 102) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1845 100),(R (R Z7263 u31 31) u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3326,(R Z4655 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4668 u112 112) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R (R Z5539 u93 93) u102 102),Z873,Z873⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7295,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z3339⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4893 u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5733 u102 102) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2295,Z3613⟩,⟨⟨(R u1 Z398 1),(R Z5197 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),Z6743,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2623,Z3880⟩,⟨⟨(R u46 Z667 46),(R Z5390 u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1606,(R Z6995 u28 28),Z1606,Z1606⟩,(R (R Z2899 u54 54) u64 64),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4745 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R (R Z5576 u93 93) u127 127),Z907,Z907⟩,⟨(R u46 Z1935 46),(R (R Z7444 u28 28) u31 31),(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3390⟩,⟨⟨(R u7 Z304 7),(R Z4945 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5793 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u46 (R Z2370 u42 42) 46),Z3649⟩,⟨⟨Z472,(R Z5240 u112 112),Z472,Z472⟩,⟨(R Z1339 u122 122),Z6788,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2664 u116 116),(R (R Z4021 u76 76) u112 112)⟩,⟨⟨(R u7 Z716 7),(R (R Z5424 u93 93) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R Z7051 u116 116),Z1654,Z1654⟩,(R u57 Z2941 57),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4820 u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R Z5622 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2010 71),(R Z7578 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3491⟩,⟨⟨(R u71 Z327 71),(R Z4984 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5818 u112 112),Z1182,Z1182⟩,(R u46 Z2458 46),Z3754⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5292 u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1386,Z6889,Z1386,Z1386⟩,(R (R u117 Z2767 117) u125 125),(R Z4068 u93 93)⟩,⟨⟨Z769,(R (R Z5463 u102 102) u127 127),Z769,Z769⟩,⟨(R u65 Z1701 65),(R Z7119 u31 31),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3029 57),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5650 u124 124),Z1023,Z1023⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7735 u28 28) u31 31),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3546⟩,⟨⟨(R u7 Z343 7),Z5031,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,(R (R Z5845 u112 112) u124 124),Z1224,Z1224⟩,Z2576,Z3827⟩,⟨⟨Z621,(R (R Z5333 u93 93) u112 112),Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),Z6921,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2842,Z4221⟩,⟨⟨(R u1 Z814 1),(R Z5501 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1758 106),(R Z7217 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R Z3232 u61 61) u64 64),(R Z4622 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4686 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R (R Z5553 u93 93) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7309,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4901 u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z5738 u102 102),Z1112,Z1112⟩,Z2336,Z3617⟩,⟨⟨(R u65 Z421 65),(R Z5207 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6751,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2635,Z3884⟩,⟨⟨Z689,(R Z5396 u127 127),Z689,Z689⟩,⟨Z1634,(R (R Z7007 u31 31) u116 116),Z1634,Z1634⟩,Z2912,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4773 u76 76) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R Z5585 u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R Z7458 u31 31),Z1977,Z1977⟩,Z3424⟩,⟨⟨(R u7 Z314 7),(R Z4955 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5799 u107 107) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2407,Z3665⟩,⟨⟨(R u106 Z485 106),(R (R Z5261 u102 102) u112 112),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z6839 u28 28) u31 31),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2671,(R Z4026 u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5436 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1658,Z7068,Z1658,Z1658⟩,(R u121 Z2955 121),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4832 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),Z5629,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2018 71),(R Z7591 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3501⟩,⟨⟨(R u71 Z331 71),(R Z5004 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1202,Z5823,Z1202,Z1202⟩,Z2507,Z3775⟩,⟨⟨Z547,(R (R Z5297 u112 112) u127 127),Z547,Z547⟩,⟨Z1390,Z6893,Z1390,Z1390⟩,(R u126 (R u117 Z2800 117) 126),(R Z4094 u112 112)⟩,⟨⟨Z775,(R (R Z5480 u107 107) u127 127),Z775,Z775⟩,⟨Z1712,(R (R Z7135 u28 28) u116 116),Z1712,Z1712⟩,(R u57 Z3033 57),(R (R Z4528 u102 102) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4875 u76 76) u107 107) u127 127),Z141,Z141⟩,⟨(R u117 Z1053 117),(R (R (R Z5718 u102 102) u107 107) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7740 u28 28) u31 31),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3566⟩,⟨⟨(R u71 Z363 71),(R Z5036 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1228,Z1228⟩,(R (R Z2585 u54 54) u58 58),Z3835⟩,⟨⟨(R Z646 u93 93),(R (R Z5364 u102 102) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1542 126),Z6959,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u117 Z2852 117),(R Z4246 u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5508 u124 124) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),(R (R Z7248 u28 28) u31 31),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z3305 126),Z4637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4706 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R Z5561 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1894 u53 53),(R (R Z7353 u28 28) u31 31),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3373⟩,⟨⟨Z270,(R Z4928 u107 107),Z270,Z270⟩,⟨Z1121,(R Z5744 u102 102),Z1121,Z1121⟩,(R (R Z2346 u110 110) u125 125),Z3633⟩,⟨⟨(R u65 Z428 65),Z5217,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,Z6757,Z1320,Z1320⟩,Z2656,(R Z3974 u76 76)⟩,⟨⟨(R Z701 u110 110),(R (R Z5401 u112 112) u124 124),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1640,(R Z7025 u116 116),Z1640,Z1640⟩,Z2924,Z4340⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4792 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z944 84),(R (R Z5601 u102 102) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1987 7),(R Z7491 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3430⟩,⟨⟨(R u71 Z318 71),(R (R Z4968 u93 93) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5804 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2423,Z3691⟩,⟨⟨Z499,(R (R Z5266 u102 102) u124 124),Z499,Z499⟩,⟨Z1372,(R (R Z6846 u28 28) u116 116),Z1372,Z1372⟩,(R u117 Z2746 117),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z5441 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z7072 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2962 121),(R (R Z4396 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R (R Z5636 u112 112) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R Z7596 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3519⟩,⟨⟨(R u7 Z335 7),(R Z5009 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R Z5831 u127 127),Z1212,Z1212⟩,(R u121 Z2541 121),Z3783⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5306 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1421,Z6898,Z1421,Z1421⟩,(R u126 Z2813 126),Z4102⟩,⟨⟨Z783,(R Z5488 u112 112),Z783,Z783⟩,⟨(R (R Z1736 u36 36) u42 42),Z7189,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4546 u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4883 u76 76) u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1076,(R (R (R Z5723 u102 102) u107 107) u124 124),Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3574⟩,⟨⟨(R u71 Z367 71),(R (R Z5041 u112 112) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R Z5861 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2607 u116 116) u122 122),Z3860⟩,⟨⟨(R Z651 u93 93),(R Z5368 u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1584,(R Z6969 u116 116),Z1584,Z1584⟩,(R u117 Z2863 117),(R Z4260 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5518 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),(R (R Z7255 u28 28) u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z3319,(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4731 u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),(R (R Z5569 u93 93) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1914 117),(R Z7367 u31 31),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3384⟩,⟨⟨(R Z295 u102 102),(R Z4936 u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1126,(R (R Z5751 u102 102) u127 127),Z1126,Z1126⟩,(R u62 (R u46 Z2358 46) 62),Z3642⟩,⟨⟨Z440,(R Z5230 u93 93),Z440,Z440⟩,⟨Z1331,Z6780,Z1331,Z1331⟩,(R Z2660 u116 116),(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z705,(R Z5415 u124 124),Z705,Z705⟩,⟨Z1649,Z7042,Z1649,Z1649⟩,Z2928,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4811 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R (R Z5606 u102 102) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1995 7),(R Z7520 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3446⟩,⟨⟨(R u71 Z322 71),(R Z4974 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5814 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3749⟩,⟨⟨Z515,(R Z5285 u112 112),Z515,Z515⟩,⟨Z1378,Z6885,Z1378,Z1378⟩,(R u117 Z2758 117),Z4060⟩,⟨⟨(R u71 Z751 71),(R Z5458 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z7080 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3019 57),(R Z4426 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4856 u76 76) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5642 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2053 u36 36),(R (R Z7650 u28 28) u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3528⟩,⟨⟨(R u7 Z339 7),(R Z5023 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),(R Z5840 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2548 121),Z3818⟩,⟨⟨Z599,Z5319,Z599,Z599⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z6907 u28 28),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2831,Z4195⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5493 u112 112) u127 127),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u106 Z1746 106),Z7197,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u126 Z3201 126),(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4888 u76 76) u112 112) u127 127),Z194,Z194⟩,⟨Z1088,(R Z5729 u102 102),Z1088,Z1088⟩,⟨Z2207,(R (R Z7780 u31 31) u116 116),Z2207,Z2207⟩,Z3591⟩,⟨⟨Z386,(R Z5046 u127 127),Z386,Z386⟩,⟨(R u121 Z1270 121),(R (R Z5872 u124 124) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2612 u116 116) u122 122),Z3864⟩,⟨⟨(R u46 Z656 46),(R Z5382 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6975,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2884,Z4284⟩,⟨⟨(R u65 Z856 65),(R (R Z5534 u93 93) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7276 u116 116),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z3327,(R Z4662 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4670 u112 112) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R (R Z5540 u93 93) u102 102) u124 124),Z882,Z882⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7296,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z3341⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4895 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5735 u102 102) u112 112),Z1103,Z1103⟩,(R u46 Z2299 46),Z3614⟩,⟨⟨(R u1 Z405 1),Z5200,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,Z6745,Z1288,Z1288⟩,Z2629,Z3881⟩,⟨⟨Z679,Z5391,Z679,Z679⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z6998 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R (R Z2900 u54 54) u64 64),Z4291⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4746 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R Z5578 u93 93),Z915,Z915⟩,⟨Z1937,(R Z7446 u28 28),Z1937,Z1937⟩,Z3413⟩,⟨⟨(R u7 Z305 7),Z4946,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z5794 u107 107) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2401,Z3651⟩,⟨⟨(R u106 Z473 106),(R Z5245 u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1340 u122 122),Z6790,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2665,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z5425 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,Z7054,Z1655,Z1655⟩,(R u57 Z2946 57),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4823 u76 76) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R (R Z5624 u107 107) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2012 71),(R (R Z7588 u28 28) u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3495⟩,⟨⟨(R u71 Z328 71),Z4985,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,(R Z5820 u112 112),Z1184,Z1184⟩,Z2463,Z3756⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5293 u112 112),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1387,Z6890,Z1387,Z1387⟩,(R (R u117 Z2769 117) u125 125),(R Z4080 u102 102)⟩,⟨⟨Z770,(R (R Z5474 u107 107) u112 112),Z770,Z770⟩,⟨(R u65 Z1703 65),(R (R Z7128 u28 28) u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3030 57),(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4870 u76 76) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,(R Z5651 u127 127),Z1028,Z1028⟩,⟨Z2083,(R (R Z7736 u28 28) u31 31),Z2083,Z2083⟩,Z3550⟩,⟨⟨(R u7 Z344 7),Z5033,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),(R (R Z5846 u112 112) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2581 u54 54) u58 58),Z3829⟩,⟨⟨Z626,(R Z5341 u102 102),Z626,Z626⟩,⟨(R (R Z1473 u31 31) u61 61),Z6934,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,Z2843,Z4224⟩,⟨⟨(R u1 Z817 1),(R Z5502 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z7218 u31 31),Z1765,Z1765⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4624 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4691 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5557 u93 93) u107 107) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7322 u28 28),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z3355⟩,⟨⟨Z267,(R (R Z4902 u76 76) u127 127),Z267,Z267⟩,⟨Z1114,(R Z5740 u102 102),Z1114,Z1114⟩,(R (R Z2342 u110 110) u125 125),Z3619⟩,⟨⟨(R u65 Z422 65),(R Z5211 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6753,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2651,Z3886⟩,⟨⟨Z690,(R Z5397 u112 112),Z690,Z690⟩,⟨Z1635,Z7016,Z1635,Z1635⟩,Z2913,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4777 u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5586 u93 93) u124 124) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z7459 u31 31) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3425⟩,⟨⟨(R u7 Z315 7),(R Z4959 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2411,Z3670⟩,⟨⟨(R u106 Z486 106),(R Z5262 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6841 u28 28),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2677,(R Z4028 u76 76)⟩,⟨⟨(R u71 Z739 71),Z5437,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z7069,Z1659,Z1659⟩,(R u121 Z2956 121),(R (R Z4393 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4833 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R Z5632 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2019 71),(R Z7592 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3505⟩,⟨⟨(R u71 Z332 71),(R (R Z5005 u102 102) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),Z5825,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 Z2509 57),Z3776⟩,⟨⟨Z548,(R Z5301 u124 124),Z548,Z548⟩,⟨Z1391,Z6894,Z1391,Z1391⟩,(R u126 (R u117 Z2803 117) 126),(R Z4096 u112 112)⟩,⟨⟨Z777,(R Z5481 u112 112),Z777,Z777⟩,⟨Z1718,Z7155,Z1718,Z1718⟩,(R u57 Z3034 57),(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4876 u76 76) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1056 117),(R (R Z5719 u102 102) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7752 u28 28) u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3568⟩,⟨⟨(R u71 Z364 71),(R Z5037 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,(R Z5855 u124 124),Z1232,Z1232⟩,(R (R Z2586 u54 54) u58 58),Z3854⟩,⟨⟨Z647,(R Z5365 u102 102),Z647,Z647⟩,⟨(R u126 Z1544 126),(R Z6961 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u117 Z2854 117),(R Z4251 u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5510 u93 93) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u36 36),(R Z7250 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R Z3315 u112 112) u124 124) u127 127),(R Z4644 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4722 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5563 u93 93),Z895,Z895⟩,⟨(R Z1897 u53 53),(R Z7356 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3375⟩,⟨⟨Z287,Z4929,Z287,Z287⟩,⟨Z1123,(R (R Z5745 u102 102) u124 124),Z1123,Z1123⟩,(R Z2347 u125 125),Z3635⟩,⟨⟨(R u65 Z430 65),(R (R Z5224 u93 93) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z6759,Z1322,Z1322⟩,Z2657,(R Z3982 u76 76)⟩,⟨⟨(R Z702 u110 110),(R (R Z5402 u112 112) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1641,(R Z7034 u116 116),Z1641,Z1641⟩,(R Z2925 u116 116),(R Z4341 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4802 u76 76) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z5602 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1990 7),(R Z7503 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3437⟩,⟨⟨(R u71 Z319 71),(R Z4971 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z5806 u107 107) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2425,Z3692⟩,⟨⟨Z500,(R (R Z5267 u102 102) u127 127),Z500,Z500⟩,⟨Z1373,(R Z6853 u31 31),Z1373,Z1373⟩,(R u117 Z2748 117),(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5442 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z7075,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2963 121),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4852 u76 76) u102 102) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R (R Z5637 u112 112) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2030,(R Z7634 u31 31),Z2030,Z2030⟩,Z3521⟩,⟨⟨(R u7 Z336 7),(R (R Z5010 u102 102) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),(R Z5836 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2542 121),Z3784⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5310 u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z6899 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u126 Z2816 126),Z4110⟩,⟨⟨Z787,(R Z5489 u112 112),Z787,Z787⟩,⟨(R (R Z1738 u36 36) u42 42),Z7191,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4547 u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4884 u76 76) u112 112),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1077,(R (R Z5725 u102 102) u112 112),Z1077,Z1077⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z7766 u28 28) u116 116),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3575⟩,⟨⟨(R u71 Z368 71),Z5042,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R (R Z5862 u124 124) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2608 u116 116) u122 122),Z3861⟩,⟨⟨Z652,(R Z5370 u102 102),Z652,Z652⟩,⟨Z1585,Z6970,Z1585,Z1585⟩,(R u117 Z2864 117),Z4263⟩,⟨⟨(R u65 Z851 65),(R (R Z5519 u93 93) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1797 100),(R Z7258 u31 31),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3321,(R Z4653 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4734 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1919 u102 102),(R Z7395 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3385⟩,⟨⟨(R Z296 u102 102),(R Z4938 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1127,(R (R (R Z5752 u102 102) u124 124) u127 127),Z1127,Z1127⟩,(R u62 (R u46 Z2362 46) 62),Z3644⟩,⟨⟨Z452,(R (R Z5233 u93 93) u124 124),Z452,Z452⟩,⟨(R Z1336 u122 122),Z6782,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2661 u116 116),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5416 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1651,(R Z7043 u28 28),Z1651,Z1651⟩,(R Z2929 u116 116),Z4347⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4812 u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R Z5607 u102 102) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1996 7),(R Z7528 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3469⟩,⟨⟨(R u71 Z324 71),(R Z4976 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5815 u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2451 u112 112) u127 127),Z3750⟩,⟨⟨Z519,Z5286,Z519,Z519⟩,⟨Z1381,Z6886,Z1381,Z1381⟩,(R u117 Z2761 117),Z4062⟩,⟨⟨Z754,(R Z5459 u102 102),Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z7097 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3020 57),(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5644,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2055 u36 36),(R (R Z7658 u31 31) u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3531⟩,⟨⟨(R u7 Z340 7),(R Z5026 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),(R (R Z5841 u112 112) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 (R u117 Z2550 117) 121),Z3823⟩,⟨⟨Z609,(R Z5320 u112 112),Z609,Z609⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6917,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,Z2832,(R Z4199 u93 93)⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5496,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z7199,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R u126 Z3203 126),(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5730 u102 102) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2212 u44 44),(R (R Z7794 u31 31) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3593⟩,⟨⟨Z387,(R Z5049 u124 124),Z387,Z387⟩,⟨(R u121 Z1271 121),Z6713,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2613,Z3866⟩,⟨⟨Z657,(R (R Z5383 u107 107) u112 112),Z657,Z657⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6980 u116 116),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2885,(R Z4285 u112 112)⟩,⟨⟨Z859,(R (R (R Z5535 u93 93) u102 102) u112 112),Z859,Z859⟩,⟨(R u100 Z1848 100),Z7277,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3333,(R (R Z4665 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4674,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,(R (R (R Z5541 u93 93) u102 102) u127 127),Z883,Z883⟩,⟨(R u100 Z1857 100),(R Z7305 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4896 u76 76) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R (R Z5736 u102 102) u112 112) u124 124),Z1105,Z1105⟩,Z2310,Z3615⟩,⟨⟨(R u65 Z415 65),(R Z5201 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6746 u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2632,Z3882⟩,⟨⟨Z680,Z5392,Z680,Z680⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z6999 u28 28) u116 116),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R (R Z2904 u54 54) u64 64),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4748 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5579 u93 93) u124 124),Z917,Z917⟩,⟨(R u46 Z1939 46),(R Z7450 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3415⟩,⟨⟨(R u7 Z306 7),Z4947,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5796 u107 107) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2402,Z3661⟩,⟨⟨(R u106 Z476 106),(R (R Z5259 u102 102) u107 107),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1341,(R Z6791 u116 116),Z1341,Z1341⟩,Z2667,(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R u7 Z723 7),(R (R Z5429 u93 93) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,Z7056,Z1656,Z1656⟩,(R u57 Z2947 57),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z5625 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2013 71),(R Z7589 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3498⟩,⟨⟨(R u71 Z329 71),Z4986,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1196,(R (R Z5821 u112 112) u124 124),Z1196,Z1196⟩,(R u46 Z2469 46),Z3762⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5295 u112 112),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1388,(R Z6891 u28 28),Z1388,Z1388⟩,(R (R u117 Z2770 117) u125 125),(R Z4086 u107 107)⟩,⟨⟨Z771,(R Z5475 u107 107),Z771,Z771⟩,⟨(R u65 Z1704 65),(R Z7132 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3031 57),(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4871 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5652 u124 124) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2095 57),(R (R Z7738 u28 28) u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3563⟩,⟨⟨(R u71 Z361 71),(R Z5034 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),(R (R Z5850 u112 112) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2582 u54 54) u58 58),Z3830⟩,⟨⟨Z629,Z5344,Z629,Z629⟩,⟨(R u126 Z1539 126),(R Z6950 u31 31),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2848 u53 53),(R Z4225 u112 112)⟩,⟨⟨(R u1 Z819 1),(R Z5506 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1779,Z7219,Z1779,Z1779⟩,(R (R (R Z3234 u31 31) u61 61) u64 64),Z4625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4698,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R Z5559 u93 93) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z7333 u28 28),Z1871,Z1871⟩,Z3357⟩,⟨⟨Z268,(R (R (R Z4903 u76 76) u124 124) u127 127),Z268,Z268⟩,⟨Z1118,(R (R Z5741 u102 102) u124 124),Z1118,Z1118⟩,(R (R Z2344 u110 110) u125 125),Z3620⟩,⟨⟨(R u65 Z424 65),Z5214,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R Z6754 u28 28),Z1316,Z1316⟩,Z2652,(R Z3947 u112 112)⟩,⟨⟨Z692,(R Z5398 u112 112),Z692,Z692⟩,⟨Z1637,(R Z7020 u116 116),Z1637,Z1637⟩,Z2914,Z4319⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4783 u76 76) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R (R Z5599 u102 102) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1984 7),Z7471,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3427⟩,⟨⟨(R u7 Z316 7),Z4960,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2413,Z3689⟩,⟨⟨(R Z487 u76 76),(R Z5263 u102 102),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1365 u28 28),(R Z6843 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2689 u20 20) u36 36),(R Z4030 u76 76)⟩,⟨⟨(R u71 Z740 71),Z5438,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z7070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2957 121),(R (R Z4394 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4835 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R Z5633 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2021 71),(R Z7594 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3506⟩,⟨⟨(R u71 Z333 71),(R Z5006 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),(R Z5827 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2535 121),Z3778⟩,⟨⟨Z551,(R Z5302 u127 127),Z551,Z551⟩,⟨Z1392,Z6895,Z1392,Z1392⟩,(R u126 (R u117 Z2807 117) 126),Z4098⟩,⟨⟨Z779,Z5482,Z779,Z779⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z7179 u31 31),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u121 Z3059 121),(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4878 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u117 Z1062 117),(R (R Z5720 u102 102) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7753 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3570⟩,⟨⟨(R u71 Z365 71),(R Z5039 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5856 u127 127),Z1235,Z1235⟩,Z2596,Z3858⟩,⟨⟨(R Z649 u93 93),(R (R Z5366 u102 102) u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1545 126),Z6964,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u117 Z2855 117),Z4255⟩,⟨⟨(R u65 Z845 65),(R (R Z5514 u93 93) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z7252 u28 28),Z1791,Z1791⟩,Z3317,(R Z4649 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4729 u124 124) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R (R Z5566 u93 93) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 Z1909 117),(R Z7359 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3380⟩,⟨⟨Z290,(R Z4930 u112 112),Z290,Z290⟩,⟨Z1124,(R (R Z5746 u102 102) u127 127),Z1124,Z1124⟩,(R u62 (R u46 Z2351 46) 62),Z3639⟩,⟨⟨(R u65 Z431 65),(R Z5227 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,Z6761,Z1326,Z1326⟩,Z2658,(R Z3988 u76 76)⟩,⟨⟨(R Z703 u110 110),(R Z5410 u124 124),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1642,(R Z7036 u116 116),Z1642,Z1642⟩,(R Z2926 u116 116),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4806 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z5603 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1992 7),(R Z7510 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3441⟩,⟨⟨(R u71 Z320 71),(R (R Z4972 u93 93) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5809 u107 107) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3696⟩,⟨⟨Z503,(R (R Z5278 u107 107) u112 112),Z503,Z503⟩,⟨Z1374,(R Z6881 u116 116),Z1374,Z1374⟩,(R u117 Z2749 117),Z4057⟩,⟨⟨(R u71 Z748 71),(R Z5456 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z7077,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4414 u93 93) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z4853 u76 76) u102 102),Z87,Z87⟩,⟨(R u84 Z1017 84),Z5638,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2044,(R Z7641 u116 116),Z2044,Z2044⟩,Z3522⟩,⟨⟨(R u7 Z337 7),(R (R Z5011 u102 102) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),(R (R Z5837 u124 124) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 (R u117 Z2544 117) 121),Z3787⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5312 u124 124) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),Z6900,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2825,(R Z4114 u124 124)⟩,⟨⟨Z798,(R Z5491 u112 112),Z798,Z798⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z7192 u28 28),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4550 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4886 u76 76) u112 112),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1079,(R Z5726 u102 102),Z1079,Z1079⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7767 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3579⟩,⟨⟨(R u71 Z369 71),Z5044,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z5867 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2610 u116 116) u122 122),Z3862⟩,⟨⟨Z653,(R (R Z5371 u102 102) u124 124),Z653,Z653⟩,⟨(R Z1600 u93 93),(R Z6972 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2876 u127 127),(R Z4271 u102 102)⟩,⟨⟨(R u65 Z853 65),(R (R Z5520 u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z7262 u31 31),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3322,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4743 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5571 u93 93) u112 112) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1925,(R Z7413 u28 28),Z1925,Z1925⟩,Z3386⟩,⟨⟨(R Z298 u102 102),(R Z4941 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1128,(R Z5790 u107 107),Z1128,Z1128⟩,(R u62 (R u46 Z2364 46) 62),Z3645⟩,⟨⟨(R Z462 u42 42),(R (R Z5234 u93 93) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1337 u122 122),(R Z6783 u28 28),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z2662 u116 116),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z5420 u93 93) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,Z7048,Z1652,Z1652⟩,(R Z2930 u116 116),Z4359⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4815 u76 76) u93 93) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R (R Z5618 u107 107) u112 112),Z961,Z961⟩,⟨(R u7 Z1997 7),(R (R Z7529 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3471⟩,⟨⟨(R u71 Z325 71),(R Z4980 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3752⟩,⟨⟨Z531,Z5287,Z531,Z531⟩,⟨Z1384,Z6887,Z1384,Z1384⟩,(R u117 Z2764 117),Z4064⟩,⟨⟨Z758,(R Z5461 u102 102),Z758,Z758⟩,⟨(R u65 Z1698 65),Z7104,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3021 57),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4858 u76 76) u102 102) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5645 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u100 Z2062 100),(R (R Z7688 u28 28) u31 31),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3534⟩,⟨⟨(R u7 Z341 7),(R Z5029 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R (R Z5842 u112 112) u127 127),Z1222,Z1222⟩,(R u121 (R u117 Z2551 117) 121),Z3825⟩,⟨⟨Z615,(R (R Z5329 u93 93) u102 102),Z615,Z615⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6918,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,Z2833,(R Z4210 u102 102)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5498 u127 127),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z7200 u116 116),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u126 Z3208 126),(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4891 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5731 u102 102) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2213 u44 44),Z3594⟩,⟨⟨(R u1 Z389 1),(R Z5054 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6737,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2619,Z3868⟩,⟨⟨Z663,(R Z5384 u107 107),Z663,Z663⟩,⟨(R Z1604 u127 127),(R Z6983 u31 31),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2888,(R Z4286 u112 112)⟩,⟨⟨Z864,(R (R Z5536 u93 93) u102 102),Z864,Z864⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z7285 u116 116),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z3335,(R (R Z4666 u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23195 ok23195)
