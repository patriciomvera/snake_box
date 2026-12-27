import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s36495 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 15033876534) (lf 2617548835) (lf 2617548835)) (node (lf 5570601027) (lf 8855401035659521736776) (lf 5570601027) (lf 5570601027)) (node (lf 1892553) (lf 93467883945996) (lf 1892553) (lf 1892553))) (node (node (lf 10268778629) (lf 11543863340) (lf 10268778629) (lf 10268778629)) (node (lf 1368201) (lf 131956831289446) (lf 1368201) (lf 1368201)) (node (lf 12101460473106039078920) (lf 1117021358905032810) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 202317723713584) (lf 91270471270436) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1543675923) (lf 1026930675263766600) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 864790088797077556) (lf 16040452267) (lf 16040452267)) (node (lf 729157) (lf 1130534358689366042) (lf 729157) (lf 729157)) (node (lf 2007277) (lf 130856380121176) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421454868) (lf 864774699795087384) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512780695877238806) (lf 900825483422728250) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123159933796510) (lf 16443441240) (lf 123159933796510) (lf 123159933796510)) (lf 3277089))) (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 16643981370) (lf 1351717) (lf 1351717)) (node (lf 55530236715075) (lf 8855491107652069310536) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307900334283) (lf 87970862596116) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1155085) (lf 15301959780) (lf 1155085) (lf 1155085)) (node (lf 129204361715875) (lf 819749694074175532) (lf 129204361715875) (lf 129204361715875)) (node (lf 12175328513094792527882) (lf 134699301863432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007219) (lf 972867685371740196) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 15033491582) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 1117012566435889204) (lf 12953460911) (lf 12953460911)) (node (lf 16577667287) (lf 1130507971080994852) (lf 16577667287) (lf 16577667287)) (lf 3162371)) (node (node (lf 972865490711134344) (lf 1053965468308422680) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414164371814629402) (lf 1080981565829988410) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459491) (lf 1130514570432561222) (lf 7181459491) (lf 7181459491)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 126457259802696) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 1080981566769725526) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 8781505944386189901844) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 1138814) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 129755929673868) (lf 1130534357749841932) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523817079) (lf 108863060230186) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 15033630744) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 7379562420672666271798) (lf 3959857203) (lf 3959857203)) (node (lf 48934106505241) (lf 137999850012710) (lf 48934106505241) (lf 48934106505241)) (lf 3178761)) (node (node (lf 4228112407) (lf 98967589650476) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148511) (lf 128651317035066) (lf 34638576148511) (lf 34638576148511)) (node (lf 195719848296484) (lf 7969669054559328321544) (lf 195719848296484) (lf 195719848296484)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 15705260138) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 1080990369439416422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110620845065368920025317422) (lf 6125039693076896153626) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8855473077860397006892) (lf 3288719403) (lf 3288719403)) (node (lf 1513254010252492816) (lf 1103490770423824406) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1117028512710705334) (lf 12751339582) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6715326495144419672198) (lf 7896026202248525037592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387137825643986964) (lf 8855401025763917086774) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867454570648) (lf 1130507971886301232) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293455)) (node (node (lf 1297071879269629968) (lf 105565196386356) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1441187619047604256) (lf 123158188245056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577847527) (lf 7231979435594699227144) (lf 16577847527) (lf 16577847527)) (lf 3522881)))) (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 131953610063926) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 1080983770759037000) (lf 13356277955) (lf 13356277955)) (node (lf 1876169) (lf 7969786150348663422988) (lf 1876169) (lf 1876169))) (node (node (lf 110511187435657) (lf 12214255623) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450121) (lf 136355146301546) (lf 1450121) (lf 1450121)) (node (lf 14564270279) (lf 1130491476527284232) (lf 14564270279) (lf 14564270279)) (node (lf 17248952497) (lf 7010555471708161441828) (lf 17248952497) (lf 17248952497))) (node (node (lf 1812127763) (lf 1053952273296474184) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 98964502691892) (lf 1450033) (lf 1450033)) (node (lf 1531272257321074708) (lf 16845635616) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 69826975227967) (lf 8781532989073698357310) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 84122774184073) (lf 9150485864056349065240) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 1026926274868150330) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821465) (lf 1130511271360757822) (lf 17248821465) (lf 17248821465)) (lf 3227941))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 14631305280) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778560517) (lf 1080973870188331080) (lf 6778560517) (lf 6778560517)) (node (lf 9224444023324234498250) (lf 93468420816916) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 9731940485) (lf 15436177510) (lf 9731940485) (lf 9731940485)) (node (lf 1053936882281627786) (lf 8486322023603420708908) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698504387) (lf 1103464381473275916) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 104464745218086) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 1080992562758418538) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686289) (lf 9150666023434607001652) (lf 11879686289) (lf 11879686289)) (node (lf 14430134471) (lf 134701180911652) (lf 14430134471) (lf 14430134471)) (lf 3227907)) (node (node (lf 1270031589404983306) (lf 8486529178191163850776) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953559213) (lf 131956025983034) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1130522267014070342) (lf 15369789603) (lf 15369789603)) (lf 3522861))) (node (node (node (lf 4630814725) (lf 3473779) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 13422805064) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768226848774) (lf 15034171518) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574827) (lf 6125039690877872898070) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433739) (lf 1080958476085460999) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 1008916279237083180) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1103490770289606676) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8781505956480817807402) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 131951596797976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405347) (lf 8412580088802280210486) (lf 3691405347) (lf 3691405347)) (node (lf 8120901657) (lf 1130500274902138922) (lf 8120901657) (lf 8120901657)) (lf 3293449)) (node (node (lf 1319071) (lf 109962706092076) (lf 1319071) (lf 1319071)) (node (lf 106115691372719) (lf 8486403099391829803072) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369543845) (lf 7969732104954111623176) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 15302656100) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 131956428750960) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090799) (lf 118757591285786) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957257) (lf 128652189450298) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 1053936879261270060) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1103500666028621846) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 13153992772) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7896026205551422750854) (lf 819738703521300504) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 1053962171786805302) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569931) (lf 1103500667773452336) (lf 14698569931) (lf 14698569931)) (lf 3211543)) (node (node (lf 123708011454623) (lf 15033860148) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 8634112159970596012096) (lf 106115691323553) (lf 106115691323553)) (node (lf 15503777959) (lf 8781505937789120135176) (lf 15503777959) (lf 15503777959)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 13422362682) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1117015866312949832) (lf 13624729795) (lf 13624729795)) (node (lf 1117024664420122824) (lf 118756651761676) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 106507) (lf 1138746) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 16644030584) (lf 58827831894059) (lf 58827831894059)) (node (lf 119310502109321) (lf 1130500272620437512) (lf 119310502109321) (lf 119310502109321)) (node (lf 811091) (lf 11006509092) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 109959619084299) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 8486367063997741006900) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104419557713788998) (lf 1130514567882424352) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 210015244632126) (lf 7969903271426765963326) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 119307280507017) (lf 8486466127796380549144) (lf 119307280507017) (lf 119307280507017)) (node (lf 855784546461073558) (lf 1116998268757737530) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140752589619360) (lf 1130522266477199422) (lf 140752589619360) (lf 140752589619360)) (lf 3211559))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 128655746220096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369576645) (lf 1035951073959657558) (lf 15369576645) (lf 15369576645)) (node (lf 9224444022773874507946) (lf 107762072190996) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 253969) (lf 16107266160) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 864785690750566444) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 1130494775330652172) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 11140726822) (lf 1859795) (lf 1859795))) (node (node (lf 83572884127876) (lf 94568200896536) (lf 83572884127876) (lf 83572884127876)) (node (lf 132503030833297) (lf 119858981716022) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430036119) (lf 1130500274633703462) (lf 14430036119) (lf 14430036119)) (lf 3318163)) (node (node (lf 119857371897994) (lf 8634112137980363456536) (lf 119857371897994) (lf 119857371897994)) (node (lf 35738356244535) (lf 15033417786) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 134704670638160) (lf 15772442819) (lf 15772442819)) (lf 3260721))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520195) (lf 1080990369036763238) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856897071) (lf 107762206408726) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695879) (lf 98965375107124) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 900814491930394668) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1130493676490096662) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 118759067680816) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615582834835) (lf 8412490000317058220056) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 9150449851752004452406) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 1130511270018580522) (lf 123709622509721) (lf 123709622509721)) (lf 3244301)) (node (node (lf 12819095703) (lf 125355869110316) (lf 12819095703) (lf 12819095703)) (node (lf 105565935550622) (lf 8486466149786613104704) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808365607) (lf 7969786148149640167432) (lf 61029808365607) (lf 61029808365607)) (lf 3244351))) (node (node (node (lf 1630343) (lf 83571943604235) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 16644833400) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 1053967665586847844) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913796782) (lf 96767761055776) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731940489) (lf 8456192007) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 819754092120686644) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 1130493676758532122) (lf 14698602707) (lf 14698602707)) (node (lf 2056427) (lf 13288210502) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346069) (lf 1116976278525132824) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098977826827436180) (lf 123157517156406) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101288663) (lf 16845881406) (lf 15101288663) (lf 15101288663)) (lf 3490073)) (node (node (lf 123708011454609) (lf 131953475846196) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620231151792) (lf 1053947874377547840) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870067985174806694) (lf 972852292208951304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 15301640250) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 8634112164368642523208) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 7969885229540465754124) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 1785995) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 8486313016404165951532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 8781505953182282924068) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 14630838398) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 900818889976905780) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564384979) (lf 1130496975964553252) (lf 14564384979) (lf 14564384979)) (node (lf 17248952545) (lf 7969885260326791331908) (lf 17248952545) (lf 17248952545))) (node (node (lf 119307817394313) (lf 963853891597418520) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220062870) (lf 1035937872303685690) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6778806339) (lf 1130512371275055172) (lf 6778806339) (lf 6778806339)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 117661166649416) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 9150621006130030886998) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 130851816718356) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 16644137080) (lf 647215) (lf 647215)) (node (lf 1351106279510458380) (lf 1035922479140782124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906414733) (lf 16845471756) (lf 15906414733) (lf 15906414733)) (node (lf 2040053) (lf 8781505954281794551846) (lf 2040053) (lf 2040053))) (node (node (lf 98966248267908) (lf 105563317338136) (lf 98966248267908) (lf 98966248267908)) (node (lf 132504104607889) (lf 1053942375476838454) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973401673) (lf 1103489671985922086) (lf 5973401673) (lf 5973401673)) (lf 3482023)) (node (node (lf 2214846487) (lf 9150638986443679940632) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 1080990361923141690) (lf 35738356211759) (lf 35738356211759)) (node (lf 55531981545509) (lf 7969624018563054534664) (lf 55531981545509) (lf 55531981545509)) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 14362329174) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023044291) (lf 136354072608888) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076833839) (lf 130851950936086) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7600842271574581133446) (lf 100064618299446) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 1117015864433901612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695943) (lf 16442900502) (lf 1695943) (lf 1695943)) (node (lf 16712130743) (lf 7969885249331675054128) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782161559) (lf 8855247886883911794712) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 9150485880549023481910) (lf 1482805) (lf 1482805)) (node (lf 123709622395033) (lf 1130522265135022122) (lf 123709622395033) (lf 123709622395033)) (lf 3162383)) (node (node (lf 35736342749209) (lf 136350985551916) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 963875881829974080) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 111059801817096) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375425))) (node (node (node (lf 9740205138888510980100) (lf 864774695634010119) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 131956697071716) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 9150666050922397696102) (lf 48933166948361) (lf 48933166948361)) (node (lf 1076488969238724782) (lf 10738073632) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 123158187737095) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 981884786404933684) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 16845586458) (lf 14698569875) (lf 14698569875)) (node (lf 2056381) (lf 118760812511306) (lf 2056381) (lf 2056381))) (node (node (lf 18143619751945) (lf 8412580072309605793816) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 1035927978309894198) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255839) (lf 16443326538) (lf 15101255839) (lf 15101255839)) (lf 3277083)) (node (node (lf 1008911880453079184) (lf 105565330604086) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1153027620096835744) (lf 1008923977697640520) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16712081639) (lf 90169349013516) (lf 16712081639) (lf 16712081639)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 9150548940839411433544) (lf 5033746499) (lf 5033746499)) (node (lf 16175112393) (lf 7969759128750899150860) (lf 16175112393) (lf 16175112393))) (node (node (lf 110511187370117) (lf 12080701492) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879620745) (lf 136354877866086) (lf 11879620745) (lf 11879620745)) (node (lf 119310502125765) (lf 1117024657439916144) (lf 119310502125765) (lf 119310502125765)) (node (lf 202317723467824) (lf 93469494558756) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1812111379) (lf 1026930675532202056) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 900818886352912436) (lf 12819226791) (lf 12819226791)) (node (lf 729109) (lf 1130494776672829472) (lf 729109) (lf 729109)) (node (lf 2007229) (lf 7305793463174249873470) (lf 2007229) (lf 2007229))) (node (node (lf 10330573015638421454856) (lf 7896107267041817853976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015642841255) (lf 963875879145439290) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159933730974) (lf 16846094424) (lf 123159933730974) (lf 123159933730974)) (lf 3326241))) (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 1032250) (lf 29140078338083) (lf 29140078338083)) (node (lf 6778560579) (lf 9150639012831959007304) (lf 6778560579) (lf 6778560579)) (node (lf 131407411962059) (lf 90169885884436) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9887652990688889487364) (lf 15435874311) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 783720904639398026) (lf 7084369473998944649260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198019) (lf 137997836746760) (lf 13893198019) (lf 13893198019)) (node (lf 2056439) (lf 1071946878650286116) (lf 2056439) (lf 2056439))) (node (node (lf 3556941843) (lf 1035953267681312868) (lf 3556941843) (lf 3556941843)) (node (lf 16174686383) (lf 8855464075059188760628) (lf 16174686383) (lf 16174686383)) (node (lf 14564384919) (lf 1103489671851704356) (lf 14564384919) (lf 14564384919)) (lf 3187075)) (node (node (lf 972865490711117960) (lf 1080987066072694808) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1414164371814563866) (lf 117656200593466) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 134703462613062) (lf 15504023779) (lf 15504023779)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 128656283091016) (lf 11611185285) (lf 11611185285)) (node (lf 56630687948871) (lf 1117010363788755030) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941677) (lf 7969885233938512265236) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 900814492802809900) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 8486367059599694495788) (lf 95119232770189) (lf 95119232770189)) (node (lf 15839297676) (lf 1130494775867523092) (lf 15839297676) (lf 15839297676)) (node (lf 8121147495) (lf 11409162282) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447049751) (lf 125354526933016) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 7896071254737473241142) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 1130522264866586662) (lf 66526426882073) (lf 66526426882073)) (lf 3211529)) (node (node (lf 10805829787) (lf 100067101294636) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 131949851967546) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789637) (lf 84671522357256) (lf 15369789637) (lf 15369789637)) (lf 3424567))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 16107913328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466157489772093574) (lf 126458870612070) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 110621361578709332299202606) (lf 87971265249306) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957261) (lf 1080963973643681803) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 9150620983040286703660) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540187664) (lf 1130512368188047382) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2039929) (lf 118760007204926) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 8412535036313332006936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 169328347742228) (lf 9150548930943806783542) (lf 169328347742228) (lf 169328347742228)) (node (lf 1117012018962432152) (lf 1130512369932877872) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3326223)) (node (node (lf 10625612834976808763408) (lf 109963242962996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926222913568) (lf 8486529200181396406336) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911047) (lf 7305766411889671651336) (lf 16040911047) (lf 16040911047)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 3422904355) (lf 136351656640566) (lf 3422904355) (lf 3422904355)) (node (lf 13624713411) (lf 1117012567778066504) (lf 13624713411) (lf 13624713411)) (node (lf 2040049) (lf 104463000387596) (lf 2040049) (lf 2040049))) (node (node (lf 13490069641) (lf 12214951990) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 15704506474) (lf 96768164659336) (lf 96768164659336)) (node (lf 119310502125705) (lf 1130493675550572552) (lf 119310502125705) (lf 119310502125705)) (node (lf 1153054011731837104) (lf 7969786163542802956324) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3422773267) (lf 1080973870792310856) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446959) (lf 7379562419573154644020) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1130507970812559392) (lf 1761367) (lf 1761367)) (node (lf 210015244697710) (lf 891817185193279550) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 119307280507029) (lf 900803496814116888) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322663) (lf 1035933474257109050) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272225) (lf 1130512370872401982) (lf 15101272225) (lf 15101272225)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 15033958464) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940559313576148996) (lf 1117002667207360584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234498218) (lf 96766955749396) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 11611021453) (lf 15704342535) (lf 11611021453) (lf 11611021453)) (node (lf 1053937981793255562) (lf 8633895976193365557292) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772246211) (lf 1130488178260787212) (lf 15772246211) (lf 15772246211)) (node (lf 2056419) (lf 107763280150566) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190675) (lf 1117021359777448042) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 1080962875072053300) (lf 16174686381) (lf 16174686381)) (node (lf 14430134423) (lf 1103500666968145956) (lf 14430134423) (lf 14430134423)) (lf 3252619)) (node (node (lf 10404224882845061103626) (lf 8634103130781108699160) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685058221) (lf 14630764602) (lf 12685058221) (lf 12685058221)) (node (lf 15772475619) (lf 1130534361642156102) (lf 15772475619) (lf 15772475619)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 14631485526) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768159698950) (lf 1117018066544164964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929871) (lf 87970996813846) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695883) (lf 1080958477897957420) (lf 1695883) (lf 1695883)) (node (lf 103915728511117) (lf 8486403088396713525292) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1103500665894404116) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 104465416306736) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 136349643374616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405331) (lf 8486367065097252634678) (lf 3691405331) (lf 3691405331)) (node (lf 66526426767385) (lf 16443064362) (lf 66526426767385) (lf 66526426767385)) (lf 3326217)) (node (node (lf 10671579287) (lf 117659287601196) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 8633977051981774651456) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074083391570215076) (lf 91268592222216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 15436873830) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 136354475262072) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411994831) (lf 8781505947684724785178) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288604689) (lf 131948912001031) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 9150666019036560490540) (lf 4228243499) (lf 4228243499)) (node (lf 712787) (lf 1130522263792844822) (lf 712787) (lf 712787)) (node (lf 25233924184) (lf 118760409858116) (lf 25233924184) (lf 25233924184))) (node (node (lf 1253401) (lf 864774695634288664) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 119858982273078) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569883) (lf 1130522265537675312) (lf 14698569883) (lf 14698569883)) (lf 3227927)) (node (node (lf 106113677861009) (lf 125356405981236) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557105825) (lf 8855473088855513284672) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 7969876220142187741192) (lf 131407143526599) (lf 131407143526599)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 14362001466) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 123158725115976) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 130851279847436) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 12886007872) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 6715425585324827770924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495625) (lf 16442785800) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 118758262374436) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 123159664746582) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 864790092957876276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419557713788950) (lf 1130534359092019232) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249018097) (lf 972881979022901310) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954912905) (lf 8634040080386325397528) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161190) (lf 105561572507706) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1859683) (lf 1103512763341062206) (lf 1859683) (lf 1859683)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 131954281152576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495621) (lf 1053965472469172310) (lf 13490495621) (lf 13490495621)) (node (lf 16175177963) (lf 108861583835156) (lf 16175177963) (lf 16175177963))) (node (node (lf 647179) (lf 16643981319) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 900814488306401324) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 1130496974353940492) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 118758396592166) (lf 1859763) (lf 1859763))) (node (node (lf 98966248267922) (lf 98966247473176) (lf 98966248267922) (lf 98966248267922)) (node (lf 12953460881) (lf 123157516599350) (lf 12953460881) (lf 12953460881)) (node (lf 16577650839) (lf 16443031590) (lf 16577650839) (lf 16577650839)) (lf 3326211)) (node (node (lf 981871590588432522) (lf 8855473066865280729112) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244527) (lf 1053967664244621370) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442787) (lf 138004682096720) (lf 15772442787) (lf 15772442787)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 128657222615126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 126458467958886) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574799) (lf 108861718052886) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433759) (lf 864790093830291508) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 9150548925446248644652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 1130494776001740822) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 130853695766576) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 9150359763266782461976) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 8486403093894271664182) (lf 12282388643) (lf 12282388643)) (node (lf 119311441666201) (lf 1130512369530224682) (lf 119311441666201) (lf 119311441666201)) (lf 3260685)) (node (node (lf 1302679) (lf 126455380754476) (lf 1302679) (lf 1302679)) (node (lf 105565935485086) (lf 8634040102376557953088) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 104462731952136) (lf 61029808136231) (lf 61029808136231)) (lf 3277119))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 1835134) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 9150666049822886068324) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 792721500716531744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 8456192011) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 7084369478396991160372) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 1130494776270176282) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 118760544075846) (lf 2056411) (lf 2056411))) (node (node (lf 18143619768329) (lf 83571339903000) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 8486529194683838267446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101288655) (lf 16443277380) (lf 15101288655) (lf 15101288655)) (lf 3162395)) (node (node (lf 864779649745617040) (lf 136351522422836) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1153027620231151776) (lf 1080969472141819968) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175128805) (lf 81373255860236) (lf 16175128805) (lf 16175128805)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 15435874362) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 8855473093253559795784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 972854491232206860) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 1835143) (lf 1269899) (lf 1269899)) (node (lf 96218878664867) (lf 8855247897879028072492) (lf 96218878664867) (lf 96218878664867)) (node (lf 1486230763019452426) (lf 1103490769484300296) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2056437) (lf 891802891542118436) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 14630871166) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8412679166894570913844) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 1130500274499485732) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952513) (lf 972885277557784644) (lf 17248952513) (lf 17248952513))) (node (node (lf 720660063086346376) (lf 119856969007128) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653868811560468630) (lf 1080973869248479290) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 134703328395332) (lf 7181492323) (lf 7181492323)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 14631370824) (lf 15369281699) (lf 15369281699)) (node (lf 47833655337027) (lf 1035945570495938646) (lf 47833655337027) (lf 47833655337027)) (node (lf 1974509) (lf 7305766418486741418004) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044590002182) (lf 1032199) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 1053936877918699564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15839346884) (lf 1130507969470382092) (lf 15839346884) (lf 15839346884)) (node (lf 2007269) (lf 96768432144426) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 1080963973643714614) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120901719) (lf 1103490771497566246) (lf 8120901719) (lf 8120901719)) (lf 3514795)) (node (node (lf 4228128799) (lf 9150666008041444212760) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211743) (lf 126452293746746) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848542276) (lf 81372987424776) (lf 195719848542276) (lf 195719848542276)) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 1835226) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 1117018066946818148) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826438324303) (lf 7969876227838769135638) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 900819990092513334) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 16845553686) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 972874282441506864) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488019) (lf 9150395792063801491480) (lf 100615985488019) (lf 100615985488019)) (node (lf 29140480991253) (lf 900819989488533558) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930329) (lf 1130534359763107882) (lf 136904298930329) (lf 136904298930329)) (lf 3211535)) (node (node (lf 35736342700049) (lf 11543756844) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 1035947773948379200) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012120989734) (lf 9127460872) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408193))) (node (node (node (lf 9740205143286557491204) (lf 963853892201398296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368229) (lf 136354743648356) (lf 1368229) (lf 1368229)) (node (lf 48933703852041) (lf 1080990362862747750) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 118757993938976) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 123158188318784) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 8412535051706494795828) (lf 16040468655) (lf 16040468655)) (node (lf 981902380672499858) (lf 1130507970409906202) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105589) (lf 130855440597066) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233365) (lf 8486367048604578218008) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307581975) (lf 1053942376819408950) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602703) (lf 16845979722) (lf 14698602703) (lf 14698602703)) (lf 3178785)) (node (node (lf 8265006124671624741008) (lf 109963377180726) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1597507) (lf 8412679177889687191624) (lf 1597507) (lf 1597507)) (node (lf 16175128777) (lf 7010501415318493364236) (lf 16175128777) (lf 16175128777)) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 126456051843126) (lf 6644080675) (lf 6644080675)) (node (lf 5570617411) (lf 963880279876485192) (lf 5570617411) (lf 5570617411)) (node (lf 1974501) (lf 96766418878476) (lf 1974501) (lf 1974501))) (node (node (lf 13490004101) (lf 12080021515) (lf 13490004101) (lf 13490004101)) (node (lf 1450149) (lf 15436071014) (lf 1450149) (lf 1450149)) (node (lf 13490512069) (lf 1130480481410842632) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 7969759141945038684196) (lf 16175194289) (lf 16175194289))) (node (node (lf 3422724115) (lf 1035937874518523976) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 963869282075623476) (lf 16040452263) (lf 16040452263)) (node (lf 5973254165) (lf 1130496975696117792) (lf 5973254165) (lf 5973254165)) (node (lf 1941693) (lf 882809985938522174) (lf 1941693) (lf 1941693))) (node (node (lf 10330573015638421438472) (lf 1008916277894905880) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015642841239) (lf 119859652853818) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159665295518) (lf 16443621486) (lf 123159665295518) (lf 123159665295518)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 109964048269376) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778593349) (lf 1053952272424058952) (lf 6778593349) (lf 6778593349)) (node (lf 131407411962027) (lf 91269397528596) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1206973497100812292) (lf 15436144742) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633859947400709554314) (lf 7379517379178834346028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698537163) (lf 1130522262853320712) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 93469628776486) (lf 2023651) (lf 2023651))) (node (node (lf 3556974613) (lf 1080989263955099748) (lf 3556974613) (lf 3556974613)) (node (lf 132504104607919) (lf 8855473082258443518004) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415303) (lf 1103490771363348516) (lf 135804250415303) (lf 135804250415303)) (lf 3195139)) (node (node (lf 1269787) (lf 1117015863091724312) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 126458467762234) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 138001997496390) (lf 15772459235) (lf 15772459235)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 131954818023496) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 128657894621290) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8781623037976501747732) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 8855301941074556616748) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 16442884116) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 118758665027626) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 126454038577176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 981890284097372214) (lf 3557187603) (lf 3557187603)) (node (lf 8120901705) (lf 1103512761730449446) (lf 8120901705) (lf 8120901705)) (lf 3227913)) (node (node (lf 10805829783) (lf 11543199788) (lf 10805829783) (lf 10805829783)) (node (lf 96111964126363120197550110) (lf 136347898544186) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 87970057289736) (lf 125909316706469) (lf 125909316706469)) (lf 3522871))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 16644784248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 1080992568462671978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090855) (lf 91269800181786) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731785) (lf 100064618856502) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1035922480751755308) (lf 4228259887) (lf 4228259887)) (node (lf 1513271052884099088) (lf 1130514567211335702) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 206716307161176) (lf 130854635290686) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7896026202252887867526) (lf 8855256894083166552088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995749) (lf 963870384271835190) (lf 103915996995749) (lf 103915996995749)) (node (lf 9150593986187843141784) (lf 1130514568956166192) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195157)) (node (node (lf 106113677910169) (lf 117659824472116) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421873) (lf 8855464081656258527296) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911015) (lf 855758701360300040) (lf 16040911015) (lf 16040911015)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3490133) (lf 548875) (lf 548875)) (node (lf 6644129827) (lf 12214845494) (lf 6644129827) (lf 6644129827)) (node (lf 14161584323) (lf 119860190232648) (lf 14161584323) (lf 14161584323)) (node (lf 1974473) (lf 108861046964236) (lf 1974473) (lf 1974473))) (node (node (lf 13490135177) (lf 475143) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 1130494775062216712) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 104464611000356) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 109959619084295) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 7896071253637961613364) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1130511269347491872) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640382) (lf 7969885257028256448574) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954929289) (lf 1008923974476415000) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 1053947873035026490) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821409) (lf 1130514569895690302) (lf 17248821409) (lf 17248821409)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 125357211287616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495683) (lf 119861129756758) (lf 13490495683) (lf 13490495683)) (node (lf 9224444023324234301610) (lf 7010555462912068419604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988677) (lf 15704612970) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 8855256905078282829868) (lf 1417261) (lf 1417261)) (node (lf 15772377291) (lf 1130491476795719692) (lf 15772377291) (lf 15772377291)) (node (lf 2056403) (lf 108862791794726) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190661) (lf 1117024658312331376) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 900819985864540214) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 1130534359360454692) (lf 118211661586583) (lf 118211661586583)) (lf 3260675)) (node (node (lf 120407194820755) (lf 8855464059666025971736) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565801316524) (lf 125359358771258) (lf 105565801316524) (lf 105565801316524)) (node (lf 15504007363) (lf 138002265931850) (lf 15504007363) (lf 15504007363)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 15034138710) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986883) (lf 125358956331108) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856929839) (lf 91269531746326) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 8633977040986658373676) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1130488178931875862) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 108863462883376) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 10201579544) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 8633941017687197483062) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509769) (lf 16845717546) (lf 123709622509769) (lf 123709622509769)) (lf 3178765)) (node (node (lf 12819095707) (lf 14631141420) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 900825487046672448) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 93467615510536) (lf 1892455) (lf 1892455)) (lf 3473723))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 15705309290) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 9150621013826612281444) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994799) (lf 91270202834976) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436088337) (lf 131950724382778) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 1080958477025542188) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 1130534358420930582) (lf 5839151171) (lf 5839151171)) (node (lf 16712130777) (lf 130855037943876) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143619768341) (lf 963853888912834584) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098981675319574692) (lf 1026943872557416502) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698504347) (lf 1130534360165761072) (lf 14698504347) (lf 14698504347)) (lf 3277079)) (node (node (lf 123705863905425) (lf 126455917625396) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197630113) (lf 1035933475868033088) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 7969885227341442498568) (lf 135805726941383) (lf 135805726941383)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1785914) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 8634103157169387765832) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 7969849200743446724620) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 12885426187) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 810742494819418156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270217) (lf 16845438984) (lf 14564270217) (lf 14564270217)) (node (lf 679987) (lf 130852890460196) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 117656804900950) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678124) (lf 7896107282434980642868) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511405016791359471638) (lf 1103473179177041956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249018081) (lf 1071961172301447230) (lf 17249018081) (lf 17249018081))) (node (node (lf 119307817394325) (lf 8855401009271242670104) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161174) (lf 963880277192015930) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (lf 3260711))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 10773348927599370608644) (lf 136352327729216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15369543813) (lf 1117015867252473942) (lf 15369543813) (lf 15369543813)) (node (lf 15906726117) (lf 9932767252) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 16644104312) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 963864884029112364) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 1130500272888872972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 130853024677926) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 100065759117336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174817457) (lf 1026920777309962294) (lf 16174817457) (lf 16174817457)) (node (lf 9076770979996205891734) (lf 16845684774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935)) (node (node (lf 1302559) (lf 9150620972045170425880) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 125352782102586) (lf 35738356244511) (lf 35738356244511)) (node (lf 8634112179769926238370) (lf 1130534362850115672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1080992568060018794) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324327) (lf 10066984982) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 98964502642699) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 963864886713696300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695947) (lf 1130496975025029142) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 7969849220534656024624) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985504407) (lf 7896017195049270280216) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 8633977046484216512566) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043033) (lf 1130514568553513002) (lf 136903762043033) (lf 136903762043033)) (lf 3293453)) (node (node (lf 1564831) (lf 128654404042796) (lf 1564831) (lf 1564831)) (node (lf 864796144030826654) (lf 8855401031261475225664) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 107761266884616) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309887))) (node (node (node (lf 9739988966106397196292) (lf 10200743947) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 8855491124144743727206) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080995317913600174) (lf 104464342564896) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 11879456909) (lf 900825483422728199) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 7379517383576880857140) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 1130496975293464602) (lf 14430134419) (lf 14430134419)) (node (lf 2105595) (lf 130855172161606) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233367) (lf 7379562404179991855128) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098981675319459988) (lf 1026920779055136822) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101288607) (lf 16443293766) (lf 15101288607) (lf 15101288607)) (lf 3195163)) (node (node (lf 1008894837821472912) (lf 12080627764) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9445602264933595480224) (lf 1116998269160849472) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023753) (lf 82472767504396) (lf 15504023753) (lf 15504023753)) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 15704342586) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 9150620998433449492552) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 82473304375316) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1400971) (lf 1835147) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 9150395803058917769260) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328513094792527882) (lf 1130512367248523272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 7969885242734605287460) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 136354475335800) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 8855401024664405458996) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748119) (lf 16443015204) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248821441) (lf 8781560015069509140550) (lf 17248821441) (lf 17248821441))) (node (node (lf 972865490711134356) (lf 1026943870544150552) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576050203) (lf 1117002666804314170) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 1103500669115629636) (lf 6913024035) (lf 6913024035)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 15034024008) (lf 99517413499043) (lf 99517413499043)) (node (lf 56629748359235) (lf 1053959969005453398) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177901) (lf 855765298430066708) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 1106046) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 1080958476085575724) (lf 97318390292645) (lf 97318390292645)) (node (lf 13557596300) (lf 1130512367516958732) (lf 13557596300) (lf 13557596300)) (node (lf 2007221) (lf 7010555475006696325162) (lf 2007221) (lf 2007221))) (node (node (lf 47830433718291) (lf 117657945423896) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 1116992771199549494) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 1130512369261789222) (lf 5973401625) (lf 5973401625)) (lf 3547567)) (node (node (lf 2080595991) (lf 1080947481909264408) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956087) (lf 1080992560946430010) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542244) (lf 7010429355525432049672) (lf 195719848542244) (lf 195719848542244)) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 15302606948) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7896134315035445444742) (lf 125359358984292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324271) (lf 7969885235038023893014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140957193) (lf 123157517230134) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 1026915281496997932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1958095) (lf 1130507970141470742) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 107764890763326) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 819738698957897752) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856932) (lf 8412679167994082541622) (lf 169328347856932) (lf 169328347856932)) (node (lf 1117015867454570696) (lf 16443113520) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3244303)) (node (node (lf 10625612834976808763408) (lf 100067638165556) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028272) (lf 1080983770222166080) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911075) (lf 118756383326216) (lf 16040911075) (lf 16040911075)) (lf 3440961))) (node (node (node (lf 9740205143287027277830) (lf 1026904287253135384) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 15301853284) (lf 11879637129) (lf 11879637129)) (node (lf 12101460469257547055112) (lf 1117019159881777254) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856716849) (lf 130852622024736) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 792721505079361672) (lf 1116998270033264704) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11745452199) (lf 8855256909476329340980) (lf 11745452199) (lf 11745452199)) (node (lf 680005) (lf 1130514567479771162) (lf 680005) (lf 680005)) (node (lf 2105581) (lf 14496235600) (lf 2105581) (lf 2105581))) (node (node (lf 48929945329673) (lf 8855301930079440338968) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 1080963974583681078) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698602655) (lf 2007120) (lf 14698602655) (lf 14698602655)) (lf 3211553)) (node (node (lf 1008911880453030032) (lf 117659958689846) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4765294659) (lf 8486466154184659615816) (lf 4765294659) (lf 4765294659)) (node (lf 1974503) (lf 7969732107153134878732) (lf 1974503) (lf 1974503)) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (node (lf 5570650179) (lf 1053962172994764872) (lf 5570650179) (lf 5570650179)) (node (lf 2040037) (lf 7010555458514021908492) (lf 2040037) (lf 2040037))) (node (node (lf 10268844169) (lf 12080734260) (lf 10268844169) (lf 10268844169)) (node (lf 1351817) (lf 131957099724906) (lf 1351817) (lf 1351817)) (node (lf 110514274869385) (lf 1130485978969063432) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177905) (lf 96768029491236) (lf 16175177905) (lf 16175177905))) (node (node (lf 5570207763) (lf 1053952273028038728) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 1080962874132086836) (lf 16040583343) (lf 16040583343)) (node (lf 565269) (lf 16442982432) (lf 565269) (lf 565269)) (node (lf 1153058959936815292) (lf 7969876249829001691198) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 88520954929301) (lf 8633977029991542095896) (lf 88520954929301) (lf 88520954929301)) (node (lf 100617327796375) (lf 123158187737146) (lf 100617327796375) (lf 100617327796375)) (node (lf 119861130412190) (lf 16846274670) (lf 119861130412190) (lf 119861130412190)) (lf 3195173))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 117660629778496) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530236715013) (lf 9150666034429723279432) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407411765419) (lf 7010510426915794632724) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887652990688889487364) (lf 15435874315) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1053937981860438154) (lf 7896026213243641315372) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772278987) (lf 1130534357481406472) (lf 15772278987) (lf 15772278987)) (node (lf 2023635) (lf 96768163708966) (lf 2023635) (lf 2023635))) (node (node (lf 3556941829) (lf 125353386295396) (lf 3556941829) (lf 3556941829)) (node (lf 12953460909) (lf 1035926878798266420) (lf 12953460909) (lf 12953460909)) (node (lf 119311441649815) (lf 1130514568150859812) (lf 119311441649815) (lf 119311441649815)) (lf 3219847)) (node (node (lf 10404224882845061103626) (lf 123155503890456) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559221) (lf 128657491050554) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 1103500669249847366) (lf 15369789635) (lf 15369789635)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 136352864600136) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 131956429504624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 6125012669280108625942) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 1053936880133685292) (lf 1302667) (lf 1302667)) (node (lf 130303739125901) (lf 864785694911365164) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 16845537300) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 130853293113386) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 128653061865496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 1008911881861595190) (lf 3959873587) (lf 3959873587)) (node (lf 5973286937) (lf 1130534359494672422) (lf 5973286937) (lf 5973286937)) (lf 3260681)) (node (node (lf 12819112095) (lf 105564659515436) (lf 12819112095) (lf 12819112095)) (node (lf 96114251522628260181950494) (lf 7896107289032050409536) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15906676933) (lf 90169080578056) (lf 15906676933) (lf 15906676933)) (lf 3359035))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 1785982) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 128657893867626) (lf 1646665) (lf 1646665)) (node (lf 132507192090831) (lf 10335420442) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 14630871098) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 8855491092258906521644) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 137998776270870) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 25233924214) (lf 108864805060676) (lf 25233924214) (lf 25233924214))) (node (node (lf 7896026205551489900678) (lf 9150404799263056248856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996995733) (lf 1035947773277290550) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867454455960) (lf 134701986218032) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162391)) (node (node (lf 123705863954585) (lf 14631206964) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 1026926276613275712) (lf 106115691421857) (lf 106115691421857)) (node (lf 16577781959) (lf 7969849198544423469064) (lf 16577781959) (lf 16577781959)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 12885426234) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1053965471529648200) (lf 15235326147) (lf 15235326147)) (node (lf 2040009) (lf 9395896332) (lf 2040009) (lf 2040009))) (node (node (lf 7379382255801213173892) (lf 475147) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 16107159664) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270277) (lf 1130496974085505032) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 108862657576996) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 109960223506504) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 981890283963154484) (lf 62125695672337) (lf 62125695672337)) (node (lf 47834326425623) (lf 1130512368859136032) (lf 47834326425623) (lf 47834326425623)) (node (lf 210015244697662) (lf 8781541996272953114686) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 119307817394327) (lf 8412679151501408124952) (lf 119307817394327) (lf 119307817394327)) (node (lf 135801968320663) (lf 1080969471201902650) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345441441) (lf 138001460625470) (lf 141302345441441) (lf 141302345441441)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608674) (lf 126456722931776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15369543875) (lf 1026943874704900182) (lf 15369543875) (lf 15369543875)) (node (lf 9224435015574619766954) (lf 104463537258516) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 774698310208405636) (lf 16107044875) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 819749698637578284) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 1103473177566429196) (lf 129206509461699) (lf 129206509461699)) (node (lf 2056371) (lf 111061815083046) (lf 2056371) (lf 2056371))) (node (node (lf 810731505810817156) (lf 136348771008632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132504104607917) (lf 963870381587251254) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577650887) (lf 1130496976098770982) (lf 16577650887) (lf 16577650887)) (lf 3293443)) (node (node (lf 86871821664394) (lf 9150611964845915668504) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 128657893703738) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1130534361910591562) (lf 15504007331) (lf 15504007331)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497987) (lf 1053968771272491110) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826572574823) (lf 104463671476246) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433735) (lf 94567329153068) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 9150485875051465343020) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 1130491477466808342) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 11811815472) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421443301523) (lf 7895981166252251250712) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 8855301946572114755638) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 1130507971483648042) (lf 136904298930391) (lf 136904298930391)) (lf 3195149)) (node (node (lf 1302683) (lf 15033794604) (lf 1302683) (lf 1302683)) (node (lf 105565935550638) (lf 8412679173491640680512) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808365639) (lf 96766150443016) (lf 61029808365639) (lf 61029808365639)) (lf 3522875))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 16107962480) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852103) (lf 1035953267077333092) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317913796814) (lf 747685504442744864) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5436219409) (lf 136348770959418) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1116987274044571692) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 1130491477735243802) (lf 5839151123) (lf 5839151123)) (node (lf 1153058410315284696) (lf 111063962566726) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13745439023113) (lf 1026904284635545624) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098981675319574676) (lf 1053965470321688630) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1126020317460381850) (lf 16443228222) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293463)) (node (node (lf 123708011454617) (lf 128654940913716) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305052832) (lf 8855491103254022799424) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407143297191) (lf 8781541966586139164680) (lf 131407143297191) (lf 131407143297191)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1835066) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 9150611991234194735176) (lf 14161633475) (lf 14161633475)) (node (lf 58830516477995) (lf 8781505939988143390732) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 13422878792) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 7379508371979579588652) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972888033719779464) (lf 1130507969201946632) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1666396739890462770) (lf 7969849213937586257956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 128657491320938) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 8486403092794760036404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419007622332438) (lf 1130494776941264932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018049) (lf 8781623061066245931070) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307280490633) (lf 9150548914451132366872) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107986125593821334) (lf 119860189790266) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 12885934144) (lf 11611185315) (lf 11611185315)) (node (lf 1026930679425286276) (lf 8855473100950141190230) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941739) (lf 118757188632596) (lf 1941739) (lf 1941739))) (node (node (lf 647199) (lf 16643981323) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 123156845510700) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13624713357) (lf 16442818572) (lf 13624713357) (lf 13624713357)) (node (lf 9224480056518695862450) (lf 7969849215037097885734) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 98966046916740) (lf 10201022488) (lf 98966046916740) (lf 98966046916740)) (node (lf 16174686353) (lf 1035927976698921014) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 1130507971215212582) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 2214846491) (lf 1035911485635477528) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 1053968763756265530) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199971) (lf 136353804124246) (lf 30239724199971) (lf 30239724199971)) (node (lf 118211393151171) (lf 131956026097776) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076833871) (lf 118757322850326) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695919) (lf 98965375664180) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 1026943871886327852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1130500273559961622) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 8781505959779352690736) (lf 16712130775) (lf 16712130775))) (node (node (lf 118208171548823) (lf 8486313005409049673752) (lf 118208171548823) (lf 118208171548823)) (node (lf 819754100241744018) (lf 8855337975369133785142) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930377) (lf 138000118448170) (lf 136904298930377) (lf 136904298930377)) (lf 3326221)) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (node (lf 105015575691422) (lf 9150548936441364922432) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219110) (lf 108860778528776) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 10201686040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 128658162139236) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 9150639029324633423974) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317645164718) (lf 108862389141536) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715081) (lf 900825483422728203) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 7896026217641687826484) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 1130500273828397082) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 13556645962) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346057) (lf 7896071238244798824472) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 8855473083357955145782) (lf 1499191) (lf 1499191)) (node (lf 15101255887) (lf 16845946950) (lf 15101255887) (lf 15101255887)) (lf 3244315)) (node (node (lf 1008911880453079192) (lf 12214288438) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231053472) (lf 981902379933417544) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892581) (lf 87970325725196) (lf 1892581) (lf 1892581)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 16107044922) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512387) (lf 1035937873914544200) (lf 4899512387) (lf 4899512387)) (node (lf 131407546245347) (lf 84672327663636) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1663115) (lf 15301927012) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 810742499382820908) (lf 129204227498147) (lf 129204227498147)) (node (lf 1486246156383641610) (lf 1130514566271811592) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2007251) (lf 8781541981979301953572) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 136354475368568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 963869284760207412) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384967) (lf 16845668388) (lf 14564384967) (lf 14564384967)) (node (lf 1157561459784024256) (lf 972886377069412422) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 972861642219094152) (lf 1035951069798907928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414164371814629418) (lf 109959619084346) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181459523) (lf 1130534361507938372) (lf 7181459523) (lf 7181459523)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 125357748158536) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 9150666042126304673878) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941733) (lf 7969849205141493235732) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 1032203) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 94566456180780) (lf 103915728511147) (lf 103915728511147)) (node (lf 15839346828) (lf 1103500665357533196) (lf 15839346828) (lf 15839346828)) (node (lf 2023543) (lf 7969786166841337839658) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 14630977560) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 100064014319670) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 1130514568285077542) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 4228112411) (lf 1116976278928293912) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 1117021358502264890) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603336999258325028) (lf 82472499068936) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 15436824678) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 1053968771675144294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438291503) (lf 972859988790345750) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 1026920779659116598) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 8634112148975479734316) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 1130511268676403222) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 108864402407486) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 7084369463003828371480) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347856916) (lf 8486466144289054965814) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008925627905540248) (lf 16845766704) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260687)) (node (node (lf 1297054836638023696) (lf 12080070708) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 175926223028256) (lf 119859653361728) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007367) (lf 130851011411976) (lf 15504007367) (lf 15504007367)) (lf 3473729))) (node (node (node (lf 9731907717) (lf 1053925885017407512) (lf 9731907717) (lf 9731907717)) (node (lf 1450151) (lf 128658296356966) (lf 1450151) (lf 1450151)) (node (lf 12101460473106039095304) (lf 9150666053121420951658) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 202317723713616) (lf 7969849211738563002400) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1204243) (lf 123158725189704) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 819754096684089396) (lf 12819226795) (lf 12819226795)) (node (lf 679957) (lf 137999044706330) (lf 679957) (lf 679957)) (node (lf 2105533) (lf 15972810832) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233353) (lf 9150449835259330035736) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578646) (lf 1116992771602710582) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159933796558) (lf 2056272) (lf 123159933796558) (lf 123159933796558)) (lf 3244321)) (node (node (lf 1335331) (lf 14631223350) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8634040106774604464200) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 91268860657676) (lf 2040039) (lf 2040039)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p36495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7414a8d838c92314a659c009204e361c6af82e71b06408c6978d53191e13440739035196640bc81b5043836e410605d80a5207f1d6442f874ca06b360c81a502f88e2355a811c6f1013a0bfc153902f1fdd360e6c181d100da1be437a86f12046027417f82a705560f4c7f7801d01e2023c0c683f8a07b026402580aea077274c4f6822914e940e63248a84a0631bc45dd8649176d40963798c50a047361c00486a30d5617c48184d8380121a8c35585f11b0e357c37b86f50de6360c7f78fd120461a2c8125037806e1e3c03c825f0e82004c39187e7088d408e0e884670012361c8118d5e9fff2b943248ae09b07119c00481d11abe361c6c1902320691cd605d87350ec51e3e3c787970e461cc43a087ef1ffd40d6004902f0d461aac2f88d87206340c46af50338eba02ea818c6f70dea1a2c814502f81321bc417f82a705860a2a814c6f3204b40946ab501f81761d643ae87230e561d043f58fff9ffe01e26c1c09900121a8c35585f103a2361c6af86f70dea03c4814868b203e360a816c84f0fd540ae16182a69b0702344d984950c1e31e42a48d82a03f119c81382e70cfa3694268901ea053119c811d0270d461aac2f886f70dea1a2c811502780ce01a469e502385ce1bcc81190258cfa3142811c6f31a82369480c84d10f2e1cc43f784470892100c2858dad204313542c3501f83a201b46ab8d411b4a0bfc1eb80d906ee13541318dad0f2e100c39887ef088d407612f901b83fe0aaa80cc20704bd405e1478bb89a3f1be437a86af0d460e5c1fc83ce99ff019c378825d1f8607fc6a482ff055532e637988cf8a62161a0d9c09b036500266c383031a3e3fbc80b8009036a0f5c1c482711abe32e415881b50dee1bd434588cf0cfa339c0de8fc719fd233e3788ae120362b9a004cd87202e347c7f78fd1060601bc80c81c707a60f5c1c482711abe32e41ec86f30562002426288cf01b207c42c148cf8de2233c46386551189406e32a8aeca0330c0c37c86f507f23fc2004c0950562038400450179a3e3fbc7e88d4ca02b01d40018144a027028c18990118e9e402643087ac97e7402405d4bef909e1daa5f5c6f117e62fbc32a8beaa01f1dac806c84f0eb940263af8f5d0289347e13d8d1e8f671cc43d94fff800e111a004c2e70de61bc41898fc10f56002403280690e463354671879b1ee20a5430a8ce49ffb024c04a8cf49a3f0c0c04c8ffd00de361c0ea83d307ae0f641c48fff01b23f1c68f8d4d19b6357c67c82ed037a024c26280651f8203bc6bf4d1f9abe402468f500b81323eda804c2af1a99401e42f8766a00b01d47dec0bb1f7a1d02801c8350ef140061eb81c707f13ffe37c86f5018203cc7d74ffd8de2085c1554ffb9ed20c4a7fcc50b0b0d3f567ea878e9fef0c0c1cb4ff590be1e3a7f9c8610ee93fc60ea83d29fdf1be437b86f105b20b7404e82ff1fdb08441554feb90be1f9a7f4c7751fcf21843ad4fe5838e0be41f483d29fc71dec0ef4fe19f7a1dea7d9c6af0d4601b403783971f653ea60e68fa89fbf01540574fdd821e05827edc76d106a1e527ecc14500ea3f5e3b38fd590be1d023b2c8610ec93f4e43388429fa31bc47e4c09d1f913d5e04f8f569f9f1cc43cb4fcd90d220b6431882c9f971e5c05d87310ec106ce37981b29f930bfc1534fc78de63f1604d81b09f87081c12e41b3822e06ca7e0c3131f7f02ec3d58fbd90be1d627ddc1d507ad3ee614283f89f6f014c0574fb59b563dc46d74fb3819a033c1eb4fb1818220fe06183d68e731ce441f4faf87f20f4a7d6c6c10e7e1c327d5c2491edd3ea63798f2b813606ca3e2c4d90b0d0f463608f2a879f0f4406983ce8e7b1cf43e24f879f0e1f1a39dc73b10b53e9e7c6873f8e7e21927d2c159072d3e8e36186e49f431b043874f7f9efe1f1a7cfc3411f3b1ba47cdc35f1f33214c3dbc8630f6d3e5635e8f948e6f215439b87dd07b91cfe39f88510dd13e5e36784410a213e561a6836e9f271b647c04f918d821ba27c7c21300653e36366870e9f170f7c1bf87d90f83219c3e04f8990ca3e1e43387b49f0b0cfc1af4f8382820dfa7c0c7170ddf1ae43774847908e1a5a3b8c73b0ee13dfe4338850901f219c4074f7d9ef61ada3dcc8570f710c9619c832501b13dee016802f0b693de617f82a29eef18dc25684ba9eeb219443388389ee714c4294811e825f0da4089812e9ee3027c269841109693dbe35e83a706d93db60c38f6b821e04ba7b4c78f1ecf217c3d54f6587521c1a7b1c0c501aa07d27b0c06b01ee064c0474f5f8fda3d7641a876c9eb7117c2ef85e70d6d085606580d10065084e10982150d6d3d6603884d308b93d5e26a84b49eab1b5c2bf4f5389ba03627a8c11509f53d3e26384e49e9b03dc0e2818d03e93d2e07b806b033212440474f49832a159a7a3c1871e8b043c09841fd817e03340fc41f783fa03040fb4f4381a607e27a0c6f117813cfe1f58f3d81f60cea79dc4e11e731f9c42f87fe847b04ac11e80329e6f0bec33b4581839207cc0fa871d0e0d15fe2c080d50afd094627984f50d6a1a7c1b68251047e00ca79ac21705453cce37385bd1e63214c40dc86310353cbe32187069e5b1ad43538271072d3cae373870d10a23ca643388649e4f1b1c3744683861a1a0a792c34707620e7a791c21705fa09d2790c30d056d) (ReplayFast.packedGroup 6 0x42043b3876d10be20d43a0875f19ea02ec6588d1719ef00ec03a4cb181ca0304063806300ea00d401b8cb1059202bc69882c3206933d60ea8d3707b6425c6984cb582e603940e781b5217e32d467b901519e2422485a8cf4a02b05cc07281cf036a035406980630de208047ec901505e220546808797217932d60da90bf216605cc072806321021d9c42f8741216e32d401b8074a17f05cc07282e31fb142de0318173036a42043b688350f2a1d9c42f874101ca035406986f1216e3f6403a82f1000a00ec85c90bd84c242ee2e68678a173356c8448d2ca16f05cc0da80e5216b0ba47ec50b380c605cc0da90b321021d9c42f87410eda20d43ca817301ca06d406a80d300c61bc47ec807505c60ba417880050076346c13090990b9a19e46ad50b382e603940e781b501a63f6417182e919ee426467a50b180c64012857c2eb05c235822f7c5ef0cf142b61798d5aa1570f6c18c50a981aa034c37890a78bca19e280dc0d3018e1bc47e1825d203634127ecc063202a20543cb825d001e00147ec501580c61d243b79014a01b403413150a5a126344a851c6f316d60edc59850a19a223dc468747d3906a1f4a7f0c0bb1fc2078a84fcd6106f6335a7f3c01501763f9c39247a3902a1e8a7f6c1d10725346e3788d1b1a9202747f6509ba1363402844c2112111427603681d30a46058a84dc39d1ab51fc63eb87f0a133026437882c1054d425e37884c50e56351c84ac2fb21271a1433a503fa07e02ea848c75b01753fa61ce80bb1fd2069a847cd49073a3582846c09d20e5422e83a83e2a1131bc404e82bd0551421e63a81dca10b0edc50c50838e621d42840c109028941fe17c83d285270254149507d876e0f72839c6f120e541ee43487c990c61f2283cc06301ca06e40ee814517de1dfa3d0c8350f410b2604c80f505923f7a83bc1ef0b2141d642a87dc8e6b1cd44035073842e0bf4155507193de419e09289468e5f2054397473b8e76203242ac85710a9416e3b080ba9013218c404505786820d7a7b3c2ab1a9d1e6e3cd8f67062506ce37881b2a09319f45de41b3971a1bc40d983b107862fc20d9c6f116f60edc5a641b18d5e1a8c378905b1e8241240d8905919f206cc83381cd07a60e5c19a8271177a2edc33890568363416c0d88cf891d309dc1c941b19e821abc35186f103660e5459c81b120e22e320d8c6f111d21bcc37c86f50361412682d904919f206cc7a086f90d5e1a8c37a86f107e20e545c68b3920e30ef46b8506f83a20e5a82dd04920b541b6365870ea0b7416c6b8506b86820d72834c1cf1f8d419e82c9065839a0f5a831c1ff0551418636086e6a0b733e41d786f120c20f0c1d88bf10df21bd482d83f2a0c306cc1d79061076e06cc04d86f90de61abc35186f50de20e545a681b187e6070c0d850618d5e1a8c378839516f5417e2ca8f32a0bb414c1fc505b83863f1a0d9c1cb036541268248cf8a0b30c1c17c8722a0af193c6c35055868e0f0c1d0505381e6402a432c86710ca3e82828ccf50c2a33f2823c1090e4d333e1848723060e333a81ec5e30cf1333e26e86f1199d40d617082e31a5d406626e8674a02f13742c14fb781e240f27d7c0c1018e3eda667c6790bfa19d2666d047199a06dc6674fa9852a02ec7f3879c9a3f217c3cd4ceb8de61bc46aa8f711aa5337e427879298eb1dfc398c84f0e891cae37986f1099e134469f8f711a791c9e03280bb201e0532391c0091b0e357c39390350e5634fc37886f31ee234f42688cd300ca405c17386af0d460e5c68f83cf038e31d41ec82ff1f5e34bc04a80bb0eb23504391867d0f560c62395c7271b0e357c17380090de61bc435786a300ce3ecc1cb8d1f1f6231d406480d705fe41447b884b5003e00bc1fd840b1f521cac6718cdf19aa13442e990190f2e1cc43f7844708ce11b42358c8719d60664047472b9ffa1bc43798f7100ce0b9c6a68d7719f2081c26885d3037a097c3c9872b0eba35fc07780baa0a340d46bd47c790ce1f1a827c40b0985413617f8ff097d703541eb4be98de22fa45f5864f17e1412e7cc86e6a09307347e35047837206f467750458f3a402418b50359b0e00243938d1f18ea0bfc6a686151abe1bdc37a868b1afe19f481a4f61809a3d827d7c1bd1f8e33ca7cdcf9b0dcd31d635786a3038e0e5c1eb47278012361c63a87271f5e35dc2e98d349fdf34fc2e98da08e4f1c9c7f7503790c21d3a7dfcfbf062d405e0778d409fdf002469a472783a206cc63a8fef1ffa405c6c385d3040e019c6af82e7206e411414a879b0f3a1c8c39387ab0f223f0c1bb83cf07b20c5433e8da4a08b361c32386550dee1bd4379868b18ad40de6c385d31abe1bdc37a868b1b4a19f481a8655051e2f0a81ac6f30de23152817cf291031408e6598da49fa71a5c7e988189fdf074463a8d87001234bc2e98cb31aa531d60e88cb318e93ebe378809d05fe0a9c811848d1fde074403686f90dee1bd402580f1050e023c16a818d05fe3eba813c09500ce081c80c8295204b1e44430879ca02f0744659500da01a1e4a65cc067203132ce26c8cb898eb361c00486f70dea1aac35185f11966409480b868b18e9405e37986f120620a3c6274c758de2405c63a50258dee32cc04a8009204e1a8c35585f11b0e357c17386f50de61a2c812867d1a82081c80c87910e4e)) (q (ReplayFast.packedGroup 6 0x1d0404980630de20a9c15582ad003a00b40ff82111a2e00ec00a8075045a040c0b58359026a330a80fc403013a018c05d875d109e1fac01a86f30de2174c225850b0b0e035c15581ff1959355637986f509b2161c2c180d90a3e03ec2c84d2d80c6407a393c2f3012606fc03180bb0eba213c3f580350de635546978d2d1aa632cc26c872719a934b62e98d5f1aad1c9e2c3810906f6142c3934cc1880633042388db29983027401a80630de61bc422280790a1600dc01d8587198234b406b902a80471d7442787930eb2217c3a08d5b013a41cc6a383af1a0600d403186f121720bd41008cb1055609740b58023005a0ddc1bd816119d93f6637884dd1fb2425e18290a69fb31bcc01a84dd0b0e06fc84a9099212e426c659851f207a34bc6ac8cd502ee0dec7ec509ba13636842638da4a13713342648daca1330b941778d30a12f00d426e81bf0126018c37880bb0eba213c3f58793212e42646a9901d060242ea84cc6f309ba161c28581bf012632cc81e8d2f20a2335281ec6f1060240f280ec0630de234f46a9809d0602407284bc6f3006a13742c3850b00c61bc45c98403089611142e684710cf20c046ab509589ba424e3789094a0a304241bd8726a03f174c6564bb78ba62eda80dc2f521313ff607a84c28ecf018c6d587671b3d3ed63238a84841b174c1064f418e621e7a6afc4c700c6100c6af4d9580c6357e23884469a4f142c0b581629a4302743788301055600c437984d70969344e2e68cac9727018c3788d551b5a0274839830101d20aac2388d3f04220bbc69380bb00762e4a01ac1c90069343e14c8da4806b00d40728d089a1b33746728297094134168468d4c99df3dc46c68615093d1d8e3b180ba99a333b42678ce4970b2e1417582ed1b160a646ca4b85a11a353c6a9829917092efe5c28bbe97d31bcc3788fb4977f353c1768d94977b02ec5c9c75910be1d0403c41b380c605cc0a34035806a09fc0d941b18362414468044a18c2a12825c2c2eb21591d9e01e846d00f11d1642f87098ffe138a2f7c73110050a6637885ee852f0e7400881aa8367357c01a90a903650836031901e836706cc85b820d006a423400490930366073c7fe81b500c61be437a86f105320a5c05d81c90eba33bc68283f5109e0e745c98b8d0fd618543a2420d8366083414cc1c91a25083603181cf006a06cc004908d212642dc7fe81b5041a0a6430a829701761d7442787eb0e8a1c2483c4745852e035406380630de61bc432a81c91a223dc425a8d0f07f6102c223846d1a191c261ce86f3175508367fe81b1041a0a660e48d04841b06d41ce8f410e1208343ce88610eb602ec14bc1c9214108363788299052e0834101830d177a182c3028bbf1e662eca0d9c03501aa034c37887450cea00243b38745006a035437880d30cea002437a86f903ae0fd466881b3211a424c0e786f31a422fa484d8b8497d3073c01a908d1ffa06d40318be89a43073c01a908d1ffa06d40318d9517d33f04378864b0ca62fc20d9cd71061a035437880d30cea00d484681cf1a422e340d9909b04e22fa2690c30d01aa1bc406986751a422e4c3248d869a4300d4846828f1a99334637a86f903ae00d406a86f101a61d1433a800907ea1bcc5ee876787b635c23a2c035211a406c0049093212e19ec01a908d0ece018c01d80750e8a213c3d7831721560abc6a74767806a42340e781b503a642f46688d2119e234641ce8766a17b09ec01a50a58eb202ea84bc1d302e6336a849d0af05ca353a80dd0a900693f2e2f18d629a07340c17882f31a6d340e6a382ef1b2932b67e5825e8ec31bc48494035806a074c66d4035836a034c03186af0d4604ec01a8d03212e42f41d782ef06f60e6c862876101ba0724863901b195a1e4c84c884f1a0a1f447b34761836a0dec17790c50126035406980630de20724863901b0f2e20543b080bb214a428637986f1099e134485050c7875e1be437a81c907ea2d1285fd0bf04c543160e79078a187035437880d32125430630a8d4e9fbf0abc65d8fdf1a4142fe7b48318a17b00d485b5097806a425c85bc1c903aa342a851c863108b211434b50979a0604ec35786a3075e0dec1cd90a2a0f307246774d03806a07246814cf78de6428c1d883bd17552d163798b4517be0f0c5c2403583aa00d2658c06319ed00d66588173039e00d484b907919f5425e0da8035212e05cc07282ef1fb1425e01a81cf196205cc6799079821241e27b3c39d078900d665880351a69362639887ae996b00dc05147678212024c65a81a6806b073c1bd8cfb01263d9c072813b036a03040638063212e363c3b38035006e00ec01e8cbb1a42362405782c9055a12dc84f8d8d05c6131c7e04cb182e6039409d81cf036a018c1ec8cb106ee0f3c69a837b19f6024c84b8f671b1e1d9c01b803b007a32ec6908d89059212dc84f8d8d05c6131c7de807c8ecf073c67d81090126075c0b980e5036a035406680c700c61bcc37a86f100ee1d0442f87210ece00540a383fb0a1612d42bf8d8d0b220ffc2018d891b16120c22e50b58e8a213c859c77f03bd3d9e06980c70de207fc1038f66a12f363c238847b212e362c28f8d90a12f119c06a80cd08e211dc6c58d890812117280ac0e519eb018c03e4cb58eea21843be81de996305cc07281cf036a018c65a8cf30126) (q (ReplayFast.packedGroup 6 0x408c7fe8297073a2e9c47386151aaa368214bc50b00c6354c298851f19aa35640848177028d008e5b480d1211a024c01a806308e21d845df80bb0eb621843fc80231a9e361c2508ffd1b19008e3ae884f0fd61d6c430877501a2024c01a80630de6161c2858445052e008a3b0c76101a12f6e238803500c61bcc2c3850b1a152da606882f7211a00d45b483af1fca0f5c666837707122f6c6688d870126018c6a682ed01761d74427876b19b642040b98d0899a3136c6bb4bdb96d2034401a82f707ae0e241e983d9075e3f94666809300c613746c384d517260bb405d87590eb6217c430877b0ff212846888ce502e6078a250c40309412e4e68280d096d32da45c981bf09b2362a5c9cb6901a2423426e8bbf0126018c37986f101761d6c43087f91726353c6c58cef1b0d2e4e068908d09ba2efc049806301762da437986f121a22e4c1ce8ba71756185432a8ba50bd213546d04b9389b2354a5b4cb69037e35c25b4c0d1211a13745df809300c602ec3ad88610ff22da426a8d8d0806126a5b4c0d1211a13745df809300c602ec3ad88610eea1d6442f874108e2008c1ce89178356000c03c40238eb2217c3ff8d1700451cae02d813088931d7442787eb0eb621843ba8d5f1b2a2e4c6c640d1806a034422484c5217d112622480d1006a42fa224c44901a2032c17c80351f6635546bb444981a23f9422481b71a1111262248d871a6a00d406882f907ae0ddc049806305e2174c3954449889235fa395d00d0175112626d84491aed112e1748fc28893034426b82f9089235ec2018d5f0126433a068c0d10896363a393c6f30de2027486089168897034401a86f30d5e1a8c378844b098a424c3938da51ee232cc1cd8cd11b661cac1bd8b6b0cb62da2393c4d11b65112e0df80d10126018c39390931a0602ec3ae884f0fd61dac6d9844b19a6034439381bf0126018c01a90931a0602ec3ae884f0fd636cc22586f30b0e142c8288ce68e4f1bcc35586a30de2032c06b84d909ba135480f90ad1a8236b42f885d3189e2e946298615076e19243938bdb18a20cbc15347e7852e126a224c6f12189034622480d11a6e024c01a80630de634342c390930a16340c6c38d910de61aac35186f1087211c410685d30be21f9c6298c4f10be1c2632487089a1b024c26c84dd09aa362c6c38d8d0ba6100c8678d5e99c71fa465ec8610ff103460688449898a132426584c721262fa2068c1bf012600d403186f30dea1bc406885870b06142c8498d0301761d6c3ae8861109e1dd43fc87eb0ed60834224902319a601c47b88cb30a3e414468685910e4e03ec24fc09d05ea0362224c6f3006a161c2859093012606fc03180bb0eba213c3f5820d0eb2217c3ff8d3d20a2338c2918da8841b018c238844881a306fc049806309b2137468180bb0eb2217c3ff80d11ad634f2068c093037e018c05d875b10c21fe43ac885f0e9a135426c80d701961bc406884712142368424f849b0c2a001c65e40d1812606fc03180bb0eb621843fc875910be1d0435184dd0d5613642f884d501a208346d0902b0935083604981bf00c602ec3ae884f0fd61d6c43087750eb2217c3a080350de608341ce81ab174a03fc00880030212174c22280771a4e33b2106c093037e018c05d820d0045435603180bb0eb2217c3a08079000a32b2198c33101b1434e07d81f4a1a31d6c4308775037e024c01182970eb621843fc84c50126126c5f44cbd9aa6406c1538cbd055a029a224c439088a11241fd840321923fbc6d750cf8fd2433643087f9093543162e686850ce12e4e0df80930022100c0d5839d1725411e2c8851f1aa6338c1769046a17f1bcc2c185870d5e1a8c37a82f91fca0f5c2c88523072d36466c58cb30a3e33746c88109037a05dc807c0bb201e051a7e5c03500c61bc418383d307ae19d433c83d906ee19ec2e685e31f9642fc69e4d0b860a43123f7c4710992018c86282df060e0c046a78d37040e1fbc22283fb080643246c647ef8de21f9c3f7885f102a1ffc3cb84e704be19ec2e6866e999b06940db8ccd1a16432e1c483d6a18b132437886750cf219ec84fc5cd2189112e26884390de600d42c3850b00c6112c1fd840321923fbc84f8448a1931bcc37890c7813e12d2225c4d10de600d42c3850b00c6112c2e98d40a18b112479c84e6a17b1d7442787eb0eb2217c3ff84711abe174c84d8d30a06340c45dc4cc3a172024c0318cc31aca19f47df50b985ce0bc469850299a9234bc2e990288e9f00dc052874f10c220046b550b786f6185459c50ad89b2369284bc6f10996425c5f450ab88ee13827fec09f0de61bc425a840b004a1bdc17b8ffd01b136a66d4847b09c10a661828298a153421c03e50a78de2425a811c6f3006a42842c3850b00c636ac853851f0212051c0bb8db48ec30bdc3b04ce7a046339a689c0631a25429e6d58cb319d941460df809320a1428626c84dd1b55427e2388daca13719f4271502b80c6001c03c501f89ba36ca6b5c47109c1355e24c8ceb0992355a6a1c3db1449345e846827f1aae352433e847109cd334e01a80630de634f465984d919a6161c084850b0a3e051c0bb8d4299af018c84f8d6b19ae05dc0a54cc38126018c05d875d109e1fac01a86f30806407c66180d70b0e142c22284711a81330e04e875b10c21c943ac885f0f0a) (ReplayFast.packedGroup 6 0x17c46c585d3189d01f61f8807c8047008c0748d7e8047008c6bf407d99ee2d12011c023006a1bcc35786a30de201f426280b90992132c2638be9212e3f2c0688f711966363469f810d1fb1034608584cb0992131c5f484c50de61bc46c58da1013e12d46908d5708160e746cc847701a1042e26584c9098e2fa426280350de61abc35186f10cea0c04675810b1ee232cc6c68d3f021b0e6c672839d06f62cc2085c4c70992132c5f486f1098a19d41808ceb0cde1bcc6c5839d1752137c3008b9680fb008c085872300461bd437b810b0d1601f4049803500c61bcc10685f9021a42345df8727037e02ec3ae884f0ed60a6433e8ba9073a0a5c2c34299821604348468bbf0126018c03e80230dea1bdc345820d0e4e06fc05d875b10c21fe43ba8438821b17e410680230dea1bdc085868b00fa00d43798299089206fc0de810c8893042c681820d00461bd437b868b00fa024c03186f10e12361c69b87270cfa112404e85cd1f7e32b415690628e13042c681809300c602ec3ac885f0f56083401186f50dee1a2c37987090cfa315c5d483b706311c260858d030126018c05d875910be1d0403e80230dea1bdc345820d053201c42fc8be91a8e1c2403c846708f611dc6da8d9f08121174285852720a233b2384c09300c602ec3ad88610ff2001c24d45f9841a008c37a86f702161a2c03e85f9211a1c24393c6f30de2361c6c58d4f0cfa3dc448b4709a11a008c37a86f702161a2c03e84d90de636ac6a9867d073a2ea22fcc20d00461bd437b810b0d1601f426c829888732fa43f38d5a85331aac3518dab0be21122106c0230dea1bdc085868b00fa024c0318d611ac635b43a781bf05e6027483980bb1a621d74427876b09b200d437985870a62142c28f8cd6821701f4085820d19a2429a106c023041a13747e5903505c640f469e420d9ac6136c81e82991f961c9c6a4410b821606ae26e90a6821701f401a86f309ba042c0df81bd1b1604364678cdc821701f410684dd0126018c378810b1b1634dc81e82e31a9e081c68986790cde0324061867b1f7e0ab41588fde821701f410686450126018c37986f105ca02ec3ad88610eea10e41ce8ba7175606ac007810d021617e45d2859b0d92185e2ea90a3104917e62f18d131a7910e6049806300fa083417280bb0eba213c3c984dd0872354c5b480710bc6119c23b845f0812354221cc6f1060240f433c85cd2039083632280230126018c37986f11ac2358c0df8f7109b640f46b282991a92423c6989099040e2e9c5d58d130176185c5d2875b0d9221842ea8775104a06ac431810d0216211203ec0230de61aac35186f50dee1bc421c807d0d1608340048d870be211243b38d310ba6360c627420d80461bd437b807d0d161c24238803500c61bcc106908d0e9e361c2c3867d0892142c84f420d80461bd437b807d0d161c2421c809300c61aac3518d030be2083405d81bf1b0e11246b0420d806a1bcc3ae884f0fd63fe410644498cfa1d9a03ec70908e21bcc378864500fa0ebc18386750cf217ec2fc8c0d07a2302a03ec709214e00d4379807d037e161c28587ee80fb1c242388023012600d403186f1089242bc05d87590eb61d7442f8861109e1d043ba87eb0f261d841ce8d3721aa3f0c03c807d0b9a0ddc003816b0cf21114067850b0282059c66e44498046239c224909905c634da224c8e70e1211c404980630de202ec5b48d21060242ec2244b698126018c05d875d109e1e4c3ad88610eea1d6442f87ab0e821bc46978d4f21aa01e42e68003000a19bc0d5825d0cf60ec418c48e7804635846a48d211fb11c2601186f30dea1bdc3788709211a1374004868b0e9e239c0df8d871a9e135433e89179b1a185462a48e780461c2484684dd00121bd437b868b0e9e2efc238809300c602ec3ac885f0ffe426c6c347618126018c48b474f8de61bc48478d6d174e2eac3248ba88e1311c421c80230d561a8c37a86f709ba1a2c2f887610e9e06fc6c387670cfa1c246b047678de61bc462b8c550caa3142384c0631a621c242e9878e8e9f008c26e8723004613743b0874f0126018c05d84390d461aac2f886f50dee1a2c23887671a6e351c26a839d217a3fbc8184767812643542e98d868ec342e46c3474f8dee1be401186f101ae032c26e8761054e0aac10882dd055a024c03180bb0eb21d7442f884f0e821ffc3f5874f0ece330c6608dae8ecf11c421c84b709c619f43b3476188721a8c35585f10dea1bdc34590291ab51d3e6988d1b1ada0804696472785d234c2384c03501ae0f5c1bb80cb19fe34c2068c60d172d008e01a80d105ee008c26287090e9e343c6c384cf0e4d1d3e38484c5099a1c9e7fe8dac8e13131426484cb098e2fa414c8ffd1b41008e0118d7e894302ec866875a8047034417b806f012600d43798b69004606fc0de8ccd1fca03ec66e80d90b0e14c404c8d8b0e9e32ea011cb6901a20bdc8468093006a1bcc37a80231fca0f5c1bb83890942429c6c385870b06142c82344a18046034401a82f707ae0e245b4809300c61bcc35186f10d5a10e42388b9317b6361c17685870b0602ec29a87590a9a217c60387091819008e5b480d105ee01bc049803500c61bcc3788023170a02ec3ae884f0ed6429c2508d871b163dc46aa87271b19128617b908d00de00d437986f10b0e)))) (q (q (ReplayFast.packedGroup 6 0x33d464ec5ef09c1325e2e48ba8992b136422e4c91909e01d2647c341073d323631f84be980f13ac6034c8b8ade161a644c0c301820f4a168c2d1059e1c1a643c7f71fc532161838676970b0ac401b8b8498af0f641ea4c558e6201e2628c40908bd302e073847b10c5301e39987b4880310042dd4be9805a058a5edc3fd088d0b5e087816085a70b5c38282d2977f0b848228294976f0c1c1e94ba98812121421b4ba780aa03cc16780ae974b18dc3834b97805a04641b782529093172421b4813902621225c9c73119e91fae0db80390fd52e1614a8f4100e92da631c82d88f37025415782030f352d9e7a0807890cf1f841ef440d881e103435b48638cfa132c2714861838e07ca42fc7890f3d215e171884d81c2010415a884c87330e640b1484f8e8640dc05243998dbe0e4a1c8c3910d520e623a7c0670e9d1f5603187d48f370b843cd476b803e1daa426c0912025029e04880a69097019c656484780e23d6a3c7c0690f1d08f6096823c81a301b4068484181d242aa0d5c1b9035506ce0dc81b2906f13246ca4835812232d2418c2e9204d01e6031807880eb018c03a407b80c601ea03bc06300ed0976033825c852b025414a41a9812606a2223c069088d028e04880a2893b025c24e444580d21112130c06704c10996033826484c7019c131414780ca051a0a4c0650291052e032814a828b01940a2449b812e126a052c0910149209e42b8846902f215c413481190ae20423e1c8570f851e9643187a48e53213c3944789909e1e223fbc85f21491c8642f87208fc7217c3fb47e18fc61f823e7c7e30f9d1efe3f187be8f531f8c3d44813902e204a406c81710191fd640b87f4905721044184829908220a23f9c8410fe52076420881c8e67219c399482390ce20aa403c86710451f5e3eb88068fcb1f5c3f24815902a20da3c5c8150f151e0641a87808e4b2184392478790c21e1a34bc84d0d2d212642586969087212434b473390861a5a00ac73300291cb639680148e531ca400a47258e4a0052390c72100291fae07280630fd50f161ce81bf05d60f12225c0670895069e0db81a6968b02747bc412f80b204ba1b8c6bd06e10dce35e83728c571bc4315427580de09d2155c09d05550a8e04e82a2854b027415242a7813a0a9a48bc09d1e690aa604e82a88c5f1bc4317456f8de615ba22fc07108bd0586036816082cf01b40b3416980da05a2047c06b011d02be04c80ae82cb01b40b2416380da058a2e5c6bb0b9518b6378862c8c631bc431846298de218a21b7c6bd06dd0dd635e837486db1af41b641af813606ba230c07108c1118e038846288bb01c422e48e788223d62467c0511e9521160378f228047008c65247fd804632423fcc023192d1e6e3cd82948fdf18fc38347eba10e01d23f3c1c500da061c7ee41a78126040c0d347d588f642a23e8c5b100651e76036879c8f4f21043d347a180a604c23cec1d302c11e5e1d482d48f270eac3bcc64305a91dd617280eb07b60c4a3b9d0090f391dbe38e83a91e5d1db632184ba8b0316041d481f28ed700bc09b47678392162c0fa446580e211923b0c5830b0a13c42b7475f8f421de23aec8150fa90fde1778067037e3d9c7e18793109e1f421f7c3f70dfe0fba3adc7d70ff91d6642f87728e9f3f0c1478ffa8e5f024407082b50082028a01ad069006906c600a872f0f2d06ae080816d028900d667c8d71006a0a043a78035211a06ac0118c91193e1bd437b8ca70d1606c23a7c0350e4f09f425a4709838a036225ac02319290a5e0a8811e84bf102421b407d88aa14d201acd71006a01f20d8c0230de2323c651839d0c2a41220a6c06704bd03460c68601011d02ee3af80ba80fb1be435786a30dea0e4c03e40358de200d406380d3036a034467d8cfd19e6025c03382ef218606c4680908920360a9c2678cf119560ab402080a701be41e2068c14d1af60a5c681803503920344844901b0512024c0118c8d194e32246458c8500ce133c020844981be410a068c6af0d4611241cd829701a111260e98034852f430c01a420d8ab216420a6c023089103461448023191e0e743844035806a406c37b84be814f40fc0534035806a42540d881bf037a36346a78d8719ba32cc30a80d0806b008c25a909503620a5c39384490d5e1a8c1cd820d0de61bc41ce80351a7e33946d78067040e04241bd8b3f1672195413284d90b0e1e5c28588150ede053201ac39d0d5e1a8c1cd86f30de21d3c5d380350c2a0dec6a3474f873a1bcc59847278046112435190950d5617c414b81b10d5e12d41cd839d0e4e34fc6728daf1fde0dec59b4727852e42540d886af0d4612d41cd87268e8b27dc1de8a0e8e4f0e74144870980461bc46468c87216e329a14bd09503621abc35184b50736083401186f3191e353c6978cd500ce04241bd829709b2161c285814d0eda20d43ca82831a32080412e42978de61aac3518d530be20a5c5b344b59a9a425425a81b08bf30c8406c44df8646036225ac28900461aac35186f1191a325c64f8ca7073a185465985f1176e3272106c20d05d60ba469b420d841a353a224c289192d0a661ed81dc806b0a646764023806a008c67c44398b1614d214cc61519a900d601a8fc6852f356c2e98d2e841b0bbc697410d81761d143ac410b9fd61d02068cd371b0e1bcc35586a30de2) (q (ReplayFast.packedGroup 6 0x5c2e38436a29719043834d2187fa34828a4cdad1eb5451e6c48316a28b37740ba8dbea28344f48a08dbb00da01ac8a1c16d1b7d4506036913d00d6371289fc021002e04c289ed13d02e605e470e513d9c4205bc725501da03a06a289dc0cd017e07d289cc3dd226f1f8443751358f6e0d7a897c60f225d44ce320824d1b5736ac1b6513180de01b41a68396a25f009400b8607086e01c40358ef11bb63ba423688fea25b181c21b512b8e8e1fb42388445000e01da894c2e310951e3e3c7814c9f1706f40df8f8aa24f149c0c88162a24b0ff42358444a2470804890c2f1029931562708c551005447e02580f1011d447626d845ea1970c0c865511b818a030c33c51198b16067a88bc0f3015d4456279911388321ada888c18702c509961748264a21f208c3da510d93d604944a1510b90a6206c2dd51098dbe1ada7b2c71d1ec9441e3498360a20b1094881c5970b7544060e3901aa1ff12b426050fd8b2e20644118618a1f7191c2cd8618a1f302340cf50f7877a0f7a668c09f013a334287ac3f106121a02879ceed1bbe11b477a50f19d4a3abc30a8eb4a1df165c2de8dad9b5a2082875d0eb111543b604c809d0c82093416d50eb81320274193824105a5224612083749117222c44850e98caa3962873c2b51c0143962018fe6a1c717fc13a50e1813e026464690df891e12f2646c09f013200ac00c8c8d086e12f2646c09f01323232456c54f2149222e456888aa1bb07bc1fc48ad915a220286dcf290e19436604f809921b522b604f809921b222b486dc637097d436686788b101960324063809d0c260f5c460867507863e9a86bc62f0c6218cc33b50d58c8a1c32868c549024a3e72867c63b217d43362de90c5903a1eea85cc3a90132027419790b880fb1b6c03e50c3899e198c40a905aa1830f0c1e84e0785660abc7034e8990a61edc8354dfb9bf60ac474450bf813e026425f50bd90ee049444350bb8da63e0a2eec5dd0d6d42be1d590aea17318f416c47cd90561f3285bc5970b7942be12082da8e7b0dfc39e885ca15b0a0c1fc4d8b8d7a362a855c027018e05a444c90a9813e026c853c4f10add402601b900900ed429636b86eea143209c4354f4b87523d2a84fc6d70aaa3e0284ccfd70289144634686910a21425e10d821d0d6d425604a82e120b5424e2c58584a11f019c1008720a11b04247fe5089840208b2840c12d06e941e60bb814aa0e707340d750658d921c32831c0fb20a3071c06c504f81f641260e480d8a08f3bac23b8efca08b38d423b8e30a087136c23142bd85ea0af481ec211054540d6027808e90cb219442850318b8240ae79886e68b7f165c2df502980ba32b2813cd4d0c35408e340873910b1407e6aa8f269a37346c222475b8eb600525dfc615177d396e23d84771cb54076801875301493f76071867d00823f72051d0830145406e04e82ff01b1404e7b890118c6e18aa807c0e700e940360e383d4a0131d0c81b88349ffb01948074ffb81ee06640474fef8b5a1b7435b4fe9818a030c33a477385c20c4c3b982929fc718fc2e54fdf85c2080c15782949fbb0ad40519011062d3f6633e83189f97072c08b81689f8f147c7e1c4d908c536ce2698db29f671b6437747dd8f721f727d3c28f0c923b227bcc3c31f4d3d9e17c83d69eb716542de4f598bae3d4e40388189e970c9c1fc4f4184820db279ac7170e0d04e608881ae826704e400d81329e5f19243864cdd8d721c4c66e4f238c661c1a6dac4dd0ced36ce208845e9b5f1a4c2df4dad8f7e0d726d5c6b30b9536a621285ba9b4b10747bb43a3876e0e8a15cc091012a0ae26c7c6c10b4a12b46c786289b431b7c1ca4d9f874e09241ba4d998e321c1a6cac08d0345364638c85909b1f19143854d8d867e0ef41bf4d8b874e1c1a6c1c34d06e135ee1d3836e9aef12b42b74d6d8f961ee482b4d6b8dbe05641ca4d65815612fa6b1c5a50c51358638d833507f1356e17f83d29ab31aec3f743318b52169c019431f863e0cc26abc6c50dd2355683a83de85730c3415c4d5386820e926a8c2110549353e04b80951a8d353642a882e9a930c9c1f84d478b2e18726a0c2ff20c934fe04b84cf0fed34f604c80f301b134de38284ba9a631024241845c9a5f413c8634d2da06e1fa2085c447021601e2693c5ab0c51348601e846d088e346e08580769a33072c08b81ae8d0b1a1419d4d17823a06ba689c1c106f605125c2c0e705d2081c5c24d1182c205a429181a29a1f0444686c1c3035d342e20485311929329631a8ca4977f0abc1018bbe9a13163c38347d1807601e22f6c5b30fa117ae0178113022a11942f585ed0d6d341631b8cd29a0716d435b4d0181a607ca67fc2f906751f4e20a84130d6d0fb604a82eb1fd10fae1f683eb0e0d0f163e983c499fb043c0c4813099f70d341b64cf989b2119267bc4cb09923bec77785e3090a117a679c0f5201533c603681d101b133be01b8477109e01da676c6370c5d33ae16580ae99cf061c0f9470980da1c22672c0dd006e01d266ec63b0e0d335e0ea8ca690bf080c14a885f04613356098813902260db2669c6770cea33462d5862e999b0ff42224cc38cce0362660c10f02d132ee2e6845e996b058c017845c9967077c05290370ef932b62068436995713746424ca7860e3d4a652c5a50c5d328e319862e993f) (ReplayFast.packedGroup 6 0x1b043638afe98ab03a462a4f798d9a3de2688c1d31a21363e31b8d8e87db06fc1f647d581d21f525cbc10f172d095e06f8256a2571b248c24e0781d244aa6fdce071bf53f660778fd88bd7136c2f5518f8d8a463a653c099194d422601d9088a373038c052506385f2418a849c1c9212533be0718cee81a303dc06847eb82f21faa7acc4c71eb1465e0e7919691bb03d446e5193807e464a8a9c71b22a544460e29110a19707448654f8d877a3e328dbc555214920d606e88349ac718d46b150ed875643b2456c7151159245e17e8916a36b015412951b38bfa183422f40138ba6004a8d8c093012a354a8d7c4dd235b0c0406c4d3189b2147c69842bb84520aea8d5c8550dcd46a641d8680a34f006c0178436a34b353437451a38d6a0e5a660c1671982068a3c7c4d70602189c339401380261e3a8d0c8032135467e26e919d83aa160a132c20704c9466e02c8136a31f14ec2758514a2ef24ec2a2894aa2cb1b3c36286cb18f9458636f86dd08c144ee8998c1f0c8e3092899c64f0c923062890c6df0a620e5a051c03701451f1629487c4994f01ac0788ca69fb73f6c0a5510b84020bbc12e4cfd809a33f2859c1cf027142562d7803287c31b041f0500f8e361a2a7acc3ff093534262f1911c81470374051807499cf07140798ce699d70eac8994c578c6e16c42558628924300e4807467183a20f52107c20f04e919be33780d70ce124762ca8f5b0c9e3d6246ec2c110e3015c057484988ea038c264853d1e7644923d1c80309c11e260288493011d1cfe361859522161b9a344c7ed0dcd1a1e2e9912088771d443c4823087c31cfc3854257807e32ca119c79104b907f60dc80eb1ff906ae14987a32129018606680bf03e50096012806b00c206ac0fe816f02e237720fec1ab046601b40358dbf08e6395a0d5c1ab00c20094090858b228106ae0308025024245040b5913a80c301840fe916100de01b42c5810b123a095c46e8391075e06aa12bc10b123a01ac0368dbf00de372c1bd81aba2de2482030c1fd00d6376c11984c9004a01b46df810100de372c09080cf019a01840cd8dc510e206e407683e117de344c0d581471ba60ddc21d825701761e0462b81e284af21c4035806d1b7e04040378dcb00c20b8c12b8dcf0e5201141428dc687c301ac0368dbf037242ca0fec3e101ce08cc2388ecf07c20374119847100d612d405f80171afa383c0fe86870d1233ac38341fda2c201c4119847122ca0f8406e8e0f01ca45dc6be806b096a033c05f84b907d60cec1658d0903f90f86012803900ea1d0c1f08849004a08cc2389037007212dc0528e0e90930094119847100da3954080806f1d621d0401c84671dee025c201908f10923a428bac25305150f86119846d08e23ba2119c07104660f848a78ef087c3463c8ba858b07c123ee303855c87c301c48c7806d1ca645d429b806f1d5a042c48e919b07c20ebc1bd839111b90f860388ecd03ae3b7c1f488fb07c241d4375519b88ce01bc035830910920a2a8bac23300e245d21f1c30d07c5466621285391e31463e0388e7704660394012803900e201b48c78e52a32f15b4795518f8372463a8cac1b901ca463a8c9c0df01490e6e36f839aa3231bf4261518f82e642d403a518d90b21baa39ac73509c9462e100825ca3130edc7d35187851e3c928c2c64f0ba91cee39d86eaa307193c1de9064a303375c23c8ee6a2ff11cc2358dd4a2c301c48b09175a2ea11cc8bcc4711df945d68bd8ef29b2f368c23b8d96804b45d48bc847308e2009477e517d84520d8c86285c0a2f300948ba807122f245ee23d8ef0a2f301c47794cb985d232e28bac02522c145be4329060a2c301c40358dd71bba11bc6ed47ad8f0e1eb26dbc6c720963e122e3c021002e04da012d16f113600948ba8467019e02fc037806d00d6162c2c4917908d244fc0b584b51b9636fc6498dd51b8a171c38391611b8604246db82f105d20bbc1718ddf1b9a374c6e782bf07ca1a126dbc46900d637542338db700de372c4248dc7040203b40368dbf037213247fe8441109545e6012806b1bb5144628885d4a2eb0094119c06b00e2375a012c02508ee10740389164804b226c8b7846700e201bc036806122ea162c8bc80e522f645840128ef11caa399c758809302122124748803b040232c43a090070e4210ec0d94025804a005c23384370b6e0394038806f004211c475688491d1e00ec1008cb10e861e1c1198359026d45ee8a78ee8a2f301c48bbce7908e239da8bac021002e05ac098517390a61edc7c2516fa2de01c4719516fa2de11c471a51718bee10da8b7c06b1b7545b637287ed8e662142005c7ed205a3d74819800b028d45ae35886a50a6945a6110806f00d60a2a224c0930891459e3db83629cc306e473051659de2458e2368ee89093009400b8848a2c3033409c515fa2161baa8aec6c10e15456e2568628a2b308048945157876e3e828a8c403093542360de908ca25f1edc1ae512d8b2a16ea6ecc2290b8136de0358091012e36dc25b8dd8821744bc085846700e201ac012801722a2375c896914ea2a3119c0358025002e11c4234915091ff453c6eb410b8c1e23fa009c013000a042a8aac4eb1f2d454e1d4832f07f145468968dd4a28301b40359140a29f11c423b8ee6a29b1d047f584449a5b34b405245c7804a))) (q (ReplayFast.packedGroup 6 0xedc1ef5321869a44221ccc39907211cf6360873d1f212d4636e8b910d6d2cf659e8b50a63f0edc5964bc187622f0298ec409261d4c6e688819aa6330e5c98bc11b0d6d4c567688e93055e3b12989c6df23cd4c46317866905454c3e1a7835100652e461a98b90a5ef01bc06792f6a61b074c0d04b9186aa00ca5a8cb9107862d42977c39707260bfc0e883d297af4bbc5eb4c6b8dbe13d41aa86b69827304c635530b82b20e42984c6b507252cbe1db83bd165d304e2a28c12972b15145ca53079dc63b441ed8e7aa60b0ec44b953039ba638bc0bc8e74a60313e42b74b3d877a0edc59e507b876e0e7c83d8710a5ff044c08a86b696c71b045b152fd86aa0e4a97dc1c707a54be61db91cea5ef01b406692f587a60e42979c6c31875215642a915ca5e30ef47d652eba5d6151c29c8998a5db4bb42a3853912ed4bbe29d854912ed4bb64ba853d178d4bae602853d13154ba6142836ca5cf0ebc79752e58a7615244c949899312151c29e8c02987f26ec29e8c3e97af2f5c29e897ea57f4afc25f52e38d824b86280902aa5bf14ec2a4894e97ff151429d8bfe97ef151429d8bf69313262429c899695a72b4c29e8952a5bb1e7429a52db8d821b1462052d98d821b1c5be52d5851a4b5296bc33b05154b5624c861ca5a7030c06083d4a5a3102423052cf8b2e1862966c1411cad4b2e958836ca5930ef41ee52c78c92408c7c852c58ab23642961c54d0b21477e32391dea5830c3489c4b638d961b345b152bf89aa34ba95ec86723f94aee65e8800a5731c542ab8590a56f03142c352b59fa63d6a927c229249d493692685bca12b1b6c35b85ad8b5a4252924d24900654ace42a925690cb1b04432522582760e428c6d18d0b7936b638d92248b7f36b42df52b18472091c01952af9e664ab61108f6e904f0cfc3668826a557116c2f852a98dbe3e92953c63b09853c862798fee8f531ea4790518d903a4632952c24706e506ae17081aa9f7f03bc33e82e71f7d45b6363916ca5030cfc9404f318dca3cc485b498d8a9214ec4c650dba1b620e2940c59709d61ccc40c87b50b7e141c1b04c6984f60e5a630cc61250231a2951c33f024a0d7a950d02f216d3f3694e8fcd0e214a7e110836ca1c7438c14551d1a3a24a762cb861a8f5342dc3d48820a537431485b50ef845243ba3efc7df07b94a663ee835ea52f1f4c23252898a6a13642c14bf980a604d24c2d28917f214f44c25295818a16123efc7390fbd4a4e24c84baa52313cc35b528f8c924952946c4992517107425d52898a72151c4c652878c9247f25fec6c917f94a161868680a5071a9c2b752818c8e318a93fc6fd07f149f632486cd0e1549ee42c88290bad400e10187290f3e0a4a396d0030e590e6e0ac839aa4f3192433f5277861a1cda93ac42f0b9549b693689a4a4e715142a48984a04f409c37347ed8d86166c3f68fa2a4e31b34386526f8b36195430d526d8a8e304239dc73b0a1149ae26a8584a4d349a429d854517f149a660885391869499e19f8688a4cb1b0436386c316f1498e2cd86470c35498636386c515ed497e92f85430a962fe292fc9850a7e263292ec5a9043d496e36386c51685496618683dca4af19248ae5139a2721c3292ad02320c1494e26d845ca4a308a4360924fa44e4182926c68f1b59492e191828a98db166c63652498dba16bc35b524785fe0a92922d2410b79490e7db84c2a4833cc4372515981d6456290bc655242e3f3483251cd8c7a473239bc7370dcd48fe32283090d1540ae8159102a47b485c7e69236a47704948b3523980ba10da8f7d1ef242d48de32a86c90e1545b619f916ca463110429f9230a46b205c2ea5231a4621ba2919c80710a148c642c88290ba948be1148595219b433490c522d8b2a1b0c799522b867e1b4439952298b3619548ef522790a61edc1ae86931e65489619a83f0a4471b741cb5221824a24ea90fc335201d137e19b84dea43b1b0c373521b8452486619f835ca227105c8894c2f8a7630ba1b1c22906c5485e2cd86550c3148567e6861891b7009446d521386120b5220cc4190b69484626b868aa41f1954832486790ce21ba906c24505a9482e36a85f0a4131b6c2f851db8752476a8b3d1670dd1481e06a83d4a40b0ea479a490f804a243a80fc3bd203d480e0e683d2a40300bc00f8134a3ff13cc019508ba1161b928fec6cd077a1c328fdc419218d1a262cd86c30d1147e61db90611efe323a8fbd0571f3241828fac4d706020aac01890c6a34b1b0c8d290faa3e747b442ac85510d547c63278faca3df1b048d5882ea3930c9c8e451ed8d92193c3855045a08a36ea60dc6490caa306a630c6490caa31828f5c125129947a6195868aa2cf459c42951e789ea1ada49cc12512710436077810ca08f411c6ee51e589ae403a8f1c3b70e19478666081a09e6b1ae479a4f879aa63e1c835486590ca1ba28efc4410ba90f8632483e0a3bb3e4437286c5163d476e19382dca3b344cc61051d79e52473a8eac6491f5945ce8b98f26a3a71efc7c251d1905621b4386424f886a093c2e5485590aa41828e7c64f20c94736197900ea39704944a051c9848a0b7244bc025112d471e10b82fd0555471608881368387070c0fc51c386520b728e0c3c320aa41ec38651bf905643ea592cb250caa2caa8dec64f218146ee1808674a30b) (q (ReplayFast.packedGroup 6 0x42843874ad3a5be2b4a79ac6bd2279380637886371e692eb65d683c316d9034651580d1249e4e64538860b14de29ac38286fd0c9e38041848327139e18fc31b8a6914da4b9c8d44e0187e20ebc8e7886d1c02181c53453a387a24d9c92a5399a49e29ac068863b23e629ba927c0d10c7628ac0689399249d4e869b38f2ea5cf20b494e828f142d493e53785ff249e18fc534524f94e21b0438286fd20c22144794924f139e0c9c31c83f125ce29b2927ca710d82493c4f49235273f285c50083c322dd4e6651582210c7e29a49cc8a6b0bfe29c43608f330b2e18dc53653998e0a1bf487a8a6f27324e763058a70a1eb193c7ad939310360ebc41d90f4a7370f241f853999eb6207442c9060a6cf0ebc9b3539783ca4e461e583eea6eb0ebc12a8392a6d320a44365235874e33ea700c64f0b2a207441487390b7644ac33f84690c1e28f2068ca2b246a214c42c885110361ce479480d10bfe1c5c535860714d24da43058a6f0c9e473c7ad8681075e0c241f883a91c014da691a88530c0e29a42ff8a6b10364dd2068c0d114d2181453793690c9e17dc5355369945648d49cb8a70a2bb0e9c44ec24919f503465158a71246a214479480d122ba29c4360936914de273c92789e9113a48d442987c90c8a19243278a6d14d616ac3159391142d4e562598a5aa7230a3448b839f075e0f0c500834d255f1b741c9489d8d260cf495740d194564da45378a710d8248d442887c11e52216442987c90f6e227444d83a9064e4e448ed82d5051a4e54536829f142e03441e891cf191e191453589e90b56349c7a08cfb06ea0cf435483511402014c1be803304aa10442f840d194560ebc1e18a0107de4e5c3278a6b04e20a2c1c8804b01a14e5e4288f2922b94e563249332a72308841209396a6d329c49b489cf066a0ea438d83f1075e0f4432291cca6d348d4429881b14e217f4535871b0d82493c7ad89e904423dbc3578d8aa46b4da4537906114e217fc303860f14d629a451e85950c9e48d418482890d0220ec41e881b102e16ec895846d08d2376a91ad36914de418453885ff14d6193c3038a690b2a1c5c91a89cf27224e643408e01272a16f41d38821142e27a43df906a9c03273c11482b5055e27a41d38f6f06ea0fc41fc834f20a62d147005399907620e440d8f291eb6473c11483af13d20e9c1f85391a72229bc9b4c60b26d14e469c88a6b0442193c8308a710e2e181c5348f5b2726208440d83af0f7e20ec340830907e20e9c9cbca1720d627a29c8c5ff26d148d61d48327272229a491a822126d24e562ff871714d60fc41d793930c1629ba9c9d1cf205e3d6a91ad39114d20c9c1d482dd20c229c42ff871714d60fc41fc86c90b2a0ebc07981c703ea427c526860b0c1e29bc51e91cf0c9e110491a886aa723181c9b4d06114e14cce2cb881d10564da42de43f58c924ccc1fa830924a94e3e3798d8aa71b017470143eb87d607ca84dc0ef21352ef60318bbca24b13242869124a717027417e80d8a71313342018444854f040c0db81a8843b0a9c151821d0c514e1e08b9196a377189c8dd53858b4a18aa9c1ceb306f63b8a9c0c0e700f10ece1d983dca6ff1804470537d9f12415a46cc3b711b14dee08084ef0a254de612d85d6922b1b7c48a537786820e8263ac0e503ba31d403b537584423d6a9b9c3410e654dc601d8c54a6df00ec9b6c4c918a94dae1a383b106f94da694e8221051a0b529b3c30907e1442e1d58f94836308040d8910aa3930ea48e4491d8d922472703c4c91c0d3f661738fd8a6c705b49b14ebd8c663af29b2c3a71ac1093e321824ea3eb189c8fa4ca783aa329a87fc63721fd44460879110a6b71b64861c71526b53e2e04b90c297e701945f94cf7836e3e2a342c2fb0d091d3e2638cf685230a443a7400b80ca002a9b1c1b926554d8623b803d00ed346e0b98e0708e23d740d980110006346a846c09321190cb60278f8e863b0cb418e80d8a6bf01340474f4187563d029aec3ab0e0d4d6e2ad86eea6b305a49abc35106dd35566aa86e6a6ab0bec8275299a5324c8a9a9c08d02b2154c0cf53519c6e37740b78e56a69f034c06a8674a69b18ac48b85f0a6973b447498e1110ae3aca9a4c099013e13029a3c09b013e15ba9a2cdb309754d0e0ae8396a6272e4498947618136027c0638760a68305441cb533f8d4e1aa408f533d988614e4615533b876e2c0a5e4cbc90caa2f2a997c6b30d4a0e52979c5a904764a46134821ea3cf0e5c1ca826d07a530162a2853b180925761db895c97eb016c09a4b7f96fe2fd28b2c6df2521450e8b292f2a27b0d347f7510f8cd218aa15bc28f056d439e29d8545178d3afe89e8dc5228636ea667d10f0c351ff666787fc9d7b19943154e8b855e323a742c6db23cd3a0e75d90e71d0537ee6fd8ebc9c133b1476882b11c21380e04f932e9bfb37f475f8e0905663a2a6fecdfd055e0ad47014dfd9bfa0ac47424aa1877a0edc5505339876e0e8217ac2f5054d44262789108a66f0bd417d862aa66b0bd41515333875e0f420e5c1cb02c53a367658e0b056a3a328dcc04323714cc60e5811702c14cbe2058032a65b035c151532b8202051a994c2ff055543268648034a64f0e5c1c981d102c54ade06092b6a4d749ac2b75325860e19e26c6c4d908bd2f163668d8c96ff2f141d88b7ea647) (ReplayFast.packedGroup 6 0x52d632085caa9674fa482a82950ebf1d7c0d4473d87860d1c0a085430e7952c614793e8a95f165c8b654ad83aa1612a55c4ad19d952a605780c31eee0a92a53c6fd0975525635986a50725414618390509e5705ac0998ebe93030444795496b81d652524aec95d13020ef41e1896aa94b04041bd81b0a9470e9c7ca54a180ae380aa4fc66f0cee135c317549da4da38daa4dc5e320855266238946e8f1708c43c58748a92f01c406c802b08bd5256173903297b713240dc817508de14345ed800d28b52f6e0ba846f037214340054387899211a45ed421984320e1c13a54938b4a172aa48c1bb053137c62048df0a91f179433b4fd79fae051aa46c37b04b915a62c385690ada35daa45c6371a4d52263a587d710814ea626493a8a90f178c7e3548581ca05fc03b400b80161112a41c01f011d33362348ccc9faf3f5c67a5481a12e0aaaa3fc0e9177951f60e88168a8f7131c1ff849ca8f309f41f7410d8cfa043298bc119262d322e0ea8627191551de33e8316a8eb06ec17287f6a8e7025417590329fab09747ea8cf4a8e3074c0b1400f801e0972a37c0e900f14fde26a93f69ed33da4131530581de0bc42388012a4e70abc4184f1b902a20120f0c77507b606ec0f045e181de132c33e84e48bbb17842ee4df1890a34226f5cdf11bd611c478d4df188d211b46f8526da4e649b2725c36d1f2a2e2e02c813097134874919946e966f2e2c5dd83b116f12cd65ba8be707622ed2551caa316920f0c5c44aa3877a0edc59a452597160ef41db8b368a37149428d86b695432a845518ab107862b1a550caa1155e0ec455f498192ba4c144c0495d92ba25a25c3ce7b1b8a05dc7254b7f967a2dfa5a3cb4707862e1aa37c5950bb151b65c88da0a8d724c409289c0a8d305cc0a55467838a058aa23c095288d402606e9008a8cb014c09b52e7a5ce18544008cbd0939518e02d8136a897512c16d546181d211ec27385ef00ed517e0e6811ea817015ca05545d881610daa2dcffd00160044222495f928a04944f6495d92ba257a8f5d1eb13e9482e2d5920aa8b30edc50b4b33876e0ef459954578b061d8406c531f877a4c7a5eccba316ca0ec45ec4bfd8d962ff2a2acd8b0265514e00e8031086d3dae02d8f6aa8a3027c04e8ca2922714ec4894f7f9e4e3dfc79250af8132027485751c98c824722a25c0190052512aa27c0ef276d352606480c707ae352287bd0f71f195136013801902612da604c809d16d1512e19582528ec31bcc0658760a893026404e86fd0dfe0b6aa23c2eb17e55116669862ca88739d40b98e4ea88305bc717529986824a62872c4cd21c94a0e04f809b250550fe0cb8130a87b1c6c6c550d78196032404f809d21ad50ee3f887629a93026404e888b07520c9c49486fd05b124a61d48d4891db232c494828f11d950e68678cd2a86f36cc25f5435806200bc1ab5433805e13dc9ddd3bb0add50c65198a37239e28baa17d241220550b632486c10dca4b1c9fd8858a857027404f8ca4a8530eac12082d4a84f0b047db540389ae3212594c6b90d7a500c594542581ee40d2a11cf5b0bae088412a828a9a4b11c469254218be21842897d0b9111536be40d8daf225d359e07480e71acd507e6c48318829304040a44209840208241ae504b8d8e412c90c541d8d260d727e9cfd30b75506e2bb80d8a29308a48a4541985120fe26cdc47908f6366aa0bc201029b0b8c0a6541589921382696c0e31a5a4e22a09c27505154cae0e0932aa6c303a49b0541183de35826aac6c71aa9503e0e481f8a81b014412f540b8d76097aa04c549133d501e09289f2a80b15244c75403824a26eaa00c6fb27ff07b42c852a1a5423cba9fec6390b5618aa813c59b0c8e409a909c3b11e4a0f741469212a7f70c2499947a9851e1ea29fcc51f11cd4fde20b8569218d4fd697f8032a7e742cc2b753f18452489a9aac0e719614c4e07b81f49d474c4c0194ac589ba4d521a1c34306bd2b0e5638ac3239e2b1274dcea31d3e132c74d4ea3899213447514e7381d2039473953ef87b60b9442653ed8de61c1a864d0c9081600d29f5d1050a8a49029f4c3c3068e0e7a9f3c6490c354f969db929c8ceb137433a4ebd8b563af284dc4cb21354f8e3c890370e5d4f863328d26a7bf4e4c4df4c39987214f44da530985de098a5f6c6a726112e2e5f68b8b07862d2a009c4d100254f7606e80788ec706ec0768762a26f137433950f7a26e43da21dc041056a10ec39753db8f161d529ecc3a707f119d6183867483c307843d8c7810f6145168a2817f02e6395a9ebcff303514f560848146a7a704240d453d1a12e0a8a9e7c7d709c14f3601b9194a7970ac41708312a793172492753c7a12e2d129e2cd8906254f0e20184cd088d4f0601b8076a77f046c0b453bd868e0e8254dca9b20ae2af29ddc1cf035d4ee60e98166a76f080c15787729f83025417082af1f814ed6756837b1dbd4ece307911ea7631c542c853af81da077a0e5c11703954eb6026813483f703dc0fd53ab82ce0594060801b011d1196269841108c94ea623784e0a70b18d49c2438180ca019c1c053a7a23e0a2a3cbc63d0f2d4e960878164a49b05640d05227a44e1a349265227a44e1b9a8a3c0e7228e01e29ccc4ef0e494b9e26384e2a49f017412951a9a61e00cc095836ea27b1b0c32a870aa143))))) (q (q (q (ReplayFast.packedGroup 6 0x252a8f3cb0120aa2bca085ca7302160ea451583ab13d2285c8ab834129fa21a43db850306bd2e263618b888217042c53850a79ab60b4a7bec3b127790d5e1db83b11419090ea2c8a2a8217181c1d483ab0c1e54ec90a854f0aaa07dc09985230af612a436b84f10e061be42ff857d02163df4a2b90a70486479c75f911f050e0a0416990970b6a54cc35b801b06ad479e27886d72a76183c90a85ff0afa1be43818f7d214e12642aa953c84874d1c1d4824323cd54f64a28947247a2532765cee11d9619f47724f7d9a2e3df40d752158dae13c438186f91aee15f468b81af0d6e006c2d28cad1eed1c4690a8710aa771bfc8525537895a12fa121c3a925ee12a42568b912a6e02b412182d2aa733ca47c655379ab6471c1c855359c5e39d40b68e4eaa670b4c14582ab0186023aa98c27f238e0b4a175c2ef05d63a92a91c20127c651a2a2bc31b0652515a9bec84504ea0c149c24b35a6fa455a551caa316694dde1db9376a9031aa435086af0d6a5202a73c11928f941b61e1906ca9cb1b1c3608b6483bf06dc0ef548d8d92548aa34c2ef29192f6e0768bdaa86706e4a3444a9895250ca9e5c0e1279545462669150827f1c5c09f54d98de25362a5cc06b29cd33362648ccca803190ca5c53e1871253929eec63b097539ce0738e72a78303749e04797865e1e5a9eac03727b94e2e2ac9400a377135c8dd532180de4e2a8a1c6e322854c6631993e0a34303ac8d0432d80d60cb2988c355263148c631993109f7f132c7df51e58d8a48c23a7c4c50e9d1f560bf87d4972f006c5cb51ad8d7a4c82884c6f32211450e3609142931354544c451a38c7647928c0c8e7097d3e3e314862f09b646b277cc0591f1d077e06f81de85ef0bdc8274d13837a4f5241bd4a70b21003e5f78cdf001e344a3f8c0650382416a1c3c7f1070e38423f8c2010d0e3fd43a08041293237749f185e185123b421c3c2010d0e1e643f885d3070e3bac2f084b71df1178610086870f321f5c20188370bc23b4241bc5d322461e643f88837051237728bfc3010c4e354278cc6a7234537b66f6917f1bd537b68c08ded1e3123fe47f8ef0aa5f18fc21884baaa131c5ca84552d876242ea0c0c141030154ae1e191f08a2311042884e7d8cfa39f2a60c1c9298154a63228854a1770d1c85d552784da09c43395023a0461b9aa5dc64f07a14b361388390a41b193c36490da827f1b54377413d827e04f47f3514b8d76452a862c54325993c7e02b91169bdb37b478f4c838c820ea4193920c99030ea438d94ba98ff10dc02b84be86c316f4862836098f33b1c70982b11da531de63b8c790caa31fa63bc6490c9e31da63ecc7d1906191c6405443a886374aa92d1a9025a3e52a91c59b0caa175aa90c1bb10c916be2d585af0555547e25693f309f204c402d805321fd54762a48998aa3716548f693692255546631786292a2f0c0433b4d8b8e3a362a86dd0db0cfd54562a285490a76260a7d4c0951f51544e02d8436aa2314d408792dc86c30d041b0550f9cda39340b98dcaaa1b0a2ca85c30304e954261d3950786da1aa437751d7a3ae2062a82c1eb29f1524e31a9492aa070d1c85154238b2a21a4435881b102e508a7c4c2291f115076114881b0f6e50742de50d58b261a3486a862aaa0352aca7fc6b11aed53f61db88649d133a247c84ca38bda328aa7dc523039553e619983f89a37132468d54f78372077aa54c52327711a5e2ca86cf0d2d0fae25693f2858703ec1f540558b4a52ac31f949321fe084402a82c3295153d638b83a707e51446367880f100e1442a64c4d529914c76038931ca9e7016c9008436814302841588e82a9e31f4c22e54ef803a00b40984d0181863402a76c05b195953ae02b8caca9d3192494e54e781ee4402a72c1d106060f32a71c3b107862f321cec0eb07b60e749db514da93213248a650e5812e4392a70c0bd018e07e2a6fc269255153761479262a3ff04548ff5479a8f20e42a6dc26d07924c2a3e6c61b0f9a0e7aa6cc639240949261a68f352491535e198824d296953563e98460a99f1c647914fa58db609c47d2930b02b21ad435786a10d6614d464484d903aa116406c8b5105f20204a69828aa2bf2cbc5a1515b8c6e456a3b7c6990d461dba883c03105460aa41808c56a0c716cca55501d8086037c80e4f8990361edc88385bc9b3318ec6cc4f238de23c8a661d2191f1247f2629c669198531261d5930f06e530b61d38374981b0e9c91a80591f29266e1a6812d06e1246e1a68d6a92331b1436186c70d821afc48c8c49185a2dac629891b181a266c0ac855104e23cb429a92a9072215dc22c8b910102534c0d09063051530362a486c10d86314c30086c1299e31343468c0d084a457a0c0c6eb03021dc442d54d380b2013c0cf54d1869a4aa2a67c6c10d8617dc62947df8fbe1a02a66c64326b9532e1d5824119f523a61d3834d246a23a41f854c98816431aa63c12513e1531609289e6986b152461a5049813e135482454c38dfa1c141f84c358a7a30d29a8ce551c6a05bc6ed498d931a26926dfd351298638740be8dbea98705dc0b88dbaa9833d8c2c254bf8d4e1ad41ca54bd8882176aa5dc32f07e137b66f584771bd945162d585a50c212e1e8a28b86a42f06941ce856f0932485aa5cc6f326bb1af49ae54b78c8e19fa82cd05907a5) (ReplayFast.packedGroup 6 0x75c483889300de0e4489883af1216033c48a490b8a76355a483c06d280d24169c18e5680c305ac030913f228101860b5806092031c649ae4025a5ee009246dc4eb0d9e10947e940258c16181c46d860f112601ac48786cd004a242c480890723fa21b439c8681061217fca118904920f01c403786450c9e1924482920b120d243e307890e91b7183c46d54818b2a11042dd8f5322554d7631e935ca4f7165493d545b84f65082a23c6290c5e0c049e841db85fe52020c2c1db2116039c0c251a18eda3eda78dcf1b1c1e03bc7024f1b81c2038c7674df98df61c0c1fc400d855e37e2005d45b001a002a431c0c707a5198e4318f1b09960b9c33e8662a2d7132c8d051658202511a751c6df0a6a45ac35686b5186939f636294e4986b4594751498d986a263220bc09f082e549227cc6f30d6e13de27c84f7006539c673e8e709e6b3c0433e8ed0882f105c79a553b8c86130aa99c1c703f13c7626484cb098e3c72a23c1c1288d53f60e48590a337466ca3185caa9a71b9c429882d20460abc30d54c58d86191c90e9027245a408c42c93b70e7203bc33f50278d86409aa20c5a50a794ffe04393f583da03f29dec3a907560a745198a8f143e47e44f85323840e0ba414a4e6187b61e6a724c4831b65391e72381b7037a3922723ce611c8d3f5e0bb8fd6a35f21143155005a882374a448c3ab112131966308c649fb7245c7e483929a9b07041bd8fdb28d12bbe04e91ae95d7073468b474581ce018c17384d12009004e06e801286af1d141ab8a2295b33e8c6a6926295932b642a28ac895c701ac02693f495b72b6c5758aef27262b8a94cc5b1096618c28dfc08d0c2144d6a6389488c431ac4310856e9b5313e40984ce38996043263ecf5f1a2531de01c80e502f201d2590c28706e921c604a82e120650e1e7808e931dfa3bcc1c38eb290cf31dc63e4843a2a2338c9c4480d90ce473a3dec4bf10e212ea14ec29d1642203454187bd14f60a74421859715124c642568a6490871ef453d84250096295c27583ab13e628841a093bd1fa520363de8a7b053a012c52b84eb075627cc51083410d9e165439988190c1a36a452347bd8c0a0a760258a57277a0a74532453d848a52d214eca8d053a291c0258a5709d60eac4f98a21068214f453d84251fa61c142c98597151212b4a5582c5097d14f629e85930f7a4a6454447bd8e0a1ef229ec04b14ae2a3414e8a4709d60eac4f98a2106821c1442188290a7a2a242d287bd859e54da29eca8d23be44d214ec04b14ae13ac1d589f314420d045388a65277a0a7453d84310bea4c8ca9780551506210c24c91bf15110a7637f83a90756012c52b8a21277a13ac4f98341116a22e451a853d041a07b40f3857301b22a441db90a10b26165c544829d295514f627589f3068248544a5853d20ae1ed43de8733101a165c2848da515114ef63658a90a64717d454184310b362a2402a8a64a5230a7c2d99290a533165c2cd8a7b226b17dc5415075810e0a2a7f1c4ad29153e86a7885f09ad70d5414b4b358c8a456a598c5b3043d2c863068a46859f0b141678fe3096e33b257cc08d0aa64932347c68f2269042e98f8b9e81071c843c282308097012c0858a5a8097020c281804b277a53141a388ad02160eac57c8b2106be1ed47948f8d18b12be602593bd298a0eac57c86c70dce2144794915713e92be636383471f35012e9de83ab0096042c04188ad16622dac57c8503166a282a3ecc09905a5012ea6986ff236e15e4a6293bd0106042c1d583a9009614dc3ec932303ae4a623ecc7d91e52455c53240cf87be41d4830404b8752534c04185370af2033c7d0812102b21b7c382819d1fca067c4608d6b0d6a14d42bb804b01b13e860858a670752534c04185370af20eac7d09298a14f0ea483f90a6a5334ffc1aa8d6a9f4353149de94d30dfe46dc08583ab03ae0edc94c83df0fb23ca47d08b20a9a7020ca6994fd129a152454854fd8756042c04193bd298a534ca7e9215076e3e8443787e1264605ec49f54fda98a4ef41d5810b0106534ca7e8b210a9224caa7ecb3514c9534e37f80830a6e4292a36c6b30d62515e0ae811e9e331b7c78c5407802e00840359456a7ff05640ce924d009a04da7f2c6ff27fd35ae6b592a906060f4a1cdcd8d22d50bde3368d2681070ea4a0385510af251b404180cf82b21b7c0378071019e14d41e986b50735020ea0385790dfe15442c8857703da51b41d482f702b21b7c0cf94fd01063c6629a8273a97e0c0c78c40838e0a012e0258411081212ea025c15907523fdca6980830096363413983911fca429aa7ec3d305024c2a7fbc0c917223fda17bc3a925ee0eac17b8fe507a6356c18192a906aa51948cd82d285ef05641d587030df24cbc9858c6b264204dca32919b00320bdc16954c582162852a36d40702160ea4a364c9780ba325aa36c6ff079e15442c881d728da283c59890f7144551b62a883571dc51d161ab8744a8af04dc0cf47b181d60c4c3d881e286af0d5ca2b8a369fef1b7c7fb946ca8b303241e95457878627e2a03d40702161bfc5339457075e516443290a514415166a0386ff0216299c9de94fd214a2992a2bc10b0752501c5338a1514520edc771540782160eac4f383ab0a9e042c532893f142a2464a628f9ea77b042c1d48a28821715c40855215a80e)) (q (ReplayFast.packedGroup 6 0x272c85d8930ab2729f4898c64925e10606898802d0301564637e86ff05a9563e32a92f0964b2c944f7558d940629dc4e88a4f145a286429d956cab17282454389d71466461c50f558983de220cac3d1e103a20682ac2c247025a30b283bc71d20ed560e29d8a4eab031c740f7820c932b14ec2a48994aaff14ec4fe557d83de068aabdc3a9064e3042abcc1a3021e068265cce4f02ee374a084ccb906fe06f408493d70f2155de1719146aaeb211416a4b378266443471b45258a4a2cdaab7c6c32add2b7656e8b74933b15244ce557395d6073409c836eaae31ad41a892dca5630d3c9584923868e248aab7c6c50d8e2d7aab5c59b22e755ac8b94bb5a69e0f5a56ecbe718e22b745da956d851e3dfa868c6c7067e4342ab5c4ff22d92ece7bc8bb2aad306541f95567821e51c2ab2d2ff0261092e23284ba8477092c11d8032aa4b10bca92556384da0362ab0c1e7033531ae35d86f10b4a31aaaafc465097955760ce819f010e070aaadcddd1c6e05e473d55598b4e0e6aaabc4d50f7907e606280d503f13a2e7bd92fe9d133e4442e87e110a61f241db8e891d1641f2a02c53b280955562a4853b1321554e7bd8c6aa52b4a543de5551a2220e4210ec21d0c59553eaa48396aa9b03040628582a52b030494a554b831e0e5a2d7c2ff0b5d55261a68163021e0dbaaa3ce5502e6376aa75c4bb29d612fa5fdc53b17f5255629d854912a9547629d951caa8b04cc71b4aef95de0362aa1ce4b29de05747515541885a12eaa9fc1f106660fba8d4c6dd04e24d0435e899b23514d061aa93408fbb41ac3ee907caa7b05440cf510b869a528c885810f072d54e60a88032aa574c44993499b848e266aa92cb911869442e87b9234847b0eac1a6910b047a0db291fd1fd247e4b221fac71d03de0fd2279c4f3212953e60f894f8a9cb3cd477e54e3a89e19faa6bc9fb14922894a11d0612a722142a03cc03148d20fe0e3883f03e9300e6019423280e14dc51e854922ee07bc6c854bb874e36b2a50c1ef07dd508e6019407149228f40858537144a033c0eb8d90a80f27ec5248f791421243e2a4890ea1bb0a3c8e850d5851e53a2615d2c7055e53a2613c327274e476a60bc28d21a9304638e90dc980728eca038c2b182e309c5ac8b9d0d9a0f0c60887cf18053046437870d239e3cbc3228c1d1fc6308a601c3c30d9a41549f481a5051a30442b895011806308c2758f2f0b2e540c43454079476508ca0354558ae23002a11d2490ae228f2a03ca11280e2922a0dc5ab2955501e4fd8a4507863eb43228f9110a23ca4360952b1e5e29047f18a4290630c3441853fb8c92227a98fc30d259119ae335866d01b1042e0858b410216538c5c0410b82160ec498f8b5a924f249c693433986721a2a9c6c28f25394e0e1478d46a6ff0c6c9a6c32901b13d0e0618f42a62f07140b3530f818a03540f952f7868243ba965cb91072d4ad63c4828a9f431ac435a8fa0a56353bc1b945f9866617e2924ca470a7628e2577c1f10b21005e00b8aee9d47005c75144f9802e13e227bc01709ed30d600b8c34882f005c20b4ef9802e3be27fbc0171fed3e3e00b8f8ea417005ca9244df802e137a651c0171945312600b8c48a3ff005ca6b5049802e41228efc01723fd16b600b85aca12b005c84a4fa5802e3e928d4c0172491314e00b8c52a2d3005ca505141802e4e32828c01720a144fe00b941a96a3005c5a84331802e0cc22fcc0170bf10c7600b831ca263005c8d44ac5802e2b12701c0171c05440600b930e9723005c5c850f7802e4ac2827c0172201127e00b849ea047005c827501b802e406a18fc017063d34f600b8d3c99af005c66b4325802e0c9211ec0170479094600b825081b3005c06c4033802e00ca7cfc82d1049355e35e8d989aab4fc44f1492791ce17c2492c5950d9e4ad2491c28f0f9924563df869691c31ef447080ae91cb18ec2c892bf01e6445c3de88e1803e3d5a45ac5ab269922963219204913f1ce49fd8680913731fc25d489798fe3dda439c637095a52ac31685ab195517b641d92848b8f278c1148a3e8a87005c2f64181802e4b2a05fc01704724ac42d884f880db1c14a2a406b821e058a012d31702c5005e44b860f002d00862cd91de802f009443980250042005c09880bf00da01ac6df876722810336142837480270bc4009406f8a860602012c89b00de009406682850b8e48d47b388828b8f171c48a4883874e21ee38e81ef07e501be44d8883116a01bc44b40718c7e362a037c0250e3a0e9c038806f00da01ac30486010516239445283f9044235541b786b50d5210e443d86e510a6206c44f48df8c6e362a452c6bf2262237a44fc89f1eb6229246fc6c70d864dfa441c883116a225c6ab806f00da01ac46f8391051618341d786090c0208849138925124e52ec49148df80de01ac14586090c02088446f922d11c1355e45a86c70dce214c3db833f22d20d726aac0250042005c38e813702620e9c86e4915804a01b403581ef0335243e0928f9e921718e431549078c7650f2472c02500da01ac0f78559034121ee2a4853b10f523663239284917b13242224893806e3152030c6c30c8e408a012c025116a0184439889b120e225c2ac806b00da0684472889303ae22f487b88d891cb075c44980cf1aaa2392483c06b00da225c44d85590342) (q (ReplayFast.packedGroup 6 0x4fc45534b798dca216439c92850c922de2559cab311b22e6a8c6c245203d453616a82dd108a4e9a885ca7913ae50744f850e5941227f40108a04a15f1ce4414864700424a144e5506d9286293c516952d1431407e2cd90270c8e018414685d706120b4c12a93a69fa3168caac43398c760ce2601c6e318053c863798ba49c971c64345406d8df201b268dc0ed2751338e0728d1a91bf1bc446f4c8b8e2e24a262ec38529cd04f6032813c989b019ca524c39898e4b9a0d8c067036130ae03490e497e30d347254bd389ba322a5e0c2e719c52ece238914c81430c240504baf81d651d20f0c0eb03c101b637f806c975b555461c4b8f9fa24f1a5c6d0ed23fd0086367802096df10842cc85ba96db180408481330dc6158c71b85f7221a41c4a6b8b8d0dd52dae4f089f1226227d2555c0530985268602d8cd492074e940b283511af521fe193889104822aac66a430f8a7615244b64109861e26840848f41112209041938793238e076c145819307dd04264d0830f112204b41d58643215e06041208ab71e821aa435a94cb0b9a21fc22c81090aa214d42bc857719fa2ce406c487f8c020c3ca6585f70dc6300c2a2830f299626842fb86e31806224409683ab0c8642bc0c084a9142a27fc73e85fd1e820cf437288590e72240c1468b6b10fe29e25b5c2410f260c24448812d0c863d0435986a90bee09fc34086450be22ea447384ba92071b9442987c927d23c944814b3984de0c6c1454add885a130a55bc6430156470a555c053009a54c414549a193260c3a43ec6db0d6621f488049938c8609041d588911e820d3c66a80ad05ba0b6c18d82aa92072f9cacf8bf08e7b41849fd8858861f17dc2fe830e88271af4a7692a519590c3e187873d1206104c1d3923514de0a1460844139206104c39ec9030dba0d3413883971342240c1a686dd04e20e4c1cb81d1061e1af482c873d02c654ac08785931b0608844ca92db248a29e239ec6010e7923ae372885d0fc2214481589090852108c1a3834906962e3c475872925e2407c964865b2a4225aa484c597205613f43994903861e4b643718a790c02501c43fd3eb150d19d650f8a871412275ca588a8e87eb158c2c8430f8c020c3c36e834d04e20e5c33a92a91336104c1d39235294608e4888818b03120fd401184170d7a008c65694a7050a4f621fac6e3180a0fd49344413869a1b741388393072e07442098d8320fe062414544138dba09c41a683930826218e064886288270d3436e827107260e5c0e890592682266c8d490f70b5a104c5db85f08ceb0c3c1a686dd04e20e4c1cb83af0c02264c55583a7246a2e5c33a886490fb11642f84675a46a08841a686dd04e20e4c1cb81d1074e552436083af0cea240c2a5887f254221f2481c9092542240a33acc0d069a1b741388393221616b422c867524112aae4c9834d0dba09c41c983af0e7a5454432473d869a1b741388393072e074482c907f19120f4c39e80c91061264e1a686dd04e20e5c4c989a1874e48d45cb8e4a89e31bcc85484f12129264e1a686dd04e20e4c1cb81d120b21af483f8c8907a6032439e8221106200942c99515231a29f2418c34d0dba09c41cb86bd02ba3c8487b473d9b064d7c145430f8c021734371940716721cf44c9830e87eb0fd45ff430f906215141878b6b140d20c64188993874e30acad348319cfa151456e95b127d62dea39ecb390c0217344d086e3280e264c5b68831074e1c7455b8a0714a6251c39e8a1c906339f44c986e510ba1f841878aab13262ecc2128e7d10612db64c98a8b178229f255bd1d526ce4b1a4c9c53f0a9626644b68961129e263c4c9834707860a3c32485970f99268659c86010dc6501c92f8e7d0dca214c40d8bd3156e0f644d08b6f220a2db24d0cbad18662ebc39e89a0975b538c5d691d497a739f43728853103631748828c66978339f43728b8dab5e214a55bce7d0dca21743f088511e520c3c5b78ab717a641b45c64ab79ef22f0455b430f9f22214c41686c123aa19249638aa315424a741878f31061a0a3c9db4c2b9822220c5a6c1d51ecd2ce695686010dc6501c2a295a9074e2ce47c88853103620b45a68a071386280c61590b6969b1c741ec8b4d29c62dae7bc8a1c969b4e8c3248a7696732ce42b88b6a96731b1c3728853103656ac2b88c4c95572ce45a68aaa97672a8c8ea8bb2ab631b1c372885310ba56bc3f08ae917822fc2ad4c5712b5156be40d9104ab5b206c56e95aba20a2a2aad4c9ff142a3de43638add27d62a2a956c5cd255a569e08495a594b60e9c87595852b4712a40c052ad8c021b6c2e686e324da280436386e510a6206c52d84f121521bcc5348567280e1af408484a9074e4ab435b834f06a2440487b837500b62b8c82355a1848e016c1ba559f8dca214c2cb942f09fa428aacec4592ae12d365a6959b861a41f25e0c30d07ba4b245e05599876e4752acac4a914b5538e36386e510b21ce4429882d1e62165c8ea8649258e4f9c1e194e2a743192441d886927421a02956c5930d664ab42de4f7f99ea131c64e48318dce21743f088510f8240ac5188f7f106228727bfd51d263e4b7a418c6c72b2a3dfc1d8936b10620f72acbc03301b2079cabc4181a2020602084ca011456285c36383b1068e1b9c42988510f921f047928f7d02124daaacad56d0762) (ReplayFast.packedGroup 6 0x289c1bc8a2e91d710bc880406f80de23ac29d8941127a24362b8893e91c71b1c37388530f6e238c7c248eb8a9201ba471c5052055227e3798900827b04f4500485b8776321a3d6c90d279e1d8a0ecc56725b904f638c940113fd01be09e81d900de1e4e2b889fe83b304f4500418596762ddc5be8167876e483a09ec18502ce076409e81090d8e1b944288f29150e2a2c8c18a7e8a270ff45d941d982ce06140ec86c70dca21743f088511e521c6431d923f151507660b38a6c827b1b1c0b3813d0dc906ae7458130830b28c40b3c6c702ce042428986e510b21ce40c281ab03b244c454288d913b5088e92b8a36830b144c0b38109030a19040d581d922622a1456c822300c106ae0378a2b0ae228a20b3c1850f5a059c28985f70d8e1b944288f2910b21ce442987b7035644c4542879311b227020b3c7ad0d8e1b9442c882910a61edc0c2806f048a17dc025816710b644c45428609203d216e89a8f8513e11eb636386e510a61edc4f089391f091e4e19f8f85254613fc34489b6835719647c292a309fe06aa32ccb2523fa2caa32bc66f1e01144e30281858d8e061428986e510b21ce432b8659021228b453c89d111b229d232bc6c70a261b944288657088624241a38b6b021207648988a228caf144c32b47718d8e23ac5e145138a26196408487931459144e36393eb0c1a300a0c2c7710212144c0c2879394ea563c53e47718a26196679388530f6e44347c289ea8a270614793885900de012c36393eb0a260424601860d0c86089a289c4431e4e1b1c9f588590096278c321860d13e2227c323860113d9110e79388510d8e110a0c2ca2d00de012c36385130212195c195863d0c1a1b94429885910364ccc88281848caf28cca718a3682cf18340b345138d8e1b9442889e108870cfc484422783b244c47da889e83b32a3cac78a80830b2f245e641838d5255c4227910082cf0cac31e914c80df01bc503806f14a601bc4a38167021255bc0ec416780de281c03786eb027b214c3db89ef20ce3e12037c167030601bc09e81092ade1b9442c8739030a089c30287932ade1b9442c882921c90f0627586e510a2203c7cb4227830a04f4084956f0dca21644148853105a01bc0c186410c0a43945a98b5700c2498c111c309051a50a20c2c13d021255bc3728851101e214c40d806f030627ec8828b5d22aa2dca09ec06f0306059c37588590e720f042fb86052ade195c2898793030a2bf44b2813d247506163758859105200845bc8aa8827b13ac375885b0ee2214440788591052214c4048afd12ca238c5bb8aad024a166c22191e50882088c11381850a1219648c7841f02791e4e5a98aa511b22d5a32bc5f70c0a09143758859105255bc87291a916a50f06371818307822db430843c18dc6158c2fe956f078101be0c181671e4e216432b879302121eb4037895714aa42bc52849579e4e214440787c110b220a41bc895722622a124abc9b32a5a2ee21bcc4eb0d8e0de2498cab317311eb64c9879280df2914520893b00de28e23c9c65702ce3c9c42c873910521b1c37181830ac61e4c2fb81331c6e44d44af88d9231a51aa3c9c6e30306158c36383c08caf181479388510f821b1c0c18c0327d641b21e0c133166e38dc9f58311a442278a0c1c16703060f04084956f0dca216439c860d062228144e188d914110c4630683c1021255bc372885903060eac3218609140a28241888a028a272d845af88d9154d0f06306818302662db449a8a09140a27743238125041719bc71c4183830624f40c181670416183430481091e4e216439c83c114a2295446c89ca87830eac3218a5514a2293c188c647113d09661a389088417060c79388530f6e4a8c4f2418382ce060c084820b0c1a182479388590e721b1c4a489451286236481380611e6224c4146830904421e4a105c6c703b305047938851101e13ac289418389d6060c300860903b2255ca5789a883b3166c8b68932835726cc9338958830718340b386011e4e214c3db92a308ce27c44f6806f82823c9c42887c12a5a216c3b888590e7220a4363859b2386110c46c90270c8e0184a5b85d70622019c12c81ab052607643cf806f03061cc401c946e82cf496c37288531036082c0b38b41220a2d242fb8b411686496c372885910522d2c0108605169d059e371925b0dca214c105856310360f042fb8c030cae059c8828bce8caf44144bc43c18dc6496c37288530416158c42c87391052206c1e08bc717a244145e7897706b209243028bd50f5a3a4a1e0d25b0dca082c428880f10b220a41e0897b12ea13ac1bcc59b0d1211042ec8379231d0f0610586e30ac6059e0b393ab2189082e30083c1168613ac233925b0dca216439c88291696166c22186890c1a2d3c813864700c252dc170820b0bae03bc12e93cf0f310f06300846724b61b9442c87391052214c416860d07822f445ea859b0c8e43ec03094b70baa131c9c480ef1e750f06306925b0c1228bc37288530cae28cc51686e510b220a42cd86470bae019c39c94b700c203bc813844310a21f0479894c51f820f0485d497792ee434458647ad8b36470c813864700c252dc10194d301de0c4c3d6822e8caf166c4be897909d6195a0b3d0c502ce4e940e2955a8caf540ca6244438b36195c22185d4a387166c32c9378a353407c5ab4b9b96ba)))) (q (q (ReplayFast.packedGroup 6 0x9343c9806f019e093400a818511d610c4abf89fd13f61b141e0813c830b005406781852afe1bac42c86090bee20a487289fa830b005406785f31cfa1b9c42889fd13ba27dc50284eb044d033e00a824d0f26033a09ec1091409033e00a8a0300de005412680cf13f239f481586e7083a214c42c88510e723ca409e89c30212281446c818527ba17ec2148c03093214dc8f795ac827b0eac321813d25c22824a168a0c819f033c00a8a02819f00541268793049a005403782b9019e214c42e881b0fc2440c20e842513f6156404684970c1a1804232883703ae27e44e183e322150bb682985908573005415c86c513f90ae600a8643055a165c373902b1e66214c428841d00921edc4168507084624244ee888920ae0d1494982ec84b30db41b887050dfe04b426191170419092e24b86430c02092a126c0151401089e2cd9372819f1b9c3628b9b24c1020e1e191ce802b020c36380150dce21447948f8d1515020e51880158d8e005404186e710a23ca4067831f044d033e06783730105089e36386e710a6033c12c87c92b15033e00a806f0096089c126801501060ae436386e710a23ca4067831fa50e048e2b88a66819f01bc0b580150106096411386c70dce2144794850b019e17dc32c40cf8d8e1b9c42e87e110a21f0479488530f6e3e1409188af151e0ef496480cf23fa2f1432e865b03f90ae6321804b0d8e1b9c42e87e110a61f244f4834b142d089e00a8259010601bc22186c70dce214479486bd0c86012c18f83cf0aa221642808357057240ac48492e1015a141c19e8347044e38fc50a812b09e10c7e025831e8887096404186c70dce214479484430a0329e49438a7c88871b1c373885112124b8419f8b6a86e7273c36386e710a61f248c38a168697110c82542598c0a096216dc09d01320b6a12cc01500de0d2c11186c70dce214412c8a68869718ec36380830dce21743f088511e520054037834b0aa2364438c857103ae48fc1ef83b117550d2e00a8083009618ec18fc6c70dce21743f088530f92206c5348a17088642da041c0830d8e1b9c42987c9138e283ca588a368447154438c857111c9020e03780150106012c111824da1da0934096812b171a10bc0c0424d849a190c1b9831f0d6649d218fc24d21da0dcc62486b3049d088e00a8a2b0106168436386e710a23ca41118be524fa2f9a111c6c70dce2164321804b0ae22f749fd8bde8107020c36386e710a23ca41118a32857340ac20e953a8107020c31d801500de28ac2a88d910ae207b447092be8107181400a804b0c7601bc0418a2b0aa2364438c81e70aee0c7c345864510aa28da041c63d013a0264a2582d8802b1b1c03786e312ae1b9c429885110ba1f2479487e10106005415c834b0a0210c42a292488a0318fc36383ab049a484c29d8ba30b3e0ef47978ba086970054363834a88534a9c9ee85fb1f6e239c6f68c0286f3364482992a6869714ec280902b149d0ae637183790d8e4b8461740158d8e255c37388530f9217d400a958b2262288cab689d72262276a00ac6050bea1b1c4ab86e710ba1f8442c873910a620b43e48851057225f4a178d4f12124fac2118429068e0d2c1a4958b111a271400a83e3250a1a0c3eb864b01da138215cc5f505721b1c4ab86e710ba1f844288f2910a601bc38c863b247e5634a17841d0bf656b460145f581061b1c4ab86e710ba1f8442987c9075617d412686412426180c5119131143d180e30285f581060ae436389570dce214c41686030bea13ac4be85971a9e540c51191310ee1180e38c889f26ba28541e783b11ae117d652a913114b1168648086af1e810ae604189570572168450b956d139d168631f86c70dce21743f088530f920eac1269213142d0ae636386e710a2168415c825984b2285a2d0c3ab0c861b1c373885d0fc2214c3e48a69142e3cc4221c22124250bb66a792cf1a8e0bb480142b9943255b456b40838886020c2d082b90a8a14ec58a42b98bea0ae22d0c0830d8e1b9c42987b70a063e122cfc63f0e32180c91f8c0486f3182493440838886020c2fb82b98d8e1b9c428880f10b220a430489e513c60de44f64083888625ec4ab806f02d6238c2cf84310bee1b1c37388530f6e3e14825808305721932218c63f0ab217d4218952f098611947db84968b3f1b1c37388530f6e3e1482582ad0bee020e09180450d8e1b9c42887c1067e0e042db84ff22da1a242cf85a1114e020a326c6c70dce2144407885910522954522837915010ae636386e710a21f0419f838110ba1f8442c873910a61e9415c83e3250a0c3434180ed0c9a192c42d873692f727a422186c70dce214c3db8f8510a217dc535859b09fe48aa471c6050887110c471897b0a762c6a4bdc6c725c1238e471958292f315145fd444392ae01bc4bc844313d61b1c3738853285e10745b5882d0d8e1c6431d93dd09324b3c322868b0612422c0eb92c527d6278a221c44312f625f6ac98a7892f71b1c373885d0fc2214479487190c7648fc53e497993d2110c53441438776050c1bf497789be1a2a475d0ed11223d04675812d11d5256605e80c90675255e4ac86090bee1b1c3738851101e2164414895692cb165c40d90a3216e0cf494f4959945a165c36386e710a6289c36384eb2a06283a2fdd3dd0c7615642618fb7092e17ec2324957944a) (q (ReplayFast.packedGroup 6 0x7ac0f2887f26fa184243fc26f1112036432b94c2895f1c5c2ff887e8853008cac2823f1ede1acc1a8834f064e4cd44c1897d246a12bca038611085237b447385e30c6110a60118429095f08fc25795089307524c7018ca4895f08fc6168195064e56147b7834f266a48d4875910106a21acc35a80230bfe53d47e18c5712fa106c2578c8492fb380c676423f80460e9c35e823f12f71c6c79148898cd609bc69384af01b110a646f855c882f410c318423f848208e4124958500460e9c13d8285182208fc8a286110aba105c0f581e508520da4888922321d606043358c56882f1bc41d383ef07f223fc37e8417168a18ba11fc3a7050a30440118717047e3e0431b938f1ea908fe01183a72b0a0a14038827b111243ac0c085b1005e090438b83f10bfe304411c819506de1ad47e18b4512f608fc676497b804616c49ca841a92df3bcc8bc8ddc92db3ab42388eb092cb527c315496186020a8a4abc5a11e6e527c2d882148b4318ac316809f0a8501c61d3871707f1008e1d380710b42008c9b28f6106e9254619a85fd10fd239602d956491c3372475084711d3916862d08071074e008ca128d6080472384038860b0c7601c42d08989004650f2470c5a100e2182c2b145a180e20e9c2d0828706ea064c6b045a180e21c6c1d383350bfa168491a865b9ede0d3c43f45a180e20e9ca088a3d00e24d94ac2871b074e541412080af04f6182ca08855d24d207942fe860502d616848218ded086e12a480b45a1866a19ec1ec865a88533e544ab442381be3f82066c429150d01c606685a11ede1abc4b0842300e22384544442391ca033421148e5874e168491a90eb2b0a0604472895092c30334536495191c225422d0c3d906b2033412485a092af4d640cf45a191c216824a8c359019a0f642d0494f805e007c09848e399aa0dd2066c0cd11c60e9c47082491b3e335402d863f1b55252649a894d24fa2522484c5e729e1240606180d303e923fe1d38c1107de1574ac348e3874e238c1ba812d19f6033447090eb0302239631f842f1b55238e12480cd11c31b8c084861091b30d343264823874e1af4411423fa282102c11f8436913f0c1c5da488da1fa42da444cf93069a1b64aa54771a2761dc2441c0e503c521fea8683f090b70e9c35e813119aa0d4408a8f7b050a1adc41fc7fd07e120de1fc8793907e0fc239bc71d29f1196632490da8c2b23fc32c91631bb510c677f8ef70c2a3b0a1e0c3c11bb611bc6eb43c188e645ea0a6c20127c60532066c3a7019a10c438e83c10a6e26247d9950912061bbc35486d525d60dbc3378059026200bc23082870e6e306c72c8ef51bbe14340bb89828e6f1e4c39b8dde8f27192432a8539186d0f061e08a4708620f042b1871d0f2617ea411d4a317e21b7497f4793874e17dc3c9834d0dba23a41e582712a9d1e4e4818e57104613c6505814114ad0f062ff84f10f260f04481866f2276396449d89fb028228e2278c4f10f25208e49e893509d61b4c42d894289e317fc33786070782240c1d384f1110620dc4118a4e906f181c41b887f140520de275860702821b4c72b8cdb1cb21bb43238649106e31ba441c8891332220c4b083c312d92226275813d10fe1b4c42d4823a20a20644118a511396537450948839322253c4b0896d0b36191c491487fa20a206440390e4906f165c2128e511fa60cf4209413d827a25444d4883712dd216e2cb84251fa60d1c49b48379f3e53723c9ca550782240c4a48a09028217fc547866f21d22a02218c793086229c23d2c6430b0110c64c2855f074e1c5c37795070d521b541b7866f086244ec7804793951a26142af83a70e2e1bbca8386a90daa0dbc33784311e021dc660d8c288c0707240fa40cd819a1dc430188830f2617dc1d783a714ae2a4453d84eb0c921b2c386896510d11e4e433866f1b0e01c43084771951a180e1d38c110e3a4d6c2ad950705065622066ca71074e1c5c0668f812a1204fc354866f06de180c6308f011bbe28f439bc47908e63bb49688ef48cb73c046ee8ed11d66384417880e7283e3392066c717074e033491a865b2945197632390388cb706547dc4659a29e11a46ea465781ae2faa066c717074e195cab480cd07e1195e0ea94ad01ae0f5a2fac09f097916864f785f50b4119361b6836f00b23d1222ac4550db655c429a836d06de13d45c5463d85f619ca2fdc8670cad17d63078a888b4328c42d085f5151214dc1d38717213e3e047c995090d520dbc3019589181e14e461945f5951217d42fd4603832642b22fdc3a71f021aa41b7812d2a121c5c0b595051e820a1413d8287047202bc76883f11d6637747088b85248e3b122fac55b14d917ce21284eb1fa5168651884231511167e02d9513005e04c2211c42314d914064d0837489e30e9c43f4443a3b23092218c059026200bc2308ef30c0e0a1c21b8dea8847108c543442994ee2a2c87a8a7e884717fc33788ad0782240c5298a07128e2a2c53f81410c9e39621e0c3a7246a528c1a686d917e2043c63443738a8a14eca2a8c0886970d2c4988649250a2ae40108ab486972e7c5d18bbb00422f0a18fd2330dcd0ae67ab93dc849b1c649ee94fd2041092e046824a844f206c4169103251a4b3a0c2c6c10c92534a09ec9ad004226a2067c4a9172101be7f785ad16a1005600a8a07002a) (ReplayFast.packedGroup 6 0x18042478f771ef520fe1428059874e0dd402c8023010a335202cc0231ede48d41a780590516180456c4059864248d487580591ec6408a3c9d51f14b5016619383a706ea33cc19083a700b256848c883f303aa272a141d2650dcd01661d388e2804701640114251a06a023c026837480b31abc37a8059074e3dbc1b782831ec24f62011c05900460a1c91a402380464d9402c83a71ec22c82011c79300b2008c1d386bd21d63eac1248d9f04a21aa43598f61107e065c0c485351572172c37e9418907f0134ab24793907e016401186bd21d609047a088910d521acc026887d0f2520fe02c828700b2008c1d386bd06ea3dbc02686a90d6620fc43ed09f2ac920fe44587939ede01641d38375009a3d8401182810512184443e83ef060e3eea2bec63712c9116e60a8c1918424e4c6124459847e31e44e44071a00a393a02cc3a700e21c7402c883f00b20e9c35792e880b301648ae805900461b7c1a6807108b2116c1cb83a718221af41388bf111be554a22dc3a71822236222cc02300b21b7c038871d08b20fa4474445980b201c401184590aa2493222cc6df069a48d41d3864d04ee0e5a02cc3a700e2355c22d824108b601c438e8023074e222c3c98c1107f207a455a805906de1ad435483510872008c456824921ee1164308405980e21e4c445845b00b20e9c608871d07f207a455a8023115a092411c91df0c221b6c2be4793850a116e03880230f260c9c22d4793a1d63dbc35486b5074e0dd438e83f90b5a1f9c2bec89f0871116e03880230642116c1f4857d0aa206840ab89ca8afb01c422d83a706ea33cc7b786b30d521af446f956511ca007c03880230ae2195c86384bc88b70c841d3837519e63dbc038873721d61aa435a871d00460fcc3f381e90872036422d8db3111901c625a807084df1bdc86484c280e3008c1d3826f213e1b5c03892350af70d345a14071804609bc38b90a5213e0e9c52d90e10af615f4038890120461e4a038cb3700e10b266688aac84df0b2413780230dbe0d3460694a3246a0e9c35e889d047232b44be955317e2246ca688159079655cc13b8aa9013217d2554c6df195a30d48ef84190ade529c9448f4907f125f601186df069a0e9c44e86bd181a32b4a5186370e0e18dca5390bf1b6612bc56b49078c6e42fc2a142c984de48d401183a7106209c401394d117e109be48382c904de25f46cf861092fb2c54124861084df2d241378023074e11644be837506de0d4487b497d804609bc164889f8d7a196c02c83690472177c554465b8bd20a2a164c26f074e25f432d837506de0b241a88ab9097a104487b465b84de25f432d889e92fb006404c809f111612f4876825e913f36cc1938cf3113e0924123825f0979227e6d983a71ede223655c84bc8cb709bc011845b074e0c84199832701b233cc974802304de1b6c1d386bd0d6a1acc55c93d1097a178c2be901284df09bc38d863b271e0cd4a5d863b233e1a2a2d6c3a70cb509be875826f0b5a3eac30845ad80460d4435486b503b256141d39595030109be2fe8023074e09bc11c82470b5a0dbc35991010046090488382210bee1b6c142945b0c8a2234676889f1fd2530c3de488d895217dc24c84ab0212312c4468a608b5b1b6c35e836923be425409585672a2109be2fb8023280e1b6c1d383751ede1ad43598351069e2c340ec812d04de0c9c99a85ad12fa1852137c28b07de09bc7dd45ad864209fc80c85ac9693222c32190be968719346344b3b9caa3b841bd8eb0966f3d9ca7a4b2599aa007c6c64b15a1d6008c1d38f6f05161ad4354834f0c22542c56c94c307de04b40c08dab08122c367a487e70a692b8e7b1865707dd2b66a85844304e92b5e1a686bd0ace550a2d6c6db0b5a17c255cd5a126392ad63f3935702c125b64b68e1a95673c4c23b8f0693432acc4d0846d08ee3c2a559cf051bc211c47814aad8de216ac554ce8509e600ca4fbc19d223d272e91a83d69367397c72d8dc09353374476d84711db126866f184691bc9264681e862f0dfa4004a61496f8bca0a2a4b6c47b08e238624a8c3c112dd105e47384168ee325b46e5463185924172221c90107dd08fe3b88442804708fc1d3863106ea1af47b786b300461bc4354923521d60d3c57184ab12a218c435e8f6f0d66008c37886a90d6a260e31b944692a30e9c3188375047e1af47b786b3009a008c37886a92aca3d841a886b5064e55ec1f7907311ff35dc52d4631850e08fa257c09f09560602214c437081612fa11fc023074e1af44bd8429047e008c1d3863111fe48d49588501095e524c30848ff8046092431883a71c021842009c88911fe05dc7298df50026396247fce111de6004c78048899d6605dc726487f886e102c411c63718ae16c44b0862e8c6310a411f8023074e18c47b7837505161aa466a85e90bca014c41186371169208e31c91da8c6308fc2ff80230b561bc441185f7048e08e4120863110fe501a318c5ab086e102c318487f848208e411f85ff0ac6008c6f688e70b5618c631b8ced05ee0a8a214c23f00460e9c19a8327050a48d495885011ede0dd4a4986b3266a335400f84290c621844a8488df0abd18c62ff85631bda501a214c8e724a618c211fc3a7047e48d47b7834f08521c6c4a84429ab0a08fc91a90eb1ede44041a78023074e10a414584af11fe))) (q (ReplayFast.packedGroup 6 0x247c12381311ef64bfc36b89851e2e29cc53686491345247e2808cd5003e36346f64903a9de004c32693a505ae1aa41b495710182240a3c9c79306ea0dbc1238351047209dc52d47938f262236026828719a91e4e0ec888d048e1af400985670c0e04c42af86d70f2655942ff8f7a911b159c51e850119aa014c2ff888c9207034c342865b0a5d1e4e1e783570ff107660ec8793112123a65598de6911b12f46d9861490b7182c2b341d983b2091c066836f0262045408888fe819b440488380cc907f117c88e8db301ae087241bc905260e2d023fec633246218a2342c0d301820cea279c3cf06ae26820ecc6f1002607dc35e837506da044c35a86a90d660d3c1e78cd50a020134a4984f30c66511c30594070ace49b40ec93a511ce2e1c4ae8f070cc7379c2368f0c83b3182c66a804d03b22c9432d93351d7918c606980c105463af480882750d0a0a2a279c37509e616b6a8f857e89e70dd466a804d00260db41a786b30d521ad408984f30186030406282a302c2547c94490110ace17fc33b44f3aa3e13ca297c33b282513ce22181612512159c2c180d70676438a221c0d301aa0a8c19d9011291e0a2a20bc463265a105a066c6b312fa4402009c013019a560401140cd8046183c0668a7084ef12a43b08032819b296c2218013074e09dc67d8221019a008c307915d2b0a04248a188d909e6568a221c01304ee0e9c67d827b29a10af63278c5e84ef569400940cd874e1af44bd8013074e03347ca812b19f608e4011834d2b0a09dc2218033013a0324300828504f6435c15e8215222249fa279c913123d110e13b83a7019a33ec11c8f952996110c5a289a6888716c44be42bd872e488c35290d684ef004c1d380cd1f2a04ac67d8239069a532c37895850046023435e86df0aa6493448d94db02b207946868b450c02264435882150c424a22066c0cd0c1a008a066c63704ee033400990eb074e0dd444895850886060213bc0cd002643ac1d383752b0a0af40c040cd802656141d390eb030216c401880cd048209dc15e83f1168a25f215ec5b1057a25f213bc0cd04ee0da412080132b0a0e9c87581810de2008c35e86fd0e2e0a1441f91130c021b8213bc369002656141d390eb030200bc37886bd09e618dc12080132b0a0e9c875818104ee110e257883e84ef00bc0188321057a255a066c023002602341d380cd064e180431c95750515033601183a7002656148758181019a02342d685b100624cd44be40cd9ede1aa435a80132b0a0e9c0c085b10de21af437e84af288d016615189648027008c30683a700b21cdc38e80230026367c44894a306ea0dbc8758221048e110c880860f015e14bc300842d095212f424c84110946269413b8537075e03344338a61106e20ac4368c5916c61c32066ce7d0199114e25993ba84ef1cdc38e83f107e60c840f480d88027008c009860f08a60da41248241047208841d380590e6e1c74318852f05522fc4326802704ee0ebc1e583c901b215cc3fe859107d240642bb8601111a2aa433147fd874e004c5f8802700b21cdc38e845306d2193413b83c90796036401182410c62135486f4663a286033652e8f31019909de1f882770721004e2298287002514be46f80588027114c12380590262045408883a70e3a0da412480230d7a23a41f887fd0c02183c00985710dc2362c42d86210d6d004e4e5805908a608e48758249004623a41d3871d07e20da41208b4507f2071c1eb83030c1e180439b865720a20ebc318864d0442119c297841d090a237c44683f1075e24fc0098a5d1b9e3c6c6ef8ddb22de1cfc331452f874e016438e88e907e2114c1fc8657038e161c4e58023048e180412489a50a5e240a554cbad132a547487a9404911b223456d49cb80b2114c123871d0492008c300860f0a9a1b84481c8df10b523a6142845380b21c7401186bd1ede1abc35486b32aca021422985ad874e33ec01186010b59114e01186bd1ede1acc02c83a719f6352435486af2aca021400f88e50642114c47484970c0233e2474c3a719f62d341d380590e3a162c1f94837a59e31b430c44539ede1aa435a83a719f61cdc011854d2a22114c2bc80d8888715340c140598046183401188370c1e0164a5184431206272c1d78601131a15841438dbf11d1272e2218059050a222ea6083ee8887008c1d38059047209041248247106e528c1b7888b2202060c30785370d6608842218b450cae180464289cb0cae4a648ce44438c1e14dc11084430c02272e538926511b1110e22186011395110e190844293970a8c4b286fd29860fcc1998766934f0a1413d955107dd269614384969323435c61a49018de219bc1428722842b16c42d082150ced20de02c8837074e0da43268bf10222045448089910796267e935857e9323016413d839092fb12ac67649018d7a016412488370dbe0da41d3864d072e09c45f88277072a09e43fe87932aa523a64d289a3134e47c44cf487d8a92269a41fc5b10c5218bc1808990906f20dc41f8ae3298252b41f7483780b2091c11c83a7107e20dc098802304920da4326887d08aa296c01787170dea088435e82872a3e16d497f86bf0a5e23a420e849691d323a45389031133923a653888d994d23cc4536488d90ce31e243ec3a7107e20dc02c824702621bd435e8a5b0a42559402c82490046) (q (ReplayFast.packedGroup 6 0x60c2ff870506ce0f3c1d586f906ae09ac3c942c999e60a2a135c6db0d7a17dca76940712f625f409682c904d6260e4bf9243051525fe67984c292fb49b4771497b8b561b6c2fb94ed0ace146c0cb89a08a5f2684231846101ae0314018852e92cf0a247464961811e03e474642158a86085404e85a084a317dca49937d04a201640288949a66e0a2a22bcdb3107e105422b9518923f035c06289650676085c145490d8c1a158a1b4c36912ce26fc1de897e91d7128c226852f060a0a2a474cdd31cea393c9e68e0a9123035c90348778b2a17547a985bc857b3b9411acc6518c20af4633422f845e001411a48239c5a38f46de8e271c764c1472047f98492524a3b0c5b10ceb441c4be462597622f841d88b708c3f546406b80588947030c0628676842b19bc2a186250c3e032410a44518b621ff2226c2fb0675106e448940886db0a1c4d0424197b2457c1e18b2f1705060e0c184a311d6060c251824106da106c1ba855b12f5106e0c1836d1046060c1b684a304821d847a086af299a51240c086bd1b32190c20d86110026060c25182410d7a1d847a086af1b3253341b686432892060420d835718ae1acc4be84af156e19ac47180131e821abca66858903ce06d4a0382410c8612fc16085cd079e17942a28e971e263c4473f8eb71daa131c04b9158883710b435986b5095e106c22684512a3108b601d807b0e861e1c116908904063ae44228ec8894719d430586750ec2004c1e7818306da1af48678d9903b218ec0c086f3006a00542518d2f16fe3edc3fc46758306004c1b681d9002a19d430388e28ceb060c3b081d906da004c43b8823115a1c542ad897b0c1e1bbc11086bf06962974254928303010d2e1ab88e9216e206440d8f290f8e201c41d94310cea4a841a58a0d230e276a474ca8b150e4e4c53f48238026005447141d986da12bc86c81d9030208e441148778bfe004c0c18877002a0db4471ca65095222e40c0487786da12bc2d581d9047218d23b0c18306da0dd652d84a90ec206021b6c24721010766378837506da04b435a86a90d660762015c02f005612cc27b93ba8c6b18dc67689610c511406466828f11dd0946a4986351c06511a0ecc6bd095e260a0c1c1d90c1e21dc128818300260f3c35e8501002a2dfc6b88d988a0309440c186bd299d060e00982510a0209240c1890d09e3252c11080151cfa11564a1893f1b4a40c21b4c9bb136a4f7c4d741838a02092400983cf03060d5c22a8369002a13c472743698492115412882870d7a0da44e54455972e05921b4c3690b1e23a20c1c5010492091c1108013079e09440ec854d03061154471828711d332e477148e395462dfc91685248a03140449f801312ba07649588375079e1804a8f801513720aa433789711376254c7d389be8a03004c0ec92b111c60214498837500a614041e7825111d24e9448f94429263340479e828b0c0209d248fcb7f002a240e31b84c291d3238c04292b106ea004c2a6890308aa2e1c6808f3d2825227e4a4894684a3094430781d89123417c4ce425183b21834128488d931a3b8a1b4d4430c9a0da4981487f920a4c1c4fc41838c9a42ac5cb818302c90946009871f0d7a09445384793802a29c222dc45b14e1160e27985832a9a035c29745e7879e0d5ca2144f381a60304297445b90ca29ca128c9cb002907660ec825100fe0a1c471426f847e3b920ecc01303b2006401380bd018e07cc098879283b3004c1e781d909e609bc7a0824111221ad4354835119aa14044bd894f00a6116c77189890af24b7426c8d8d16724d3432d445b96fe005431c84c284df13cc0ec826f06de1aa422d85df8e2a1bba22dc26f06ea0dbc12391010d5e13cc0ec86bd1b32004c12483cf0bbe36fc4ae845b13123b8a2efc35102ca116e446861084df13cc00983cf129e09bc303824906da140430286b50d5217dca498d8d002a19bca888b7f10ce262478b426f929e004c27981d90d7a544c13788ad0e2a17fc305897b0dde088435f894f08c2544c1e78ded02163b8c97592ed02161c3c4e4886910da272c3e489fb0e72116ca58893084df004ca03894f09e637b443f930f2366004c98783cf20a609bc68086bd0c223cf42ef85e7123e091cab2487f89e6004ca0383cf03b2164438c8903170e2574474890d131113ce2798877912209042808f410d5e533466a8053232113ce0ec858b03b221dc1ba836f0472091c1a8803309e622b40b28ebf095224fa279c87706de0d441ba8239048e1acc35486af0492076400986bd0ac6501c44f852702c213cc43f8d99269e516a44fcebf121913ce29384f290ef227c303859f03b2227c45693a500260f3c43b810b288624ea43bc89f0bfe21da09ec98f027a26b24e5c6f11749227e00983cf113e092428086050bee524c4d3c66f134700544c9cb7f10ce3b9244fc59f0026501c2b183cf2952227c00a8b7f2886252a44fc6f10c6e185426184bb19e6227c6d9497b8e2a541a4abcf131bce11c4786491fa80e0a2c30885e90c2921de7e3861483b3004c0fb81d9017a0944a268793a1563afc43b41d98f2607644c9488d8d5256723c9c1d90f2622341ba836f050e0d44009894103ee34445c3488d911a004c00a891f0c1649b41e78ee3167a29ca48fc013079e00540fb86bd12062e1c4ae8a710ff2181c2ff8a3d0cde) (ReplayFast.packedGroup 6 0x3d4215ec215069509be2a994ef057a04c404284f305ae09ba15ec10f248609be2a981f70a6e179c4ae845a84d716cc10a42178c02017a09ed3370675017e0098183079e09ac02f813d02160af410b82ed04dd17962ad859e85db1794456860707561be435e82ed06e2091c4c742ed87561be438286bd0d6a1aa4359834f1355085e15e8013030604f4085805f0756501c1248217002a308c11f8c1d159e2d645ce859b12450af60098183027a042c02f826b079e0eac37f8705057a0bb41b58239048e20dc37786a5113e19bc11f8f091c82141478b489f80b2030c05790ff147520de2ad82871276042c1e794a900e10bb609e80130216017c1e7826f027a060c1d582bd0026042c02f83cf0dfe0bb437786a906e227244b386ff0dde1a9435487050696198e48f951912ae25ea176c26b057a22b40098183027a042c02f83cf07561c142ad82ed2756198c1b886b3069e016468095351275198e7db89c9009a2582176c26b057a156c09e805f03060eac382801305da14be1b886b3069e0d2e02c933711d50bb6a8f8a3a857b004c09e94070492524c00a8a46827b017c135801303060eac37c86bd027a0884124824706ca0af430888ad05da32b421b86bf09520d2c52e42ed8026017c09e824904d618444568357079e0bb41438fc301990bb602f8fc7002604f41ab8836819b26740668662857b004c0c183cf027a1c141d5823900be0af435e86f90492091c1b2898f06ae0db209ec18307561c1429782ed06e20d3c1a8813d1f6e01441e0ce03097d04f60c180130756017c1e0860704d622b417683710d6a0d5c35e87050dfe1be429786a90d660d3c377855b13560f3c1a88165083a01c409e89b110323ca444f49aba88e016425384ad082d0bb613583c10a5e181c0c183ab0dfe1c14a89894f0816156c17684be827b04f44d549b1a20644b44d845e58c0e0eac2f249b988821504779499d9e0637842398f0693074c348f048eb91d646bc145452f84d60f0402f801303060eac38292430a5d25fe33a80328a5f22b41ab83cf0a5d25ee315891712fe0a2a4abc62304ce23aa1e0c05f00260f3c1e08217134d09467b086ff0e0a16440cb92bf0ae2158a10bc18307561be438286bd12ae169410b83710d6a1aa41a7835104a1085e4ab85a500be060c38282171ac6252626e9518842f060c1b389570b4a017c13583ab0df21bfc38280130d7a129c25682171ec216440cb85630a42239210bc5a5129253bc133862b042e0a841458685093e3cf42c88551256d099e8dd949f04ce087a4a4c5a526fa252402c495780be18422f2c7612a250f0602f801303060f3c38283c1002a19bc4338b7f1e1217949a28f0e8bcb11a478a43c180be1fe4308405f8bfe017c2fb940680bf004c02f80150bfe17941248247078225ec21b45e5802609ac2ff805f002a2dfc1e785f70782255c2f2951312f712a453249578816544c21b801b00a223ec98d81e712ae05a488c49578ae23d5a47dc8fb11ce158c4c4895691f715c4a6445e586e21ad41a893bb14c90f061e08d370305110e38283ab24850f060c183ab07823edc4bd43c184d617fc009805f002a2dfc1e789a11ee215c447342f79ec2164202fc5ff0026060c1e783ab0e0a1af466885ab0bee501c02f8239048e0d9417b8aad11ce0d5c33a843706d9033623c846b1bc5017e2fb8013030609ac2ff85ab0e0a33441d586f90d7a110c1b886b50d520d3c1a89447019a129c02f80812636079c0f6866b01b20f0445a405f8b56017c48b85e50c55017e1ab85ab079e017c25b805105161a1499b8f3d02c223a202fd40706ae16ac66883cf2486017a221c5f7030616ac38283ab0cea544c2d592431306245c4bf8442882f034c2c342f78b560bdc81e862e84d7004c1e7826b0492091c20b88fb0bfe19bc1ab8a69133a296c11a84a9086e3c224cec425147909be337826e91f7105c0098792829f053c68c926a882f060c1358365048e092411c83ab0df2004c35e841711f6263e65684370d4a19d247dca3d06ae1c1415e8837879e0db232dd0ff14b5115e2569294882f08e41d585ab137618d215ec83f08ae16c420b426b84d6196c00982bc8cb7004c00a85838bfe29c2135c18307561c1413583710d7a1aa435a86b30df226eca23444392de18aa02fc4a700be02a422189a101b20f0699b865a84d7004c13583c1057b0d5c1e7866f05790f061e0826b03061c1485f8013079e0eac2d6812b025a150c4c785831f6e33f47b0819712f64b4433a80332a2616dc303828924d20d5c55988368b07060c13580130e0a0eac1e085ad025a04ac4c790bf0a860a2c342933702d201644bf8f3f034200c447d9512878309ac0c1836707561be437f870500261af41e086070dae46dca76894f29de160c2da8aab2ac9160e382924329de547c2c143c180261e4c51e81830e0a42fc1d5826b08ae2674a498435085e004c1ab89b9025600cc2db83cf15522acc56483c112cf3edc4b34ab383fe3a5c4ab8fb70512385421d8ed49553060c135870507562674a498435002626e409590bf085e00cc2d28197137f247ca8c89bb895a296a4c7c845131d26e62d283cf03ee159c93694ef026201649be810f266e21fa4cec26b0c21263e38289070b420c144b2426b802617fc13583cf24d215741ab8ee292f71c14261426b8026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x392a137c30d20fa2852133d44f0d0109667ba92848307016c0298902829f035c13a411baa3e2992066c96d1b71017e066860d00bd033602f86050236060c1d58705019a3edc04080870253130ca2e87bc819b017c08d860b029e0334370801303060eac1ab9407079e1bfc382812904b2099c345911b0f7a48442058679086e0c14123924a84cf060c02f811b0c16053c06686e100260f3ca0383ab06ae09641378705050a0c8c19b83710f7a0d44824931a82530eac37c87050d7a099c4d0826f0252091c1b2898e84df1be435e836729d903360c183ab00be046c06686ff0e0a15e42a88223219e16440f6857718a625da066c0cd0c16017a066c0130f26004c0c183ab00be03343028357280e046c1e786f90e0a1af42fe82670252091c1b2898f06d904a600986bd06e21ad435486b3069e0d4433a9451288e00cc25380810c62137c1458845221e09d2066c05f0c0a004c3c98183023603341d58fb7025a0d9c37c86bd131e196a066c05f0c0a053c00981830756017c1ab811b025a04ac1b383cf0df21c1435e94070f26099c4c780cd269204a42ae42679b6620fc116c03108a104a62a1851b1341046e02f860d00be182c02f86050252060c1d5870502363edc10bc0510851046e02f82170c0a046c867801303060eac0a79407045a04a41e786ff0e0a099c680930f1e3e12fc2058437003a091c13a837105161acc26f863111f5099e8679407045a0f3c6c885630a4615dc2bc84df0d1623a402b80af086e446c20786748237004c0a7805f0c0a501c116811a8253017c306805f0c0a182c00981830756053c02f8129280e08b41e78259a7ba36cc4d0422d95461094116421780be183410b805f0c0a167a116c52516fe2574551912d24ca152c920421780be183402f860b129e017c302814f00260f3ca038d8d06ae3b8476e84691dbd053e2fe805e8273014404741299f6e4a9a08dc3cf10b625f202fc013079e0d6402f8467029e05ac046821704b2183c2ac822d033e346408d80150cde219c5bf8de91c8239ac01c810300f61d0c3b281288237060c02f814f04b21564046822d033e34640d181e7042e04e41d5870504de08e41238ba706d2054c08d84bf1aee129c2c3422d8306017c0a78259041e183c0468217002605ac09c8467079e0eac382835906ce0dac02d812b015e099c00a866f10ce2dfc6f48e991c2e08b415982b51d920bd476b4267857a09ac48f9519027a099c1458845202109660c1805f029e023410b801302720eac382860f0f2609641b58239048e0da419d81a3033e34640e281530697046c4cf433b80be123c09c42598026060c1d5821700be053c046860f0f2604e4382826f00b604ac15e826b137d083e2ac8fe4829f017c00983cf0c1e085c4d382170026060c37f805f0272096419d860f07561c1435e860906960dac11c824706ca0d5c0a7836908861bfc29784a329fa0d5c1e786f90e0a4b0c2b88d0105863f147b9820f104624fc771817d1ba50da68a0826b0c3d0d2e02f82170026060c37f813904b20cec1d5826f29de123c278433b81161244297425980be183c0098793042e004c02f83cf0c120d5c12c833b04de08841a5836924ca106c771434b9dc61524538426f8272017c249826e8677096402f8609042e04e4248833b0ac10966a8f857f00be04e410b818306d653bc247805b2a3e04c408a810f07561c14009849309e60d2c35292888273017c3078217027219bc00983cf134504e60c187050756490c0c1805f0e0a09641b5813908b6156422a8d9488b7004c0c1805f0c1209641b5845b0306017c09c82590dfe1c142618ba72585053e2a694a9029d096610b813900be060c37f801304b209bc24a808d011614ba12cc1830e0a0eac92182588a5f53f40f9859084b3060c1b3813900be1c141d5852f04b22aac261951f256e02ba297c18306ce04e402f83ab0dfe004c12c854d29de13c6498859088b70d5c221d3b9029f0f3c03884f08273004c1e78217134e017c00983cf0272053c221808d03ee0a1c1b8845b06a20a04144898d02ca21fa22dc05f011a0dc4354848d2ae1110e0a78183042e04e4009805f079e1be435e826f06ca0d5c22186e1111a36540fc92971349110e10b813904de091c11c814f00be060c1d587050026110c6ca819f29c23d0c0a9854300b1110e009814f03ee110c5c3894088874cc422186b111fd110e0c183ab0e0a085c09c826f06ca08e437c86bd00b2034c0b084f50a661ada0a7c05f03061c1410b813907561be42218561011a09bc11c824706ca053c0cd8455974e130a0a7c6e10ac21af422a86b1042a053c52d445580b21adc06993be8887017c0c187050c12085c09c83ab24860cee009805f0aa60d5c1e7826f04420cec291807086770da4932845484df060c1d58705002614ba09cc01300be0f3c1378357088604e4046888c8273085c22186e103060dac1b383ab0df21c1400986bd067653bc1a584f30afe1ac409c926a8887060c221801303060eac382821704de0dac2d9801d025a0d2c27986b10d4a0b5c22d45b384de060c1b58367042e1c141d580130bce04ac15e85b30cc5179ea778131069613cc08781150d4a116ea8f928884df060c1b58367042e004c02f870507561be435e826f0ac21b84046833b825604b415e80310b66247c35b9519095a) (ReplayFast.packedGroup 6 0x13e4126cf77049913e67bb857e89bf091c11c86f1069a004c35e86df13220e5c1c985b102ba218c87b44b380be0b2401584af848e08e4009827b09620dac09584af06e61ff44319494896318cc1ba837302a24d0499f83910d4a32240e68b4518a618aa1b6c34d0026246ca68815906da09b409584f52406047a164c02b00be12c4164838f8dbe0d3467d8d830d7a061425994ef0dbe1bc426f809f0c4630d44728053254d0b26258805f19f60d346c1802b0c66004c35e838f0c1a167c92182c9254d0e3e1c786a50966188c26fc6330de212fc69b80530c1a32b2259c63309650e3e4a7951f1ea253bc37886350d6e11941c5838f09be13e4306859e89f30de4953860d03ee26147db8cf3170e4c1c6f6897489bf1b8c4864185869a0e5c7f6818489671bfc13f868a8963017c67d8d83069a00ac31980130d7a266c095818706ea150c1b9867504d2087c25891f51a6e183421b44b18dfe18cc378868b19e618344c792a686eb027c05e87bc86e7150c4bf436d93361bc41a680130d7a246ca68886304d2150c61a4259922e2d1499a83750721061e0c3854308b61a9c9f984b3096200cc134821f05423fc41c88cfd02aa137c145418786da5142084d07501b100ae02f834d00261af401586dd04e2488c084839303a21bc42d586b7030e54ac29685f10cda0f4a0c3c01302121bc413886dd0d7a16ac988834d0726488c0e8899b2552218c0c290f7017e1f4c2f892b70cd506161a683930026360c83f841a82cf4e4c9ba891c805700ac009805f02ce061c12c834d0d7a0dcc11c818508ab12a42da910886e7004c02f8167030e096436f802b0a6e0d3435e8d8319f653bc4a786f90b6a1adc8848a5b0af214ac3e28f19052f3fc46d0418780be266c015866f02ce14dc1a680130d7a061c36f891b29a2056422a8863191233fc1348ea300661c8c3e94187830e0a5c06380cb0b0d0a5e009805f02ce00ac0c38a5d228614dc14b822109f2439c5ff8c0506e64a841db8a1489f3266c95b84f9015e10b4aaf89a489f308e44cd818100660dac0a890f8852f004c02f802b030e266c371834d1b0633ec229812b00660a5c30843738a76151460042978e0a4adc0578adc830f017c0098187052e009c04f8863277609ec5f642978056061c11c805f06ca450c4cd816709ee0a5c25490f6852f08840098537069a04ac0a8829721f2067caae897917fe301413c8391075e4a841b9418780be0d94015899b00261b8c0b38537069a360c67d812b0dfe114c27c8863268e244ca5f81870b21114e134845305eb1a1417a907f292a087a27cc4a9006511561a6812b08aa0dc2015c6bd0026017c0b3802b04b20d3437884f90472091c4c885b10c6e13cc13544f98026017c0b3802b04b20d346c1894f09e6060c09844f3803605746d08ff71fe10966371951d061e2f5c5698995175a4be43278258805713cc015836b03b113ce015823900be266c0b385371f2a1c14279826b21ae19d487b402b8056017c4cd86e30026360c67d812b0e0a09ac278805904d2296c107861089e309b499b8453a37e0a2a015c05f1336059c29b84f10472114c1b5812b0056026c04e809f0192032c86b862119a61682015c99b0056482a229c23913363e5438284f304d6435c11c84f708a643da279c15108aa067c352827900b20e4418382ff0c5513c602f801313360d3435e8d8319f604ac382826b21ae116c35384ad2775083e046820f25ad116e27c826925de087a22ac151268209e40cf441b872e0dd667e828a82cf017c1a6801302ce1b74138922302120e4c0e885ab10c632246ad866b20210d9e1a686bd2a3e12b41b882390c6a1ac43528d771a320d9a0b3c01302ce061650a8a29139a298c53383b70d8249da0b3c1670d861b04542416780261b940c2841b150a28bc4288f2902ce214479488590e72455c1ba441b830a004c02f86e50836214c40d8f5b225a088420e8cfb0e0a1154519845114611156372841b10a6206c896841d10a23ca40b388511e52216439c845115164be41ba41858026017c0c286e50836214c40d834d2a3e12b41b88221047216f42c9863488372144794841b1459114694991a4883729f48ab8a1886eb27145078a231436193c942426f94de29ac50b8a2b25f229ca0c2c05f069a004c35e81850dba09c4957922302124aa40e886f10b561adc4318c8907a619ac06b86011f41061600986eb10ba1f840c2823594522734531826f14cd061611a80130dd6061453c8a2d06ea29f450c959914ed0dd6254863703b212b437f8374830b004c02f823506ca450c37588511e52106c0c28a3302cf2a3c5438a1f02ce2a020c2c6eb10a6206c2288a37146206144e344518dd6216439c88531036114422a89d52b32276a22ad277250a0edc32e8a8a88a328744e28a23030b165c0c290b6883712a4009863703b212b437f841b14662a3c50f8443876e45ba20dc375145e4a2c39f437590a23ca41ba89c513b64be44e9437590ba1f841f181d7041a226a11ac23514d10d96009891b29a209b47f8423580be1bac429899b06ca0dd411a8a6d0e0a089a1b6c6b1268d0da625682390c6a266c1a686bd017e13dc0a88367a65e2e3c439436594d229ac6d2873e86a33df41918f24869f0a3436693e90f9e21bc387433b8c4a2ccc5a34323851a0694a8042bda236)) (q (ReplayFast.packedGroup 6 0x1094284880b103a441430f420f8cde43cc0ecca770cba29e20c3c11b0db24d6c1a686070d7a3e546c186f904f6146c164415b8236183c0ad805f29961d8408d86d90c1618dc096818113360764095836b120e03340c241818db2157c11a8fb304f60942096c11b0db23e546c186ff1f6642fc096855e82b7017ca65801302361b64305834d0d7a4d6c38a89cb06ce056c1b594ef046a0964136827f1452060403593e11f5e298c53389cd142a0c341db8dfa83033fc41ca415b80be532c08d935b0c16183c38a83670c6e1af44e582ed26921b643b08013069a360c13d90f7072e0e4c0ad822f07a504b613d934121ed046e35e805f29960d340c0863b023604b430281870472091c107836500be0d341b786df042b09ec11a420f8c761be41ba418780be1b7c35e8d8319f6061437c826d044609aa096c05f02361b7c0c086f106da0dc427c838e8237083c08d818100560924538805f2996183410a812d030d09263028180841f046c0c0805f299600ac6c18605048e29c40c3c63b0c41046e0c0805f29961af4378820f02360dac6cc84af0b59046e10781810026017c1a6802b0d7a046c095812d030e299208dc20f0056046a10ac5630b3e0de2107c6f10302017c1a694cb00261af46c186050472091c306898f041e09ec258420f8c76158c12684570afd060602f834d00561af40c08215041e08e4124845514c9083e107805f042a1b7c0c086bd19f6061438286f904da088c137826b84d606aa137c21500be1b7c0c2826d044600ac1a680130c1229947f88da10a4615c40fb926d04fe4c1c51a42238966017a10ac02b0302083c111824706d6299447182151521088e10781810cde017c1a694cb0056004c67d87050446106c254826f025604b422980330552218c466892f11de23f44969189125509be548821504d7016c555422380be083c015818129960d340098609083612a4111812b025a09ac45c803284d709a42d482f5043e0a2c7e4826e844726242b185fa842b36a49f98499150648f4544420f8302004c02f94cb0056360c110824908b502fe02f86df0c6e1bc41a686bd1b0602fc11c824713221ac410a946d08323f120c0c6370026017ca65802b06d2088c08d812b025a09ac86b80cd0cea060487b84f10c22083c538422386d218dc378805f069a532c01586bd04921fe42d2942b085e088c35383eb14c90da602f94cb1b0608e420d8367095a18d435886a5268e0da220cc15b28be0e5215cccad057200cc88994ea857309a415c821e86eb554c1ba84188983444c26044198e0a30d401983730832103c25d445b944228d453d8a8d13b21ea4544441b805629921b8c2490d7a1fe42d2942b085e10d4ab283710c7e1acc88084350b95105e00e80ae85931b6413d932685871bcc9f984190d6d0a5e37f8fb31fe2148c6d040bf80be42a46c182470dbe0d3400986bd09be02fc136815d052d0af6220887684df33f41c842518dfe33ea11ac05f069a06141cb836b0c9904f636c8607069a1af4a77894f1ea216d435b86f9027a33ea117c0d7082d04f636c857a819b09a41368058805700aca65805e805700ac2fb802b0492004c02f889d069a360c38280cd0b964d24352818504da3fc41ca810f15560cc2066c02b0492182409e805f113a0d346c180130d7a016c21780cd02560944302842f00b608bc11a86b1268e0cc2128c1591fee12ca11ac05b0dc608bc1289269046a1a9c646845a84a3048420e822f22861b8c372885310a22024794826f046a13a4284423580b64d1c9f98033096e094413482f5051508be8a18bf70dca21447948a6314ce285451492f92b32313a066c02b0c0a00ac2e180130dc600ac124805f1b06016c1a68131022a04f4a7782a9085e182444e86f90dfe1c142db86bd06b21adc8d686bf22c2158c4c486e510a2217479487e1046a4fcc13784b704a215d42c882c31bfa27244d488e1019a1cbc9ed822e8573130c02980af097603148fd413d8056092402f8d83113a1be4382834d00261af4a1587f90b4a181402d842f04461b7c15c812b06e609a410f813d03120a868268390827b0a84134891f051619dc09e915b256d0ae6a77951f0c6a016425384168447016c35b956525fe0dcc13492a90836087c27d88dd2a6d04a601d9498805700ac2fe802b00be0b2409482bd219e18ec1a686bd04461834296859f129e53bc22a82b8857b04a4015863b0592017c15e860d06ea0d34009852d129e167c27987a1098514b636f834d0d7a3e5429686f9222a53aa296c6bd1f2a360c37c955321ed0af635e805f069a0b2409494d104d2115452d4129805618ec164805f0dc6004c15e85370a5e364429681ed1336183405781288a5f183493442bd805618ec16486e30026179c2d085630b661c6415e852e8b670b242d08a3d0b66214c40d8a6d220a29a22f3c02b0c760b2402f899b0bce1886306862102520af619b82bc8c4302bc07a82bc8c3f10948968a7e8bcf017c4cd82c9069a450c37288d910a629b452d8a69044220b42cb8d83025609dc13481850d4e1a949f992d5043d16ce3728fa30d8a30c22d0c60d005514b63718bd715a62eb418792e52a3a50141db8655051e3f3228dcf7b2a5512ce0098ff112350b26164805f096613e613d84de896712cc164805f0dc600ac30686bd048e0d34378898f0ac6) (q (ReplayFast.packedGroup 6 0xe42258c3d3297d12ae19383a90c861cdc38e854d12520fe4a7e83c90aee12aa257c57301b112ae8248d3d097d116e04e87d888b300b41a98269264d115e255954088ab014421b445381be32ca1bdc4ad0c6e225a1bac4ab00650da684193d486a338448048ddc867312242f843378c923cbc113886884a303bc0738dda82871c6c1d4845281a3004c128833706720dd406886c70dce21743f088510f823ca442987c9209608846db833f055a005431b861306ae0da41bd83512426012c0a1437b9f1a288a1b4c6c70dce21447948a37141e0da4a18437581a20d5c8b78a0c86730cdc15680d104a2005430991850dce214c428885d0f923ca43e087e106720dd44ef8f251efa0ec49b5834719ee0f7c1ee8067040e0ba40758fa913ea27c432991fc86eb00545898b0123ce2c3c22b81a529fd0ce606891850dce21447948af315fe455c578433781a2094400a83370dce2144794833927e22a844e183751f1a276a1bacac715622b0c1b4c5ab08ad0ce612880d1066e1b9c42e87e110a6005419c8369161e03441ab89f124ee27021b4c7c913c20d445838a95263e2c2219ccaf315fe2bf4578959b1525050e50a8a4b1e4a3df49b581432646040c3af425184a2296c0688251002a12b498c92650dce214479488530f920ce400a8be114020d44511433986723e34500433981a228aa128c0d1002a09441b4926506710da638c86370cca47a219cc0d1002a1c6412881ad0dce21743f088511e52034400a8637145227fc91f8a66835b433c38c8637095a114c7bb84bf00ae02ac16582c50d16540465181ad18a509461288a7304a212bc4e743378d821b1c19c918484a3183419b85fd04a10cde06880150b6e28ec31b84ad1eee31fc2d8845b14910946068801506f618dc2db8571095a3ddc25f87bd083a31fc02b8337222e392c2d88d910c8a116c29b86eb10a6214440d880f04a237641ba40d180260da40688a7288371914113436986d2106c22a80d12af647ac6db445581a22832229c643095a3c8434f869d0ade456c0e78d6518a5106e068836927e2276a1b4c0d113e90ce69f88aae865f18ec2568f770c1a31fa08dc575064a1c6c31d84ad0ae23ddc11186670cd2046c11c856281a3004c1b483390752418442c864301a24fec1978a6e86d3034419c83a920c2216432193fb10a61edc197957b08a50cbe1d48643065e0da2068c01301a229b406889ef0672418442987b7140e3e14abd90668673034419c801320c2214479486c108aa11641e1841b13aa3cbc4eb441ba0c2214c3e4925113de52c44ee43398c76106a192c575219e18ec19c900f0f7a1294192443b815a10cc87f40d188760f6406844afa4a227a221dc6f10c6e10ec7b2869d08b6237cabd89ff13ce434449f445393e2282489a8f848877114c21d85ab11be0dec22dd52922b511664e2925113bd115e83088530f9243049f48645051a40421bdc37b13cd10ee46f84550b6e115c82593f1207610ec8de89c488af27b44ef91bd13e111564e1925113b9114e31b841a887718dc4eb841baa52487a111c1e90445106685c91cd1902454c33381f120a1104e146864527f90fae2d58b50871f47e41db8c1686f74fc44e64379a5be50149f8895486eb2c7c8aa8b26801f0dec00743398e360ce2004c6f120b203541e78271264a1c9c00443718de2511a167c5a5059d0dbe0228c4c85df0ffc61c400f85de003a1b6c1b720390dae2b1838686d34734322933286cf50ec222436581124fd217ac53b17290bb60628fe91f410b26352934106610b0e0108a84857313ac9b942a98a8a08fa14bc64f151509de09b81a284df4bfc8cd426b8a32164212cc58509ba1a2a128cad515ca1444568424da5fa51c41c8424982b215447e8424787de0e440f781e90ae2058a11cc48f0b2108d61938722845f0fbc0ea8586844707c4629421582ae0682107cd1724d506ae256894922b5061e17283db0f61042e120810b088214920c2c1a3033e07140b44181895a456c25187bc82b73a4c708843b1da104f6247855c825b080421d412b8e324fb208dc4bf1a7a164205fc44b204a4c8a037c5ab124d017e1098d028057100c3ad91508027017c1a680bf04e200ac36d83930026218c05f834d00261b6c13883932446057c82c8831030900ae05f85ff017e004c35e805f069a1b7413892230726074482c841b0056266c9a0818510c608e427b806e8057106c00980bf00be1b741a682710726488c0e89059075e00ac35e952b03961ac42c985ab0ade12642fe8a9115121c443248a8c817f04ac02f8365025a02fc08d812b0dae0852096c11b017e017c1a6812b0dae08d41368013052e33ea05fc05f069a532c08d812b0c16181c35e80bf1f2a360c38286f90472091c1ba412b82b6017c09e812d030204ac08d86d90c1e266ca65834d1fb6181c35e818704d209ec13b8cfb0e0a1be485f82b8830f046c36c860f0c160d3430380130d7a06141cb839304720dac0c588631202482c2098fb32226529a0c0c05f025a04f408d860f030104b609e811b00be1b641a694cb0c0e004c35e8f951b061c1437c82470c1e09ec1c98c89195a04b405784c0827b056c08d805f29961b641a68fdb0c16181c35e935b0e2a183c7d985371f8e19bc0c38121027a1794a7782350de60b0c13f8281035613a40298459041e) (ReplayFast.packedGroup 6 0x38d490a8dbb0473119c13d84891c464dbc71941f58a0208e413f871d12520de40fa423984da183c90a827f1c6e1c74307852d1c562bbc3068e3509ba30fc33e8e3883eb54fc136852d01b21c744948433048e279c5338a5d0b5a273206fc13300de037c300828900de183c2b0898d1c6e07d411c860f131a0ebc307921523d63eb430684b08473360413283ef0722072c0e2899e83eb0a0406fc06f0c1e119c06f832703ea04cc4c685611bba0f6471b803904720fa473d955b04b231d211cceb306ee0e4477181cb1cd20fdc3f58ec51cf64cd40e28be883eb09fc06fc06f0c1e119c0fa8263131a15840998ddd1da20f241ec82391c6e0e3401c84592702362406f42658d4e17c2131c1f500de183c23383d9219626342b081330473377476880e7047236fc05a8cf50e9252b426e87b329ca0c620fac06f0c1e07d44c685611dc63b4472b81c1026608e672b8ddd06ee36fc71b8921020242620fac3ef039607141a5816280df01bc38e81f504c616420fac265078a1b7422c82710b9a08e42b1898903e90f160378239078a1c741fa43c580de09941e583c903e2036411c8611078a13748e643c587d20f2c1e481f10bca1842132c06f0e3a098c2c8806f03d2099436e8271259a4bf40b1426580de07a4a9f8265011e006c0b182810721099603781e90472099419a861084cb1c74494953f298609941c882a38516058c016801b04a5099613680d909ba487c30842638472158a12cc1b9036e395c0e58e6883eb3acc1e483d906ee0fa476882e304c6337c3d780df223e50949a540df9d663b441718ddd0516039c18982ad207a46d4704406f847249a42b283d906ee01bc88f8e1103ea0f241e593131cf6037c12c85cd0dba09c422c8eb304ca0ab41938ed105c613ca132c3d906ee0a8c762826519be1ebc9e585e084b34c4c308871b066a09620fad2690aca0f143088335111501be11c92690aca0f6403786110e360cd4768888b075e0f241e581f504b30fe412c41f58aca49a46ee8f6308c634f47798e111dfa00dca4c81330e9238dc3d9921523d63f641e8406f9b021b741388459078a0f240fa8ec5168a16bc15586392a5601bc35a84af95d62f4a0fac3c5079609c47598ddd07b20ddc2258cdf1fea1ebc3a081f51cf631dcaa241f5a1a607d40798ed1279638421e2c2711d661b7422c85cd07b20ddc77192cd09f24c240e58327266a1e5473483c51d8908e62ff860b047219bc31284ae8a7f15fc88644af84721b642ff853f08b24ca4305866f02660f6425793b305120a1c14085751c56389471188571be515d6a3584b118f112be31082390db21ae42ff853f0796187c0998459095e15ec75f893b0aea3f0c30a4575a49e0a2c2ba893e8af715ec31044af84721b6435c85ff0a7e0f2c30f83c90c4204cc1c1827f29aa15ec1fc8ebf1276185465685db015212ba2edccad00ae4afa2bdc58b1f2514fe36c86211f260934280c27f0b160fba11cc60b0c42536411c44b1a26a47ac327895e886b019c21a44a58a0224aa21ac20705d23ea2176c6bb085e10d42e18b91006630d48348354841f09143048641064e472405682ed184e083c145858506621192176cc8304d209b415586bb0de21694a20824f2a4909ce13984b0841f1b7c31141af8dba09c49a081af0de649ac107869f1e5a2fb417683c919e21294a7545158d8a14fc3728851101e2164414844123e2193c28a857b0bb513d633688b486ab0d5427a44658c7e0204019842f050e172a11dc46525a212ea10fc6bb0c7e1b7c38e85a518d610cc06687610cba18c411d83530bf6087c2fc828b073252e413546638d9648dc9b492288cbb1d84019823b086a524a32dc5a522b5194e0408ffa841f1ad4107464d885e10d45c8457b875e15ea318c3cb02be0e42315c633066a14b438e953f18a61a2a11cc6d9115a11642ff86b90c561c7431b8239139518ae456852d0c1e1d84219837b0b0d189664582351149188e1aa93428c43157c7c9461f804a3dec0b1459f8c660364629921104390fe637e870507f108de1a9823681fb19ac95540a980fe02a407e42478e3a24a4a9f80130ae603642fc826d2986091c016801b015e094c95a84c28aeb15cc2fc44338c6e0c7606284a70f7908e619083e504fe525402c411b8e3a004c31b921514ca12b408d8f770aea12fc2198573047202ac18e4239a22e08e208dc571095a004c09986370de2158c4c48ccb1eca046c2cf86108bf71bc41a982690426425c59842bd84520af22f8c6b10d6a54aa2f3c6cf220a3d4c91445b1a3ae44b2251d02f22590e6e2d8839a889b128c22645e58c7603648d187bc846f08dc94845b58c6e06aa2d9c1311b0506064e091dd10a620b44fa89df030227bc14790d5253a27c4322832483031b8c08d88650c6e12b42cf83af03024cbc35881cb1aed16b67c888530d8208a47c48f3120cd1686253821c8b3f1b742d584590c6916161a994de87d71bc41f5457fa3d644d49c9895e89eb13d4a2b42d9813a026416c457b84aa4892297c0ab06524ffa18ec3a901b20c749cd452d83d24e42292c0ad086654ea28dc433092d144699491c7072513ee1388551261615e4a2c8fa489f309c436e83ef259a4bf4a3344f39ed20c4a278c27b238e1e5a113c649044d137e06c937f01564ffa260c1552ac112ce0aa819d038e)))) (q (q (ReplayFast.packedGroup 6 0x12c96883a90c0e181409e857309ba03547e286090c0e158c26280d7048a17dc156858b07a605ac0ae828103220e444d1415d811605541168ee502ba08fa116c1bb037e398a0aacdcf1b9a374c6e38dc3073a3712045c08b1b9e374c0c38dc4811739cc116809502aa3bc477f8e9101163b3a0aacc9f03ea05542388fbf1d9908b67638ec31d8211c411f4035806a002432086bb0fde0b2c25f403584fe0c6c30386050bee002432086bb0e0e0afc2be86050bee00d426b863c806b190435d8009048a52d438382bf009618242fb8db3013e0c6c193842f049e00d4354925d00661b8411681511fe20e42116c98906d500d632086bb0012091438383270c0a17dca5a84b7013e10bc1278035214e0f3c0e892ca806b52d404f80350c9a268a01ac393002a0a72004c6410d5a1bc435186ab0d5e1be42fb8605048a19bc1168009006a12dc16e82890969002635786a3046a41641e7800920dd099e797886d0e72474495082670cb108b635d85cb0dee1ada10fd10d01a2485210ec66f060a21144b241f1832e2fd20b2c46704b24b44230802f02ca26ca0afc6c324f648720aec2e91dc1055677f8ddf08e23bd2084c2891bbe174c13f8dca81fb169404286050bee16d452d40c78bf20422054c5672939021600986f1010a0f2c063815500de02a42bb85f88153004c37880c702aa01bc0ae80a90bee083c10f40a982ba004c06386f102aa01bc456808507960f2405483a90e6e036407e84ab0c2103f636f85ab04e203f2054c08507920f2c063815500261bc4037913f0026031c378815500de04cc36f808507961c7439b81f10e0609ac2b885fb1f8a0d54054415d8832004c06386f102aa01bc0998085079615c47e283550dbe0f2438e859f0e6e07c4381826b0bf602a6054837282ab021438e942b02aa057c867815c82bf0ea45b4415d810a0f2431b80cb013e0274669821c82ab004c19a832707ca2284458888711022304114925121ea22e42ff88a8818f02141e4957b03de031c04f8155066a057431b821c82bb032c04f809d1a090556065809f013a0fe4a1c821c818f07bcabd808507960f2438e80c702aa0fe410e85910aa213742c38cd7010e0574302822d065d05766698677207a25ba0aac085079617e4063957b079218dc26e821c818f02141e581ef0e3a16442a884d50ad1021638e8929010a031c43d94a10e0a0cd40ae85db02aa0c742fc415d813a027c317827f2929031e00986f100de00a4013809f018e058c9978634810b54fc36f90d906e2057c0f48085072252fc21c826d09a60362042c15f03d24364a9f808529860c8489f408582ba16cc0af81e90e3a54fc49490d906e20fcc136839906a6177c29884f506e6021428d44f58e3a24a436f84f48bbf1c74a9f892921b20dc40af83f30dbe153429384f589ea16cc38e892921b218ac456821f0c210fce253870882bf1c7449490d90c560dc4a9f83f307de1c1419085db02be135406c45db87224cbc96680cc8b6705640f7855128f206821b8c6df0e3a24a4a9f85b30d6a1a8435983710e0a530c1f9832103d244fa2d9c71d12521b7ca9f8da10726057c13680d904fe530c18e45af9d2a3b4c15a8e128b5b156c83b457f83aa406a2bdc3af191515d61478ccf20ad15961db83410b2a473c434853f9036428c27e85ba8a5b50742f64529a6762c2a109c6b7042604748a044d18ba61344894450180d2025c266903289f30b8c8c544f3821e103477c44a38b662fd220dc529108d0fde108801304a50fd625191ec878b1c6431d841b0d150de638e8d58869717dc0d5c5a50c7e06aa18cc4eb0d2d0c4e8e98820861f099495d8f5885d311c476f42a3980a4cf2132c4c71081098e01e807726c20394737425988c611840629482848f036438481c7297d08e636c85de83eb018c0348dd6815f0b8c0574181931626dc2208998823737140518df681bf07045de408b80761d12037c06f0c1201bc303808b0c0a17dc2b1813304c6257c8f591f32269022e03786070ac6262409992151c6d01be09981f500de046c0458289075e183c06f81810c1a09620c0c49504c5037e1ec8377242a38947158e3505c603bc06f82ad06261ebc66f918b050e388a06fce2b1c4a3edc6f982e306ee0a1c71180afa7c6462a045c11b01be01bc14480850e3a24a404580af2986124c261411b80de037c0fa81810796046c2fc84c507ca0fa419a832707920ebc30784670472091c12cc60104b1091e6dd8e35050a4dc47114239898a119c90a8cc51c4a36ec71a8e2104ca08e47958601048d08e666281cb071a058c5cb8e1f27a2388c04981b71c5200ec174947e823701bc06f81f503020ebc300828b0442183429f8dbb1c6a08e4131806f0c02183c06f81f503020ebc306828b044214fc6dd83cb1c6a08e466282471b7e0e3408d861e8473119c24784891c6238cc01e936c83031c7430783d9072224a40e5823905460c3c90a910d23d651ac1bc92510302279a187c3771c4a38bc70f83f71c510a8e38e892907224cd4016947084731c7449483910a5a0a8a0fac0df00de04cc14082710c1e07d41d790cb047236fc12382630c1a0962131ce37061e54748fb8954848f48544da8971135e256c4cb84eb0682245482b423983ea09c430782470c1a0ebc11c8259a3d612c41e842399b7608e471a4247a42a) (q (ReplayFast.packedGroup 6 0x285c526833f104e4ce40d280b2825b29cc0158a0123fa00d44e786cd00f229a408f8a6d077a4744146801313d2330c89c822106121de208fc02b14e6296c50080cf142d00d643487b700f229a40158a01243600d2067c6cd07861c3443487c927d20c8c82a40798056280453986cd14b61bcc067811f14e222944e78a17078601e438688690f924fa482a94b1051a0694a808a6c80f3296c53986450cb629b43248078823f29cc015939e819f29cc0158a0114b628ac1de860714e2005432d864507a102ce0158a010da6296c274869109da13bc6bb856f14da126430c882f10661ee43e187e10f9e00ac500833f075228ac50b83b124323df47c291b107020f7c11582250e5a0a9a045c0cf005603449ce402b94e6296c379802b0116337453880b3139e004c4f49251019f181453440b394b61bcc015808b19ba29c48678a7320c202cc42881431e52285c8ab8a2a816729b452d808b0de600ac66e8a7120c22144794913d14d617f4045ca6f016629c40458a6b23e629ca045c01313d200ac53780b314e217dc53493f1139e190c067808b14da1cf453940cf8bee296c254801313d209c40598a71005629a49f89227139e0884321832705ba2adc22d828b0c0202b40478437019e4aa49cb8f77035d022e321808a8167181c5348a6f0056296c379801313d217fc0598a2b114a380450b89cf25ee29b2059ca6b14e61b242b28a16805700ac01ac01313d100ae01589cf006a29ac37f80b3023e00143058a690e7e29c208fc02b139e1bfc08f800514d1047e059803514d600ac4e7804b149a1b3c50b834106ee16543068a3d0882109c210860b14e21b9c91691e51712214c11282f100ce09743e490a30f2246c49cc40b3806a29ac01589cf009629343678a1706821bfc0028a690166183c5388f9b0a0e1cfa059ca3d006a29ac01589cf0096293422086ff14de0014534951b14e500ae1ac802b07b20ab41d640798c0a29ba015c03514d628ac1d4802b139e285c53980b314e249448308a6910a603f4302882d00f102ce01a8a2b075200ac50b8341139e29ac303914914d101e653794dd14d900d603c8a2b075200ac5398035139e49442c1407980f2273c50b870500960f642ff8a710bfa18045379269011629b4acc8a728117296c2568d270c8a29cc12183d080f3004c2ff89e914e24fc401ac5f714d100ae1d389e8800b01e432080050096002435d8706800b17dc30480050b4e11842e185a90b4a1a943598607048a18140048641055a1aec2db802b0aba158c3f7957b269200541bb85110cde00d411f808b05021852045c6a50d660e4c1648397015a074485340359dda3b1c74a8ef5040601241fe82310f0a1e347fa87e5089610ac75a828121e500ae2fb8609000a16943038605005619bc42a82a31e0100ae2fb8609000a169c23085c30b4a181411f802b051237b2015c0050b4a16a435286b3048a00ac16991c90a220052015c24508b617dc00285a50c12181411f85a708c2170c35286b30d6202b41988ded223e0a049a08015075224a47a58c11190635047b08f4d023d00163038609048a18142fb80090c821aec12794b5085e00d422d870700960ea4968815d000a0b3c1628079002a2e449798033005619bc045823f05520e1c1408950811719bc8a186e710a23ca47808c0521ce478c17a402b81fe1c1c1d48015015612dc162804b25a2116c20e8537027a158c375815110b2214442e87f3101e1f84096808b00e60a040cb8391075e329c8b780b31d2a3bd477d8e391d8e080c0228069012e00aa059c23f090202cc33e83dd146d02ce63d91551881022e0a8816b08b6004c156828b033609b4a9391c525fe137c1c581b5011605540598e9b1e3a00ec7788eff0e8a3b3a096c19903ce558c145411b88823bca03cc6bb0c82002438386070539001601a800502ba1aec32080090e0e18142fb824505a621141d486070b6e01e41a580150cde0f3c5bf88671d323b5c70b812d1d7101e6025858701a6075433b828d07524ef41ab8eca800b01e4122803505a60574a5a85f70c121aec32080090e0e012c96886070c0a0ab400285630a5e046c14081910afe0e4208dc16b00260a2c0fa822d238e4c84a31819525fe54640da811b07161e3c0c380910146377c6e78fbf1bb5061e70281871c15001603c8245006a0b4c0ae86bb0c820024a5a87070752012c22d842f049e181c3048013000a2624297826b28c6043c016829b05160bf4acb429b85020a82135c45b045a0a04259901b01b20e4414d9538845b0a2c2609320800b0914a5a85f70c124b442db800482b705bc0514079848a52d42fb86090d76190400480350e0e012c96886070b6e49a409e800582b638447498ed1000a080439780e11d661d4414087311bba254403c415d8d7619040048245296a00d4383804b0c0e18242db80d702ba0b4c11682ab03fe0afc135813c857f09ac934815a84d715cc95f422d894e12fa0aec15d048a52d435d8641001200d438382c50c120b3c06a80c501ae17dc1d4845b085e093c3038605045a1e24140826b079a0054a4f899284d7035406b8b9125e611940a892f4845b0914a5a85f700964b4420e86070026254451c829d0d8a1b9c429880909d614ec52189e314821424749835b0fd9057612294b50d76190400480350e0e0b1430482cf0bee) (ReplayFast.packedGroup 6 0x3cc6ff80910a1600040328eb1018202f4096816b02f605d47128e4d0a620b5c7568b9100d20fec1b3412d8122108c47c88f506ca21e205bc1bb01e637fc048850b00ca3ac406d8063006e02dc759817f000e52143a08747200e1fdc3c083b903be41e47328d191c9903ce75880f101ea03cc6e58ea71cda0f6c0dd80b70faa3aca05bc51f05423ab2003c17f210e5212000ceb1045a37fc05b8eab0002131c14d4001845a37fc0968eb3000e372c0798e6d1d62019406d8001193a5212000c0010a1602dc755822d1bfe03cc73680071b963ac405e8d331a6a000c01c803b1c4a3a041218ead19c63934299852b09e5090e000850b045a37fc0798e6d000e372c0968eb300ca036c2988e4d03723f5a000c0b71d5604b475980071b9608b46ff80f31cda05fc75880f51d4e018c03280db018202f46998d3504863ab4264824f1d6a0b9c33e909b17b651843ff8e4d000200e401d8baf0fee33047128e811d5206dc087838d1cca103477c856b1301093e1168dff025a3acc0038dcb01e639b40bf8065202a08b46ff812d1d66001c6e580f31cda05fc07a8ea701b61d1c3c0824f29223aa2127c0c5018252b42c8871d176d090e05b8eab018a0656204848508b902de0968eb3000e372c1168dff01e639b40bf8eb101ea3a9c032824f04c61d1c3a587810fae426c1328eb51d5e10440ca80b711060f641ed8ea925a644842f18cf8845b001c6e5812d1d663ac4060822d1d56090c0b5888902fa21247128ead0a6201aa121c22d1d5602f406280c3048639b48118ea7000e372c0968eb300ca3ac49e090090e821d2c15682b505621f8c3eb8e811d4a302c6a88eb50c26189ca3d8eae845b02f406280c3048639b48118ea7000e372c03282a720120ab415a82b11d023a9402e822c8553131c75742a7817a031406182431cda408c0038dcb025a3acc75880c11a6634d40b5888902fa3894035810f0a6614c4295840d1df20a8c7564243800e372c01b812d1d660194a428743206e09aa003c0f11bfe3ac41218eab000e3ab40968eb301ee39b407c8ea700ca036c8dc87530eae1e043eb84e1213602dc75a93af02ea1234a4d85311c99090e0038ead018a34cc69a8409090e106c22e40079d62132407b8e6d01e237fc0968eb300ca030468d8803100240b481b91931c4a06a400384450a161434726818900d506a6078826b1bfd04b61218ead025a37fc15382a91d563ac4264806501b606a495b850b09c23ce466641a980ca0afc732856d1d5e210c28581a8857f03dc736836d01fe040c712804d287d0aa615380f91d4e04b46ff8eb104863ab403282a91d021cbc3ab87d72136061e0c38eb485530a9c0968dff04863ab46998d35055206a607b8e6d1d62132403280db256e13844008ff3197a40dc13591512326000c7578e250ada065cab38e651c8e06a2154c49100a2148428c86b70b8a32b2153c12d1bfe372c03280db27aa00dc42742a39d4e3a0409490830e5d047e6ff8dcb1d62132403280db023e1e8a135c0db014904b603280f101e6372c736812d202a3ac41218ead0992019406d87410e961f5c13584e28543142c2918ce31c9909ae7f5824301e203cc096824f1d5639b407a8ea71b963ac475684c900d2019433d867d1d6a123c1358ea9195617346af829b896e3aba135c3af07b62ebc1f788f6849f03cc73680f51d4e03c46e58eb11d5a1324034806501b60314061803d1a4201dc2e687410e961cc43f187d7049e19ec33e8eb5195619cc7548613037651cca3d8ea50c4e3aba127ceb10992019406d84e6825b39b40968dca848703146998d350a3e12244848fc2846b01941b48834823f00dc03981d700ca3ac406080bd1a6634d48168731278252140b5950f02f2047c7598e25021e01ac28586df0a3a333445e8eab07f6016c77c84a2845b17241fb41299b9604a474041f58e624f520cac0651d62036c27040659d620654759847b1b9603e4753846f1d5a11d47558df11d6a0b9c265846701ee39b40788dff012219f406d8d0b1c9a01940dc8734832b07d423394871d6a3ac426581f508ce036c06280c11a624fe428f8eab1d5e117423b8097005e007c6e58ffb01f203c48938e6d1d4e37fc726819505ce01940dc903e83eb3ac406d87711d5a03e407880f700d213242348ea71bfe39b47558091032a40dc0c38eb505ce42440d7c1b703723994726819129f5061e07c8ea700d23ac426480f11bfe06543a687e3030e4544757418781f23a9c07b8e6d01e237fc0488baf1d5234cc69a840b03ea3a940d7818683eb189c0ed93f70bba446a0d7c0411a3e03141708fdf0892184c732856d218d06563978187850e3a020aec47908e63aac0aacdf11d59050e804872f055a0ac4740917f1d4904f60c5806a825b05aca8781790a46559c712411f9cda372ca87817905ae3892067c4ad0c6e0f0c0678645069e18b2059c28f0c920e7c3e687cf0d1a21bc797408b8da2165c29f93a080f317fc3058c8b0cde08d201ac341076e1b2432a859b20ca1f3443487c921464ddc2749216805700ac0458a6e805700ac3228a7314b6193c3248a6b1fc629b2015ca5b0de600ac03c8a6901a229c401a8a2b140229cc08f8a6d114a273c50b86cd0786437201ac07914d2047c536859714e600ac50091fd10d221ac01a87c9139e04b41d5804b13d2))) (q (ReplayFast.packedGroup 6 0x2de0298ce700463db2048c04f006e39b40448e2500a63d1c6e58489111102266e580371cda05ac0b7817d1c9a3acc0e285270912136465a404f800205ac0278eab011239343c48dcb02de00947124089809e3aac04480910186372c05b8771006e39b46ff816b0181030e0b580010f1103060e28163004e019444940b7806e39b404891111c4a013c7558d0b0906121c759817d1b9502460278eab012238940b580010f12372c0be85231d6502460278eab02d6004c7b54089809e3aac0b580010f12013c7558013006e39b46e5828b00ba0224759888902fa3db47124089809e3aac14585c900ba372c0448dff091e097c75684c9112502260b580010f121dc464b828a809f37fc071816b0002013c233846908ee3ab46e58287011e0a24740801f1d4e0ad43978d090eaa3ad43d982e728ed013e6ff841d009e02242fa8dcb008600dc736806518a902260278dcb1d4e37fc0fa87510ff6200c41a872f21360ab41588e811d6a3a94108917f06020a94757861328f5013e6ff8091003e013c74080e301120a24753872f0eae1f5c84d8eb51a12505475640919bfe05ac000808f011312542468eb310923ab2032c4cb158a3ad2020c1331c4900de0208e4d02d605b471280371b960134000817500ca3aca020c0371b9605ac00080411c4a05ec759909d0036019624a808e808300dc6e5816b021e004c9d6403782f238940b58025802604ca001c01302690006000806501b6000c01b8e6d017a010475580251b96030c85a8262804b01047558eb101e237fc0008003006e39b405e91b90e9a1d640128c5d15d639349e98e64804b3ac40788dff00823aac8dc87530f0203e47538001000600dc73680bd0d661aa403280db018234cc69a8ea907de03141ed8089144e0774012824d1c9a05044fc4041806e02446e580411d66124407c8003000201940628c5d1c9a02dc043893a818b3a9c7368ea907de350a020c0c50122372c0008003006e39b405e8eb1275e1e0c3eb80df0082102468d8eac81bf3ac406280371cda000400180bd275e1df481b80910352372a05ec1bb03723aa462e8e4c808303c46ff80010d521ad405e8d331a6a010401f8e811c4a044c19640c5806e39b400180010d661aa40608d331a6a05ac0ba80251c99024601b8e6d00063ac406281191c9a024475980df032a3ab206fc50d19c5024601b8e6d023239340dc80730186018c0008eb101b634c475684c9023e03d475380910e6221c4752821b01be025c0498eaf1cca04748b440df800201cc01b8e6d1a623ab408f80f51d4e018c08c8e4d03723ac426480db0186024439888711d4a000c35a80df1d5225ac75a84af03b5037e03980371cda34c4756811f01ea3a9c75884c90186018c5d7874101bd046603980c300c600dc73680030002019475880db0182317408c947102d23aa41a9812d1c4a068c01c8d3100ee3ab43a084c9023e03d48b48ea7025f3abc04b8bae825b000400180c1023205a41a69462818700dc00180010d661aa40608d331a6a05ac012950e806f000c00086b30d5203046998d3501ee372c0968eab006e05ac01288890b16123c2af4037818a030c0608d3d1bfe03dc6e5806527821d0c81b803704d504b606280c3018234f46ff80f71b963ac467780c10186031469e8dff01ee372c05e90231d4e000c00086b30d5234cc69a816b004a39340b78e25046a0ad40978e8080070004758850b00063aac09681551b964d843a0874b1fd6401c3eb8ccd1d5a14c47268d131cca047413291971d5d055609680031d56142c00080c101e205546ff8ead0a6239340c3875117de344c68b8e64830f46e4758412d825a03dc73681551d5a147c2988eb302ea39320aac0031d5603c46ff80431d62142c66687e9206e06a2096c50b00063aac7588dcb025a3ab401e8512825b147c298888880073ac400184cb0992055475a40df9b96024603290148007142c0008eb10122000c759851f0a463ab472680b7025a372c7038f5d01bd04b605b8ead00ca036c07c80f71d4e39b40dc800b05ce061a05bc001016e03dc0f88e6c816f05ac0008dcb02de3894089872a800702440008537016e372c001817f111205f473683850fce389205bc53700021aa435a80bd00a202dc29a840917223ec205bc0f11bfe03e475380510a16000435486b500ca3ac405e8d331a6a0e1408c853125ba3ab404481891c4a00fc6968eaf0816380c196821b01420b4c4e44003812200046e580b7000639341c281191a2203ce02d8007802604da001c0b71cda01940018f5d0e8e4052001c0b71cda06e4285806501b650cc0d9837700060f3c1ec8006816f142c0008065018a03040618d3d1bfe4f043a09007016e393406fcd1315d6399205bc001070a04643ce81eb25a5024628580010d661aa435a80651d62031406180bd1a6634d475480f31bfe02dc73680f72046372c75382e501be3acc04881bf0382399472685311d5a04b49e087411fd64e247578213054504b60be8d0f1c4902466e580370122019406d8bbc81bf3aa405e80c5018602dc73690231d4e0b940798dff01ee372c01b809100ca036c29180df1c9902de754850b0002019406d81d7037602dc6e580f900a23a9c1f782e5025a3acc28f85231d5a393400581f182da3894009811303e104b605b8dcb01f23a9c1ed82e50376) (q (ReplayFast.packedGroup 6 0x3fac2238069012e00043fb82df01b2137475a865109c503160208dff1d6203b40088027035e001c757800b1d5a133403481d7012e031473281cf01e2137475a80a505ce0432078c09901da001c7578403099a01a404b800101b20b7c25040c580021e240c88eb100063894726810100e6001c75784cd00d203cc0788ca71d5203141f694271d4903ce9e193d70fd103c60038eaf00d2025c75a810917823a9a013ceab000e3abc0058ead099a000c71280371d6203b401284e11b96200481b9193004d02460058ead000e3abc00180911c49004624780108123142c291938901e63932008ceab000e3abc01b8eb1092a00946e5400b8a3e0192003c0e300163ab40088006801702447368eb1006e002c7328093036e03c426a809f00020b7c06c81d51d520bcc17582e51d6a3a9c31382c1082e0a92078c4c900d203b4643400b89aa000404f81cf01b20b7c2b68eb101e23aac23484c9012239b40768037270e39340dc8ff9001503ce7af936281233ac4048800709aa424a048c0f11d56001c01b80f30e824d846e58199012103ce28580f11d56001c7f58ccd0a3e3ab2048c0411bfe024400340f1896e038e0208dfe800f01046ff84b7000d037e75980030a0a3892052c2891d4d01060208eb10006389401f803701be3acc07980f1014a03e46e540a5808203cc02880a5090e04646d940a59d623ab4264804101be3acc07980f101c6000c712803f014a4f3c3ab40f188de03c475640f381be3acc0208eb101c6000c712803f006e3abc05287570fae03cc6e580f508de3ab47a782891be23a9c33e8eb481eb000c712803f1d623abc07180a50eae1f5c26384e081e711ec07c40df9d62038c0018e25007e00dc06f8c911b95037e02080031c4a00dc00088cf0f1239b40c880de81e3119c2058db301e2372c028917081e3119c9fc811f1d65037e72681b904ad03762828eaa816f03ac14c40b5806e4fbc1ed8dff03c612dc097877a80cb010420484851929014e64e8076809b00dc0e981c91c9a53dc73640419d5600f600185071c49009e8d08dfe804b4d842f78264802312249fc40078006389475585051d65000e00080b500223aac0208ead000639340878eb119fa372c03281291bfe131c04c8053201651947578f47026214c4208823d1305000e75880071b96000c0888e6500823ab40088eab006e34cc69a812926c2132c3a08eb5200e17ac2858d12800f000c012808d00823ab4015801109b2044c017801b004e00b46998d8d08ba2ab42b88f71009d000e0088eab016a3acc0018479000d000e09d90b31cca000c01e8007800e372a01ece6d00223aac05a8eb3006e01cc01e81a10e8e1e040ef87a11bfd000e01580011a6a163475880031b96019405b8dfe800701340c98002816f402ca669464800f0134003405b861e372a01ec03d290901060208dff00b603d4726405b800201046ff900b0c8602d475980111d5600dc2868eb1097602dc7328111232d010675880b51d660044755846b0992038c09484e11b96200c67e902d224a3932008ceb100b63ab405a8eb3006e132423780dd10061ffc39880411d5e12dc6ff93c11b9633f401281931c9a39b428681b90021037602d8ead016a3acc23784c901be03746e540df80b63ab405a8eb3004a064c68d8e6c81bb03a42704041816a3acc2378037205a1cc49c4850b0a1a01047268dcb22224f0473680f11bfd019601b80b51d6611ec9e0874b0fae1d1c3c08743206e037427084cb098e3ad47579197013e050c7328ea703be0194736405b81e6102402d812d1bfe3ac408e803708ce121c6e580e901bd04b62048485021e39340888e65037a03fc05a8eb3006e02240a38bef1eba1dfc3a381df1cda3d846e593c1023f11ec75840b59a6634d409a80b5025a047c755805b01e6097c089863f230250dc2d18e84823f3ac40968135023e372c09484c727f23aba05ac02b0002402c09a8d35016a1db42c493f9299a156409940b5826a120c05a80f2826b047c060cdcb1d5a3ac43b884c901d213840608802825b00ac2ac8024825300dca449360823f065c012411d9b1a04662fb825e822b12dc15484e081f34f0406e884e81eb043c009946480233fac80384450022051a078c0ed006e037e25b8f7f1d5d03066e58037172502de63e8ccc816b045408984091a6634d426c8846816343c44c340898a163252020c50d00820624726404fa34212f2020c50d2ace393201bceb101123ab4264804f006e39b40b580011a6634d4060804103e6030c05b8dcb0ee202c406f816b000200dc73680c1008207cc05b80b1016a1c741ec8d351a66013c06180891d5a0ab42c082d1059a3a9c9e281288083013c01b8e6d02d6071c0e2839101e2447c30786090026087c02040f1806e39b40e28e4d009e05ac69a8dcb111205bc2c78e2520a6533409940b78182022475684c9009e00dc736816b000234cc69a81e90186372c3b880e9016e037e82991171c4a006c02b816f09c23aac726880307fa058c816850b088902de69a8d33000205ac01b8e6d009e03040f480c31b9603a438e83d901123ab4264806905a2160474082c7059a02da061c7a51f6d030601b8e6d02d6000430140b79d4e3f047524091892a447a044c04f02d60224246911e8113013c01b8e6d02d600046e580891c4a024405b87671111) (ReplayFast.packedGroup 6 0x4541ac87170dde1afc352813f214a3e4c08f81170ede28145288a7f20764a0208fc13f14e9045e2da8a5e822b004c09f89ec8023004483b802a8023004438b86ef0d5204846bd813f12bd004608a8117023e004419f87170dde1afc3078607149229f42ca85f2823f1c5c8528a58822f045438b86ef0d5204846bd89f4822b045c08a87170dde1aa40908d7b0c16183c30389f113c627ac08ec4252901045e08a84eb0056004438b86ef0d5204846bd86bf027e429419f81250c16183c30385ad128612c403285950c2d045601581210e2e429408a8125127a07bcabe8717214a182c30786070512295451c8a4f07de0ebc07c41158e2e1bbc35481211af642944f240118056045c3058f93022a1c5c85289fd024a24d409f8011023a1bbc0f7811f0c0e280a08fc6bf25721dbc4fd82bd1385047609f8f931409045609081148233181c57d41179f26283208ac7170dde1aa46bd8f9313b9044e00989f080a7044c0158c050dc6262429b907700a645ba089c53b0c12293c52c92e314a5044685b89ee821b079410a410986560f1203cc07924090416456893b0bfe04144a280b523d9041649d89b712e626642ca834111b503e605a91ce81eb181c51f40f38c162912078c3c324e1025e38a8096816f06ec05b40798de201e2073c5ab0735013e361804e81c706f49e940c19222030206fc5590495037651f80c58c0e030e5248a470bee181483088511e5228ec6c7823f10a9030607687ac817b28fc5ad86050c0e17dc5228b5923e62d4a05ac5950c9e21a4435886d1036205c39c912d225611a433f40b38da2193c1de92c081630f0c05940478452165c1a0828f20d63e1c2df87bb0f6a011c3d3882b0f8e0aec15b861b0c3a323c07082f3099e06fc82040a5864e0ea404dcc110055025e38b833a8123254c0928a9c811f004c499408981a201de042802a80b7016c2a4917680cb0c444af84411279016e4a58547148d014e8738c05076e0bd2027c6c90d9e310a026c18b1ed5012e32482668083014407b808e807b02144f7403794ae110452340278d860c7c2eb401f8062007c129402581ce3f7c01d8b66802328243278a0480171c4c8524007876e0f42001c48525a100060008011007a121475540019d62001c75780011d56009c02d4001802210240448025004e372c75880e9000e00446f88eb50812000c7128039001639b401b800100823acc23d80770e961f5c84d8ea7039214c426c8d8d033e127ca4580b0808334c40084025804a3ac400880271b964b4451c847b1d6617fc2ae4025802201940718eb1000e3abc0088df11d6a133c02b825f004e372c0058e6d1a6a445c012804b08f6452c2c78eb2804f004401384870812002c736800100a2023c0c68e4d0112000c7128101000e3abc75884c7012e00dc6f8828705123ad47408ea705ce03bc33e8ffd177e07047528ea909b2413a013c007009d00460058e6d002207140008d331a6a03040c680c301c500960018e25006e00e4074805280233ab40058e6d0002393406080110a1a3acc0cc876680233ab40038eaf00221da465e91508023001c7578ead1c9a100c26680c1000638940808069012e00dc0a48d1326560ddc7328ea9050e3a040228011093a1fec39482031a823a92008c0010136335c0038d4121e1002e0038eaf0016131c758400b80163acc0eb80911d6a00940ae8dcb1d6201040088dfe804b024475a80251d5206ec0058eb3000e3abc04b80031c4a00040138dcb00720394a4280b50e8e0bac3c0804d002d009e0128ea9004e02f406282e5014902f60058eb303ae000c71280691d5a01046ff80bd01b903160128ea90376001c7578097006e321a048c09101c502d603180b48123002c75981d70122047c6e580111d6102460128ea905e606ec0058eb3000e3abc04b80031c4a02446e580630072039405acfbd2909024605a8eab004a3aa4179800b03ae000c05e8ead00d23ac40038eaf012e03b40488762817b121c68589f6816b002c06f402781d60292012c00b1d66001c75780031c4a00dc758804101da37fc0138dcb0072009423d94851d561d2c048c7d70229009e0058eb30006389406e84930512075c00580411bfe3ac40768eb30022009c75680010132335c75a80071d5e3a9c33e916b148a40b430593890a16364493440278002026466b8eb503aa001c75784d90122036480d82df05f23a94753909b0cfa201417788151d561984204848719750046759800308ce11d4237911f1d563ab4685819c8017001c75780970006389401b800b1d5a01a426684030022009c75880410ee203b42348dff035e3aac88f8289050e06447538e811c9a011408080b51d52329c75a82e70cfa2fcc0fe8fe70da611042878349040a42847c540b581da02d2048c0070002329c0ea901b21e1009e01b80031c4a03146e5803901ca01dc3a587d70e821d6480380071d5e002c75684cd00d2025c75880411bfe009c7268101037205143fb80f1039e07547328ea9077e069a013c027008237fc02b80991d6200440488a3900163ab40038eaf099a100c01b80031c4a03146e5803901ca01dc3a08feb088e1b3c3a587d700d214dc04b80011a6634d40e980f1036e02f40dd8e651d52045c7e58cd7071a3ad420685cf006607fc3908105020e204c9bd40f18132001c75784cd0806))))) (q (q (q (ReplayFast.packedGroup 6 0x291c0d98c03010a291c0d68013148a06fc52489e3144a28448f991f9000e104c52041bf948e06cc51f80131aaa27220d6c1b3147e291c06881b3148e06fc01589c9035a28ea0dfc07d10a6004c51f941d13c506ce30285a50bee16d451d41b1802606be4e689e727e229720d4c0d1140502562e98000801b3a0c04a800d1c09069eabc8276834317e40e98394832b034452e41898d9e0ae2091c07d050502ee364864f0b2a20744148f5b09f2175a05bc1bb05ca02dc3c080ba80fb1bac830807d180a1b9c36286c30c0230ea03ec6e70d86418403e818918c501f683081230dd614dc83086e3182601f443e4189a0c2048a098c1bb099603b41e3875d026101f60ac8f2d00f9061e35d826e830b2c641e18b028303050c11941658d3a1aeca10405b80b613420b1c05b190d058602d87f082bb016c5d7415580b60dba0a7c05b2161051e02d81b0828b016c847414380b61c920a0c05b0e4102ee02d80ba827f016c3fb413580b640ca098c05b20b504be02d8728825b016c425411f80da360208cc54f0055045e11490cc8143004c4f340959d0602841598e8680db140c662405f8d9a4702023c05b008d00261d4800906f1016e009806d00be418446a86eb11e6140c02d406d90a6004c44287c900d9024e2fb85b480db46c4447405f917e017c44a888f00da024c04a83a30f9e21bc97c88a70bfe22da054c1ad005501b6457860b116d017e01588b70022155c01188850022156c43a8125111e016e6b691b0805b04cc10f80b4803f0cd400f802b010a44bc319871b0d16088c1f78fb119ad007e0b5860b0c1a007c099802d00b605ac054858b1c6d00b608b85fd0c1a1814305833502d648544af831120e24434361854b0dca214c40d90b704420a2c1e291c709e2159c98a946a803f045c2fe8605066a1c6c0b58df91ac23d2c1f7806d096a05ac75f81d1005a0e241c2838d0516187c00f852b00bd00b60e88161005a006c8659174822f1834302833502d6045c1fc911f042e447c95341178c1a05ac88f80f70f124a9a08ac09d013e03240659444817b027c1ba40b5998a331c383409b926a04944ee40218b9240a2008c60b002600847c980110232026c0108f9300222bfc08a8717214a2bdc307811d15e9004630780210e2e42940088b050e2e42940088a39016a008404d8115078603e43038b1a802302d4096811500420044499802b0cc6045c4f740b5804227d2008c021022a004409f8717214a3e4c30780b5163e047c58c40b59f261c5c852813f0022045404d860f017a02d408f812d8042278a05ac1150c9e1c5c37786bf214a28e405a870a817b183c0b58021022a004438b813f214a3e4c3038b1b017a28fa08fc16b017b0504096409b8026047c05e8021022a004409f8717214a3e4c57e89330282026c096c4410a82059472e93a51c85047e009860f0042181c591812d13de2cac05e81150bce291205ec0210e2e42940098b1c80431c5c85280210c16295430580210c1e291429c81150042182c3078a4508823bcc38b860f027e42947e1409b8c1e2912010c1150022047c20e809b00420c4c896402180421c5c8528607149d008608a802123da21ac40b88110136193c08f867b0e2e1bbc35f813f214a183c30392d1147e52f4220825522561a4428b93b519563bd204dc60f0042047c20e811507ea1c5c852813f023e4b4404d81151f2602f4303896313722d7204dc12f0512026c38b90a5023e183c30391a7025e0a240988f9328fa0d641f39463033904c6a50802a825f1c5c8528f93023e181c30791a7030a0d64a3140218c1e00ac38b8011025e008417b8e36804304bc38b90a5027e047c968802100223e4c0988e37274a3bcc0c08e570282254451c41318e2e42947c981ef130504be08f83590e2e42947c98607025e07bc4c191a70512014409b94a128fa0672097c717214a4baa010c6071f262dc408a8f9316ea165408f841d0e2e16ec40c88070dde1afc8528b650c1e2d6c22085d904aa00845bd867b103e1fd409781150e2e42947c98b65088201cc08b847d0a8225a2097cf9316ea04bc110822905160c9c557412f9f2604545ba859500220d8459f411f9f26047c5068607022a047c0088717214a3e4c3078a03025e28e407c83af12522a9c212917c825f3e4c08f860f140627ec08e8114823f183c09f8717214a047c09781311bda410c8238ddf08f23bb2098c607067e00ac38b90a5147204543778a3f06b213ac49285c70ede2722097c11f1f261c5c09f86ef0d4a0454303833f06b2004435f90a5025e00042e881311472301c7c2413180221c5c09f90a51bda11843b59044825f193c3228845025237b451f913b12164524568412988c2118c018814e823f1c5c377867b022a181c19f80110d7e42941448281050e000412d812f023e193c32385d1025230f461285f318e104be008813f0e2e42947c9949b025e3d847188e371c6611ac51c850d1c3a063498b412f87de195c64241298c0e0cfc008835f022a1c5c85287bb0f7e1fcc0948a3f063228e2094c1150e2e19ec14080010ba6193c322828900e6429409492eb025b045c01541299e6a11fa08fc3d91c723b4c74a8f611e963edc4268e12822b00ac3058115027e2a0208ac6070229045e38b90a51f2607bc4c186ef0d4a04fc3b785b508660a2411741158cf6) (ReplayFast.packedGroup 6 0x348c6988d2a813f1734238847b08ee00546b384670d72505c3c88ff5206e1d04658816b013e365c6ce851f0ac5027e0b586bb0d721af4a79872f013e33246d3816f0ac6148c670409f82d61af435d94f30e02502c8c08df3197e149c0b78ca8813b00546ae40598d7a04ca012cd7d04f600546498d67013a1aec35c861108ce01644228d5d1a3a352c04f80251b0a184c182913680b31aec35c861108ce095400a826d1aba34743e8874b0fae016405982af1a96426c6c29517098a1382059c7d10e961f5c3a187870e823fac01d80151aba02e401d80151aba1a74380867d1b0a527ca8b91bb09b635e46ba8d5f004e057c2ce823080b31aec35c861108ce34743e8874b0fae00ec00a8d5d04d209b434e87010166259402c80b90cfa361426e951680b31a7438082ad00b1030e6558d6e8173451c05c84e281771aec38086bd249e46d426140b38d72031204ecc930bd2027204fc03b27021d2c3eb909a813b180403540799a4a34a2035c0b3004500a62ac802a802b01e40358029002a1c044739181281612ea035cd750052008c2388d7c80531c0c380806b00520a1416d402980d60274380869d013e18bc04c801900520c2435d86b90d7a094c6a58cb71a3a183430084a5056623b44628061118d01ee6178c5a80d701ac03d802b0df6083203dc0bb00d605ac2338015011a09fc1428c9300023474100803b00f61d047fa80c31ade51a466c818f2222047a061c2f925f502ee03581ef03ca1a641f4816b08ce0054350869f1ade01cc649827f050a0e4c0008d1d040200ec03d87411fea51a466c8fcb133d01ce24a8193023d01ae00a869b0d7a01ac039806f005901ce07d80c303e501ae03c827f0d7a04cc38186fb0d721c04035894b126601cc05a83090d761a7434c86fb0d7a44348f5925128d60cac89a92550c8a12c419c859080e71ae400a8561131a3602035c0730d7a04cc75f801503a6341c38186fb0e02324c05d817900d602d2061c6990d42071c0e28395005901e61448c92802b01e400a815901861af407940c38a46005600a80790d321a841cb401580f209c400a40bb81ba336203cc27f002a18040118289005a05ac03c8d7c805b1aec38186fb0d721c0435e802c80f30a142e68c93000234740748471196235d43a085e31fea448c6c240158176031c13f8015018601e401540c58cde219c6c240c38d3a1a6435086b90e020be499b82fb07262dfc4338d9280f31ae435d80bb050a031c03c86110a9a15e406280c2802b1ae435d80bb050a031c03c827f0c221bec00a802b258607240628f3c802b1a7434c86a10e020be400a40c78d721aec05d8289050a184428586bd018e3474649803b01c603ce099811e81c7123c24480e2818f1ae435d80bb06660c9c190828904fe0a1430886a10e024aa42a9810d1a92555c06340e39aea35f42898d7281bb324c0b98d06818b0ca418d913e81871bec79e859081830a5c54340bb85121c04649860d1afa008c23d847708e236046b98d751c92502c25f4015a66e0e4c00a40b39afa11c46ba40798e061c0416d895880bf1b2c1e18f82804707540118a408097004c0374023949202cc02f804b0046030c0098a970c1603145228a3f00f22c2c294808a816728440628a3f039e16543648a45010621a4a8184fd07e9017e061860b016628441e1833f00961b24522864f0106017c434886b0f6e1f2441687c32432415c647838106fa0dfc02281030406096c0de80e329661ddc2cd90fb025e101ca8140b3836600ac4fd8a3b01864d6c327867b06b2173425481330622031471c837b0cdd022e2ca864f20ca20343ef920d10d621b407580bb102e1e6489587d72829012e04581cf148a012c06180dd229208a419e8341165a1b640b3408b8026278a025c04b018a28fc2ca80130d92030c0e78a450c9e48bc5858185160606fc8328347147221a427590a28097030c05980f28047004c4f1808b018603cc321804b15a2008c5e6830d283a14b43ed883b07c60f7434182f309960302025c6430046012c5608637179643bc1a08b8080971bdc061870500963374522404b8c86272429686490c6e290a011c6430096030c011870501ea38044f740f58e0a042406185ff009618fc51f8e0116aa2b349178c18809706cc025808b8c7e28fa025c04b0212008c0458af501ea4bdc55240f58212030c07a85ff16a5022e321808a81eb030c08480110e0a1bf407a8c8b064e3d2c87a81c71f62195c1eb8221209e0c0c169828b0ca6447a045c04b068e1c1437e81d503a2022c07a41d58bfe030a0e8c347183e02c4565404b809606ca0e7c60b0185012e02580f58212008c0628a3f16322d6c19f90ef0c862b42025c0c301ea04240e7802307b2030c2ff8b53162e1b3419f90ef009615ec56541cf8c920f6438286fd0d92073c1d783f106121a0441c8f290e15073e364804a835b03bc14841098c86030c36c80230dee06fc08488c300de430c0154109835a030c2ff81bf17fa181c51f8109036644cc01187050dfa073c87a822913de2c0c9d0882d2719073e0618607147e17fc011810918322e6497b8b16837f046400841b381e6030a0d6c0c301ea008c0848b19184a2e7c97b8ad08213030c3828e008187004c4f18a47035a00ac0618a3f149203449f8807d10a627245218643044e042452241ad8056)) (q (ReplayFast.packedGroup 6 0x4c1d6809501ea08a400486f30176271c4ed89c513aa275c3248006812b004c1d680d100fa214c40d85b7012a440c2dd89ef0b261bc405c80f9035e12b400ed4ab0b6a18d436e801d0436180405a409581ea004c1d680d100fa214c41685b7083a16e407c89ef13ce1bcc05d809481f33ddc0d740f58026034403e88530f6e206c85b85bd0b821a4c20e835d13de3ddc00440d9802627d204fd41d0225022e57c8019811600ac0f784fb002607b40f3807d10a61edc0ac86df04e610e426c80f5072a4c2c19e826d292e03649a9844f003204841af809e81eb15c41d7916f14cd022e01581ef01a2022a079c643014103c603e809080ff447c03f8429098503a66f684970045017602e91a70c860f02071c55b1266155c886810522690376886809b12be48bca354015802a3a2a010c0150041031e00a83ea818b005409540c3802a5352060c015139502ee00a8d9881730054a6740b5802a32b2059c01525fd028600a8f6480c304944ef4047808e15d2013c59b00fa216439c8377204e191ca5b80610406009c07780a081632b7c57391f315d102861488772813f01f44288f291722234c468915711ad0276092868f22cd024603c8091013a0d2c004409d80f217dc93280230a8a1b944288f29012202745038a8b14fe03040788a1c813b004c04880790bee008c2a2809d07c22834542859b22e627d204ec9f1150e2824ab58a80812b27c44fa89c113be0a3c9f340918c0a01e2045c017140501e60ca80d100f200ac2b8897880f306a40688a7d1ef22862039c6150045017e9ad802a805b0c343ee400980be2994016802b26b627fc53380091f1a002453383bd005600b42ad80a110d221ac43787b70f861f847c28bc507be048409d81d7033901be02f8a64805b00b449f406d884a008a02fc00914ce110c50a402d8026279c0168919121e2852016ca65005a183c011402d805a004c4f38a651232152c37488531012017c0928f9d0d2a142421285f714b9017e52f802d14ca2464009854b13ce04948b38f9b04421a5439d841d084a2974302863f2926298c2288a60805b00ac456802d1496150423385ff1f86046c52f402d8056153c525860b0c0e17fc5318a5d14be04745334009801228a2012c0f901150026015802d00da00240128a6500fa2144794925714cd00b6016805f004a06c4532406d80120214530405f804a2994533916f075e320402f80150c721bc47b2802a80bf00945328a6722de0ebc036805f188901b6004802514ca299c8b783af00fa21447949257188e017e38e8928804b00ac050800900224d6c49f80130266153c0928cc7113201ba004c009004a2992004c05f032a0024015405f832a299c360805f002627344f389ff067e46ac3e5886b142a02c49f480f1051a19149c28a6080bf00945328195005b18145314025804a0044015854f14950096008802b0ab6299c05089ff127e4a8c19f87b50f82017c50a401786ee0344516942306ee034453e4015804a01b467e8025005a023400a8537002e1a6435c869f091a18041408d851aea14d404a8bac80db01b400a402d805a35f2035ccbd093500b6011801508de11d46ba802d1ae500566c08073002e009400a86fb0e0212543458017004a1a6435c806a80e70094380848b1a624fe425d406b8502059200bc017005500b601286bb2819005e00b8023002a35746be80ef005a009435d86b90c220a0414385cd0bc6000468e8d7505c6053410084c908de11a465b812d1b0235cc88f88cf0322341c0dc8cd8802f00546ae8645004a1c0c37d86b90e021af424684950b2253f407b8073002e352c0358133050e02d468e82d5055e0242035c0251b021a6434f88552a3a10e467e811e805b0094016849500d6521c6ba406b802a00940168495004635746be80ef0cf61aec3808069099211a46b988cf00a210dc683840b09ca12fc3ff8ca702ba35ba016cd7d1b0201ac0168d7480d700946f8848d1ae6016623a8022805b11bc016402580b21834012405980f20164011806b08e611ec6d1407980b2008c0358025002a1bec380868b1be2366a035c0590046009400a86fb0e021a2c650846f08ea326c6f88c9880b3324c00a86bb00d601e404e8d691b3a502c2048d0b197e544c91c8ce919960164695409d804a005437d87010a3e526c345407980d6008c23b8025002a1bec380868b290e36c202cc2b502b500b63068022804b016400a8c9300f2008c04e80250d321a841458601013e35f433e8d8519560e4c016409f802a359c01187030df605ac67a809f07e235f433e8cab1b09027e110809f01661ae451a86bb245a28b2059c6bb0d721af45418b11244e2f8a04fc7411fea347c186830b013e35f4000867d1b0a00ac9c581e71956005c6b78d4b040e112c1d88292813f0c343a487b31afa341c33e87750186361202cc6b90d7a27c400a8c931ace01e4011809d004a1aec14582210c020004171805902d633d43a087491fea1ecc18b82ad013e31cc54180bb0b2a07fc08b8fd4813f412c12e81231f32082202cc6bd13e21aec38186fb0e02016405a8039165255dc04f9251024a26b204fc125137901e66498d7d08ce0274012847708e201e469c8d3b2816325c6f88caf1a2a35141738fdc80f311c423b80791ae6325c6ba4079813a11ec23b84670d761ae4308809f00f2) (q (ReplayFast.packedGroup 6 0x20a40358023007a001437a86050bee190400d8009069601e40138a5914a2294c01a8a12804f1514275802715160b0c54740278cde00ac00b82ad0052145453f91d50c924a3c93c8f01061207840134079946e28c492b8a328033006403c8007145a42148b74079800e29f2013c58f1ce1006605280178056002400c8027002d006600b803d0032005c3028079143a4acc50f40798032418442987b7002e181403590570c1217dc011854509fe0024014857107c229fc28a8a52805341844288f29150244f454340278b4a18140494019802e00f400b8605151e0064511801701fa01f4429882d0f6e01ac1a0905709fe17dc0148a8529ba2a2a00cca37004e23c400c8abe804f01f442e87e110b21ce43f988530f921edc00b806b0682415c05d80b9024a049c30485f700461514013850709fe00a41f192850d0603b4265814f02c601a423e402995ca1a245744027802e01f442987b700d641ac31f85f720ae049c42e87e101720d043e48605000e184c2d28029019a217c6478027074900661bb807d10b2217439c87e1250a1a0c1f1925905e604c200bc02b002e01ac0038a7d23ee286200bc01900ee001c0908a7d1f222744429882d002e01ec5168085143229dc147926f256601e453a407b800e01ac00c8a7d13a2001c7448a1880f317f453c4017800e280c03c801700a702342ac957c803300ac03b8545004601ec0039581002e0064501808d0a6e004c57c81a70306014a00cc0770a76001c00c8a4e80f7151401180770112023429b80070dc601ec00c81a28113151401180772b02005c2a280230a76001c5279353140501de035800714fa250c360890f143101ae009800713d6004c2fb860500d616942da89e680d7004c4f780d90c0a4acc4f8403d8c120242014c5a500fa21640048739166a4a1200ec0eb016d006e050802a800f001c068807d10a6206c00e809e800f006c0689227044a08ac03e8853103600740118b6f001200a43e487b706ee001c156803d20ae00ac2b88a5300d629fc138800100ce098405f87911aa6040c0a1406b8036034403e88510b2a062201eca1d005300742db800909520dea00ec029000e190c3068009007a045421d84ad003a13dc9f9403d80120344014803d011a16dc00d8359000e022c0b58467055a014c01585250ab2037c09b91c506a212dc9804029807a01dc068803d0052026400380ab00d602b432182370112115c0194089811a05440cd819f0ab2070c0fc8f43048e35aa03bd581005501ae014803d08ce006c068807d10a602349a9805300d6107421684b71b5e00ac11585591bba3bf43a78c5480d700f40689353000e037c015402980d600f406885b70116023401e816b08ce001c156805300520d42035c03d01a2001c3218237011a00ac2928559097e54f405e403d807a1834068807d10a61edc00d835f0d26415c003881b0b7610743b68a2301a201f442980070c8628542568a1d044e287a01ec0070c86183401590bf0a4a006c1ac80d100fa21447948853226a47ac8f982270d82257c83886f108ae031c07984e91272489c1ad82370e6613dc1c78a14803b0a7c831401b8026034403e8853003627bc0038643003a27c411389f4803b004c00d89ef01a201f4429800706560f14015401b800e006c05480088037004c443801313e200740688007046e01f44288f29007a01ac00d89e709ee031c4ef89f523e6455c588406b807a190c01980ad2a6e279a01ec4a913cd007600980d100ee0344003801300fa216400e89f10752190c39e89f4803b0ea4321832705b2004c38d8dad003e0f2c0479505243e1914629933313dd001e00380d1003a00f4015808513a900f6009801d000e034403e88530056507401e401d80560074003833501a201f41e28852803b01ac068807d10a61edc40d8013003a02248818507153502260358007003a2bb436088c91196004c4f880d100fa216441488530f921edc42883d915ce2af454d906b008a089431b808904aa245c1368271019a2b842c986b30d4a057c2ec93730c8a197c08384050b42050409787ab0f3e0c5414a916f1d760ebc0d0408986ee000405f8d53191e009e0d283af17da35dc004401d80d6022400e8ae9012a2aea00ec06b01a201f442c87390112009c00e867f10a6206c7ff8601013f44140114027800e01ac068807d10a6206c1ec85cd1eb6009c058401d8112027c068806b00fa214c3db881b01f2415c00e8095813e034403e88530f6e41ac115806b20ae02243e4881b10a20ddc3608095256603d405840f98112001c068806b00fa214c416881b07b22afc55d90b729d2513c94740f584e2000405f8d53191e040c0a340898112001a04fc00701a2004c0358a9f23e62a641388001152a027c03bc07713dd027e068807d10b21ce4429882d06ee0f6493c94e9035a4a3a035c00701a201f4429882d103600aca0e80f5013e004c04289ef0222440c324864b0c8e2c9c13880011612448c9c1879107fe01aa04fc0d100fa027c42940f581a201f4429941d0226001c00980d100fa216439c86810cfe03bc429941d005620b440d83d9010a27bc088938d27c902ee1da83df036e0e8205cc30b076502562cc840126e5007657485072205001e0158013075a034403e8853103616dc00486f30176001c2568f77083a16ec2c9801c800f) (ReplayFast.packedGroup 6 0x3bfc76184310ba649ca020c0051de23bf40138ddb002a181c14082871d22006c77484b71dee00740698403000208048d382891d9e01446bf801306ee010473c804302d21b5c05a9435086d010e07580011caa2cec0dc830700b63bfa020c001040201a40c681931caa2cec71a8101060e01140a18eff0f221a1a00ec0071dfa009c6ed801500820ddc00e818d201a2cea00ec00700820ddc2668efd004e376c1448ecf00020b8c0118e7901d6007472a8b3b0a1a42341ea81cd1ccd007600384cd00d2008c338801d1dc101060038efd004e376c1448ecf00020b8c00a84f90f2a337c7ae803d1dc2010473c80eb0a0206d41e94041804606340c98e551c6a14340a4403d88060b8c01e80eb1cf206340c98e5502aa38d201ecfcf19be13342808161037639540c68e78805b001477e80271bb6182c1448f1b1c1e3b3c1438e91009e0a0400082e3040205349f1918b0d0e00f477f866f0c2636d418083071d863b8421a83bb0f35005600980231266005409991cb1c690056002802d002a4ec2016c007000a005477e81f7261e1c5445686ef0daa118c77880270036376c0208ee8802b00ac00a8e350046004c01680050c0e038a016c005005622b400a8e350046004c2fe80651f8e3bc200ac005002635fc01686ed0086181c2ff8db3097a12ec31b801517f1010e0098d7f1de201a40168ee900e6447c7b0807f26be0a1c1448e0f050239e472a80db1d22013c7678043000206e4171814d007a029a016cbf529e6001437685c30165008e0268e7900f201f40119351005a162c023407d800a01f4456802a80fb013473c80231bb6444471a817d1dfa013473c807902d6162c2af404d80f2004c0118ddb02d605fc0bc95471dfa38d402680730a4e04f406a920108b9011e00380130046376c0b581f7026639e40bc8e348047004c03e8023008e38d40b58132804700140418119000a183c002801302d601fc71a81cb1cce040c88f93ab1c1e0ddc305803f23d644d42ff8281050e09644af80011d223bc401181472419020e009807d1cf205ac77e817502f6395471a807f821e4eb203ec00500fa0ddc0b5860f284a447c14082891d22383c00080af1d9d01f600280f702d601f4456860f262e4d7c72a8e3502e2162c77e407d800e05ac0e481fa8007000c71880251c6901ee36486cb14a101e6307800480ef181c0024007805600142d6800680df36ec0148e3280d74b4476e80251dc1014e2ff80048097182c002402d9caa3bf40bb81751bb63d8473c40078c0e001a008cdbb005a38ca003c0110a9e183c2ff8013000e04cc0258e311c6a00dc0128e3304b236ea025c0130266001c2ff860f0022153c9688e331c6a00a46dd82890272233c1fc807e800f004c00381ef00fa182c009800703de01f4025809b23d6014c02ac3c300c1014e009800703de01f42ff895f00a644d48f584b10d921c34434886b1036205c86d8607221a165489680372255001e00980050bfe00442a785ad12be47ac025809b00c201541e18933000e531c041886b0f8642ec4f24055800a16b4025871d1e96004c2ff860701b9012e00985ad217a00442a785ff0c16021402584b100a9014e00981210c1e014c03e406180c224da02ac66f1b0d013e7078ecf056a3a42023ce5502da39e2011c43d004500f621f8022806f11a4011403588de008a016c46d004500a62388022804f11cc011402588ee008a00fc4790045006e2358022803311ec01140178882008a004c5730011001e009801e800b00ac03780290de60064079802d00d60014003803d0036005c01a80cf076e009c0128088804f01bc00d80170052006401580350de603cc01e802706823f8ca0d8645051a41ea00dc005006a0064014802d00d6001c015806f0de603cc01e83b70c860cdc3658571003500b6015806f0032190c03d80c48033009c009802b00de0014003808b095215cc00c806b0c7603141d6860d064a0cd42fe837b264a528400b807d011900660138005000e022c114802900de00ac01b8017006a033c00c8085005a00f201bc0290c92001400385970116009c03b80470069009e0098026800b181403585f7005601bc31f85b70cf6022402a816b0c1201e40d580170cde166c01b85710476013c2ea8825102e20b441e926321f61a041468499061212fc25d85c91d3e02446f78fb72b220012048c03b26aa0abc101878a806f01bc0158571006e022203cc6450cb601e202ac6090cf600ac0378013026601f402a85c30b6a01e433785710ac62624722405580aa01e4105408f80460904085919915450236114929b06c5001e0038a7a8117001c4ec4037800e00da044c007150501f6003921480f7001c14e4079800e219a03bc007116501ae0038a8c807b001c51a4035800e2882014c0071521009e00389f28037001c52b4019800e282a00bca89000f005c0138609004600642a580f110b220a442988090f6e18142fb82ad00d6001c092809d00120d2c1af83430d2a0d142848049083e08c43c28141028a22ec455948d1145006600b80270c1203c44288f29000a1bd430285f70c820064035801b127e0d2c4a68945128e01e401a8936804f01dc00cc01700261b8c00c86410c120914002803d0c0a1bd4a2480270dbe1614107871f049214f40c382ec804f005c00c860901e2214479488590e72)))) (q (q (ReplayFast.packedGroup 5 0xea00dc01b1e1a3c4c01b8f06803701a4785801b1e0901a602c80351e05018e03b9452800f001ca99405f800e023a002c05f0009015e0718004809f001c430404d812e0012024c2390009011e0038d0080874ecc0024041a762001201ec8ad000900ee85280048067001c1d6402f8aae0012016c55b0009009e38a800480471b640024021800e289a00fc00713c1007600383ce802b001c0f9400f800e07da005c0050c1e0014005805f0029002e00e8287000a007c007801d002a002c2aa8d7f00261bb42ff860708c601cc01094352471007e142801c801f001c2628ecf001e2244770400f804e007c00082e300ce002c00a8023005a04fc09a8741001e39540c8818b031e376c71a8c771cf100b60058015038206ec72a818f1cf1009e005801504a203ac0cc8e78803f09ec00ec0050c16001400f8ef71d2200741008015001615542ff8fc31de2009c0c8819703320a2472a8e351cf23b3c0dc8045020203ac1718c2a804f00140038015001615542ff8fc3003e3a4400e820104aa156c6ed828b0076009c73c80fb281d009e6ed8ef71de2100c266802301ca01d43a08ff50fc61a1c24e8eff0c26137431e401f800a0054005855511ce3bc4748801d04020954029801f1d9e0a2c0c881991caa39e40dc80eb00b63bfc33794030f1e184c7708e611d85007e0028007002a002c2aa88e71de2008c1448ddb00e612dc70780a319ca0ab43a0844d1fea1a1c77f401d80020a040028e910016008c6ed80630dda09fc2ff86071d9e09449aa87410e861f8c81b801d1de201cc8d394530e5e383c04c8057096e12e40198ef707f6103c266849d003e08744228430803f184c13682ab226e10c200ec005002a002c2aa8d7f2086239c09480c31dfe3bdc136821907060b9c69f8e5503823b82005c0050bfe3bf400e800b1bb6007c77484d918a1002e003801d050200041438e91007a0ddc005846308c20354448802f02d22cea005c005003a36cc00a91b700161bf404380810c0e00b45d480411dd23bfc0138629022a150c0a980e6807b001400e80150c16021c040802d00823bfc02192d11dd2181c01e80268087001401680411dfe0bc48c587951eba010c06a80cb0402019c6d98ef7002a181c8db825f0dfa3ba41ff8049004e06047c780ff0a85010e00a802308c6525c2858157036a052c72a404189b619da01ec0151b6600f462b8460807b0014a5391b6805b00146d980150192034c06b846308be314430391b7082a3ba437e8f8f0cde3bfc013c06d03b1007677e80151de2009c00d8ddb1dd20a24767802d05020a1c25b80011d223bdc00e804109f200f4770830705fe) (q (ReplayFast.packedGroup 4 0x64729400da23e004c422827904fa0034169946a8033447c76f8e0d1f6200fc0278e7702da06e4229401592be019400b85d302da4af4010400f8012004c002802d026600f40178e2f1c3a195c7d88463009e38cc71081b9001e447c1438289050237cc0258e231c5600040708c850402016c71c400f802600140168133001238bc01e802f0cae118c0054009802600140168133007a00bc0048e1d001e36ec0018013000a00b40048133005e3874007800b80de002a007d11f1be60a1c14482811c4638aca918000801347ac02a809a800b0014020802a800f014402183c0800b00ac004800f02d601e4029800b003203dc0c6819305120a1c1408001000a3b447498e571c6e03bc100801508c6142c01e8d4d000e3b8a00ace570016014c02583871de63214a8b84c91dc624148b28ec4800b014c03c800b00320a040008067050e003c0c9818d0102001403b8059006a00ac01e84631dce394c7198e8f234e04040228201002a115470183fb1dde04bc26387fb09350016002800e803300646ee802500523bac6288ef28033016400c80351baa31446eb400f801e00f401540158062117c00d400f801e005401394fc802b014c03c84630092006c023827500ee004c00a8d3d01f603dc14580e900ba4f2200dc06300ee007400d805f009a) (ReplayFast.packedGroup 3 0xbc01e823b001e01dc009802d0266008c22c80079c62469c003800a801f004c002802d026601dc017806d221a004488f8289050e0a04000800d80120ddc7158df3015e388a004c005001200b40154009801252a400240098056014c004803d000a00b4017800d04b2118c32b806b1ba50036002802d0026003c004803d005e003400a801900ca375c76f80391f62013c8ca8e768033004c002802d02663cac0388fb1009d0056006800f0012001401e802d005e004c7298e4f00ca3ec40278f2a801b00140168013001e026c4af91eb001200f4017800d0002006400a85d31c9e396432b804b19090066002802d005e))) (q (ReplayFast.packedGroup 2 0xa1c1408001001a51ac25885ae801344b42ca88191036201c41d85d5250a005c0104007801200ac0088005005a004c8f58133007a008c22c807700a600bc321823b001e001a008c02b00ee014c01e8005005a00bc00986430476003c008910d12be44d402b80610b6204941db801e802300ac0048053000a) (q (ReplayFast.packedGroup 1 0xb401e805300ee001c0048133000236ec001800a801347aca3584b1221a257c89a807b00da0022000c013000a00ac0168133000e014c017911f0512) (ReplayFast.packedGroup 0 0x2580070056009c0298013000219bc01980c08003004c002802b005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36495 : (runProg 6 (evenMask 217) (s36495,get4 s36495 0) p36495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s36495 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4959 u14 14) u48 48) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),Z5677,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6972 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4056 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5048 u14 14) u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1844 u52 52),(R Z5871 u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7491 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4490,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5327 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6292,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3204 126),(R (R Z7765 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4837 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1365 u28 28),(R Z5509 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u111 Z2450 111) u127 127),(R (R Z6554 u28 28) u92 92),(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R (R Z4977 u14 14) u78 78) u93 93),Z864,Z864⟩,⟨Z1715,Z5702,Z1715,Z1715⟩,⟨Z2751,(R (R Z7072 u28 28) u92 92),Z2751,Z2751⟩⟩,⟨⟨Z247,(R (R Z4100 u14 14) u78 78),Z247,Z247⟩,⟨Z1062,(R Z5208 u93 93),Z1062,Z1062⟩,⟨(R Z1897 u45 45),(R Z6010 u104 104),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2953 121),(R Z7557 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R (R Z4670 u48 48) u127 127),Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z5395 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u111 Z2221 111),Z6368,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3317⟩,⟨⟨(R Z597 u92 92),(R Z4885 u48 48),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5556 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2525 57),Z6632,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R (R Z4997 u14 14) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1773,(R Z5815 u127 127),Z1773,Z1773⟩,⟨(R u126 Z2816 126),Z7144,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4120 u14 14) u78 78) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,Z5235,Z1105,Z1105⟩,⟨(R (R u102 Z1975 102) u110 110),Z6100,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3019 57),(R (R Z7645 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z503,(R (R (R Z4744 u14 14) u48 48) u78 78),Z503,Z503⟩,⟨(R u57 Z1242 57),Z5431,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2251,(R Z6432 u104 104),Z2251,Z2251⟩,Z3351⟩,⟨⟨(R u7 Z722 7),(R (R Z4921 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1565,(R (R Z5583 u93 93) u127 127),Z1565,Z1565⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6760,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R Z941 u20 20),(R (R (R Z5032 u14 14) u45 45) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1815,(R Z5844 u48 48),Z1815,Z1815⟩,⟨Z2848,Z7294,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5304,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6206,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z3069 u127 127),(R (R (R Z7736 u28 28) u92 92) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z540,Z4804,Z540,Z540⟩,⟨(R (R Z1312 u28 28) u58 58),Z5478,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2291 u106 106),Z6500,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3388⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4939 u14 14) u78 78),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5637 u48 48) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2644 116),Z6848,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z825 1),(R (R Z4963 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),(R Z5684 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6988,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z185,(R (R Z4061 u14 14) u78 78),Z185,Z185⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5052 u14 14) u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1852 116),Z5972,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2922 116),Z7513,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4500,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5339 u93 93) u127 127),Z1182,Z1182⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z6312 u28 28) u92 92),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3229,Z7775,Z3229,Z3229⟩⟩,⟨⟨Z574,Z4847,Z574,Z574⟩,⟨Z1384,(R Z5515 u93 93),Z1384,Z1384⟩,⟨(R u111 Z2486 111),Z6572,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R (R (R Z4983 u14 14) u45 45) u78 78),Z882,Z882⟩,⟨(R u42 Z1732 42),(R Z5706 u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2766,(R (R Z7108 u28 28) u92 92),Z2766,Z2766⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4104 u14 14) u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1074 u93 93),Z5217,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1902 102),Z6034,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2957 121),(R (R Z7588 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4712,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1220 84),Z5415,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u111 Z2226 111),(R Z6382 u104 104),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3321⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4889,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u126 Z1541 126),(R (R Z5563 u45 45) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6640,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3839,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5001 u14 14) u78 78) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1790,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1790,Z1790⟩,⟨Z2827,Z7189,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z325 71),Z4241,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R Z5251 u48 48),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6142,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7659,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z517,(R (R Z4748 u14 14) u78 78),Z517,Z517⟩,⟨(R u57 Z1250 57),Z5437,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2258 42),Z6452,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3357⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4925 u14 14) u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1584,Z5593,Z1584,Z1584⟩,⟨(R u116 Z2602 116),Z6802,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R (R (R Z5036 u14 14) u48 48) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,(R (R Z5851 u48 48) u127 127),Z1819,Z1819⟩,⟨Z2855,(R (R Z7358 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5309 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6218,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z7743 u28 28) u92 92) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z545,(R Z4812 u127 127),Z545,Z545⟩,⟨Z1322,(R Z5484 u45 45),Z1322,Z1322⟩,⟨(R u111 Z2332 111),Z6518,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3424⟩,⟨⟨Z794,(R (R (R Z4945 u14 14) u48 48) u78 78),Z794,Z794⟩,⟨Z1640,Z5643,Z1640,Z1640⟩,⟨(R u116 Z2649 116),Z6855,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4967 u14 14) u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5691 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2713 116),(R (R Z6997 u28 28) u92 92),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4068 u14 14) u78 78) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R (R (R Z5056 u14 14) u78 78) u127 127),Z1038,Z1038⟩,⟨Z1859,Z5988,Z1859,Z1859⟩,⟨(R u57 Z2945 57),(R (R (R Z7526 u28 28) u92 92) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4511 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,Z5347,Z1202,Z1202⟩,⟨(R Z2210 u47 47),Z6328,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7783,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4871,Z581,Z581⟩,⟨(R Z1388 u92 92),(R Z5519 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6588,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R (R Z4987 u14 14) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1750 102),(R Z5797 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2771,(R (R Z7129 u28 28) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4112 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R Z5222 u93 93),Z1079,Z1079⟩,⟨Z1911,Z6052,Z1911,Z1911⟩,⟨(R u121 Z2961 121),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4734 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1224,(R (R Z5423 u45 45) u93 93),Z1224,Z1224⟩,⟨(R u111 Z2233 111),Z6408,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3326⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4894,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1554,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2550 121),(R Z6674 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R (R Z5024 u14 14) u78 78),Z910,Z910⟩,⟨Z1794,(R Z5829 u45 45),Z1794,Z1794⟩,⟨Z2832,(R (R Z7249 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z329 71),(R Z4260 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,(R Z5257 u127 127),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z6180,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R (R Z7693 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z522,Z4778,Z522,Z522⟩,⟨(R u121 Z1271 121),Z5441,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,Z6464,Z2275,Z2275⟩,Z3375⟩,⟨⟨(R u71 Z748 71),(R (R Z4931 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5620,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2626,Z6835,Z2626,Z2626⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R (R (R Z5040 u14 14) u48 48) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,(R Z5859 u127 127),Z1825,Z1825⟩,⟨(R Z2873 u127 127),(R (R Z7434 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4417 u93 93) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5313 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z6240,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z550,(R Z4824 u93 93),Z550,Z550⟩,⟨(R Z1338 u92 92),(R (R Z5493 u48 48) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u111 Z2428 111),(R (R Z6536 u28 28) u92 92),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3437⟩,⟨⟨Z804,(R (R Z4949 u14 14) u78 78),Z804,Z804⟩,⟨(R Z1654 u92 92),(R Z5649 u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2665,(R Z6874 u104 104),Z2665,Z2665⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4973 u14 14) u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),Z5698,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7018,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4092 u14 14) u45 45) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5203,Z1049,Z1049⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z7538,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4646 u45 45) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5362 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u111 Z2216 111),Z6356,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u126 Z3304 126),Z7799,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z590,(R Z4875 u127 127),Z590,Z590⟩,⟨(R Z1392 u92 92),(R Z5527 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2515 57),Z6604,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R Z4993 u14 14) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z5809,Z1765,Z1765⟩,⟨(R u126 Z2807 126),(R (R Z7136 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4116 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5230 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1969 102),(R (R Z6064 u28 28) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7604,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4738 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1228,(R Z5427 u93 93),Z1228,Z1228⟩,⟨(R u42 Z2244 42),Z6418,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3335⟩,⟨⟨(R u7 Z710 7),Z4899,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,(R Z5578 u93 93),Z1558,Z1558⟩,⟨Z2570,Z6727,Z2570,Z2570⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,(R (R (R Z5028 u14 14) u78 78) u127 127),Z932,Z932⟩,⟨Z1805,(R (R Z5837 u45 45) u127 127),Z1805,Z1805⟩,⟨Z2838,(R (R Z7256 u28 28) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z333 71),(R Z4314 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R Z5296 u48 48),Z1126,Z1126⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z6194 u28 28) u92 92),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z3048 121),Z7714,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z529,Z4796,Z529,Z529⟩,⟨Z1288,Z5452,Z1288,Z1288⟩,⟨Z2286,Z6480,Z2286,Z2286⟩,Z3382⟩,⟨⟨Z764,(R (R Z4935 u14 14) u78 78),Z764,Z764⟩,⟨Z1606,(R Z5624 u127 127),Z1606,Z1606⟩,⟨(R Z2637 u52 52),(R (R Z6842 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3614⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3997,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R (R Z5044 u14 14) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,Z5866,Z1833,Z1833⟩,⟨(R Z2877 u127 127),(R (R (R Z7448 u28 28) u92 92) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4441 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5319 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R (R Z6256 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3199 126),(R (R Z7755 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z557,Z4832,Z557,Z557⟩,⟨Z1355,(R Z5502 u127 127),Z1355,Z1355⟩,⟨(R u111 Z2434 111),(R (R Z6546 u28 28) u92 92),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3446⟩,⟨⟨(R Z808 u78 78),(R (R Z4953 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1658 u92 92),(R Z5673 u48 48),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u116 Z2697 116),(R (R Z6949 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z4960 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2704 116),Z6978,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z182,(R (R Z4058 u14 14) u78 78),Z182,Z182⟩,⟨(R u84 Z1008 84),(R (R Z5049 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1846,(R Z5872 u127 127),Z1846,Z1846⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7502 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4492,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5328 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6300,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3206 126),Z7769,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z571 u28 28),Z4840,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1378,(R Z5512 u93 93),Z1378,Z1378⟩,⟨(R (R u111 Z2451 111) u127 127),(R (R Z6556 u28 28) u92 92),(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,(R (R (R (R Z4978 u14 14) u78 78) u93 93) u127 127),Z869,Z869⟩,⟨(R u42 Z1720 42),Z5703,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2757,(R (R Z7085 u28 28) u92 92),Z2757,Z2757⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4101 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1070 u93 93),Z5209,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1898 102),(R Z6012 u104 104),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2954 121),(R Z7560 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u42 Z450 42),Z4674,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u84 Z1215 84),Z5405,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u111 Z2222 111),Z6370,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3318⟩,⟨⟨(R Z598 u92 92),(R Z4886 u48 48),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5558 u93 93) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6634 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R (R Z4998 u14 14) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1782,(R Z5816 u127 127),Z1782,Z1782⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7154,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4208,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5242,Z1108,Z1108⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6120,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u57 Z3020 57),(R (R (R Z7647 u28 28) u92 92) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z512,(R (R Z4745 u14 14) u78 78),Z512,Z512⟩,⟨(R u57 Z1244 57),Z5434,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,Z6436,Z2252,Z2252⟩,Z3352⟩,⟨⟨(R u71 Z733 71),(R (R Z4922 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,(R (R Z5585 u93 93) u127 127),Z1566,Z1566⟩,⟨(R u116 Z2589 116),(R (R Z6769 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z5033 u14 14) u45 45) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1816,(R (R Z5846 u48 48) u127 127),Z1816,Z1816⟩,⟨Z2850,(R (R Z7297 u28 28) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z338 7),Z4359,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5305,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u38 38),Z6208,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3071,(R (R Z7737 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z541,Z4807,Z541,Z541⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5479,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2292 u106 106),Z6508,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3390⟩,⟨⟨(R Z783 u48 48),(R (R Z4940 u14 14) u78 78),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),Z6849,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z828 1),(R (R Z4964 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1692 65),(R Z5685 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6992 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4064 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5053 u14 14) u78 78) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1853,Z5976,Z1853,Z1853⟩,⟨(R Z2928 u104 104),Z7518,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u1 Z404 1),Z4502,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1191,Z5340,Z1191,Z1191⟩,⟨Z2189,Z6316,Z2189,Z2189⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7777 u104 104),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z576,(R Z4848 u127 127),Z576,Z576⟩,⟨Z1385,(R Z5516 u93 93),Z1385,Z1385⟩,⟨(R u111 Z2487 111),Z6576,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,(R (R (R Z4984 u14 14) u48 48) u78 78),Z884,Z884⟩,⟨(R Z1735 u38 38),(R Z5707 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2767,(R (R Z7118 u28 28) u92 92),Z2767,Z2767⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4105 u14 14) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1075 u93 93),Z5218,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1903 102),Z6040,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2958 121),(R (R Z7589 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z469,Z4716,Z469,Z469⟩,⟨(R u84 Z1221 84),(R Z5416 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u111 Z2228 111),Z6386,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3322⟩,⟨⟨(R Z625 u45 45),Z4890,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1544 126),(R (R (R Z5565 u45 45) u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2544 121),Z6652,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5021 u14 14) u45 45) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1791,(R Z5826 u45 45),Z1791,Z1791⟩,⟨Z2828,(R (R Z7192 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z326 71),Z4244,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1116,Z5253,Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z6154,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R (R Z7688 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z518,(R (R Z4749 u14 14) u78 78),Z518,Z518⟩,⟨(R u57 Z1251 57),Z5438,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2262,(R (R Z6454 u28 28) u92 92),Z2262,Z2262⟩,Z3359⟩,⟨⟨(R u71 Z742 71),(R (R Z4928 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,Z5594,Z1585,Z1585⟩,⟨Z2611,(R (R Z6808 u28 28) u92 92),Z2611,Z2611⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R (R (R Z5037 u14 14) u48 48) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,(R (R Z5852 u48 48) u127 127),Z1820,Z1820⟩,⟨Z2863,Z7369,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z342 7),(R Z4409 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5310,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6220,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7744 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R Z4813 u93 93),Z546,Z546⟩,⟨Z1331,(R (R Z5487 u45 45) u127 127),Z1331,Z1331⟩,⟨(R u111 Z2334 111),Z6520,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3425⟩,⟨⟨Z801,(R (R Z4946 u14 14) u78 78),Z801,Z801⟩,⟨Z1646,Z5644,Z1646,Z1646⟩,⟨Z2651,Z6859,Z2651,Z2651⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4970 u14 14) u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z5692 u48 48) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,(R (R Z7000 u28 28) u92 92),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4070 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5193,Z1044,Z1044⟩,⟨(R u116 Z1860 116),(R (R Z5990 u28 28) u92 92),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2946 57),(R (R Z7527 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4596 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z5351 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u47 47),Z6348,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3301 126),(R Z7787 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z583,Z4872,Z583,Z583⟩,⟨(R Z1389 u92 92),(R (R Z5520 u93 93) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2507,Z6598,Z2507,Z2507⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z888 u20 20),(R (R Z4988 u14 14) u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1751 102),(R Z5798 u48 48),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 Z2800 126),(R (R Z7130 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4113 u14 14) u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,(R Z5223 u93 93),Z1082,Z1082⟩,⟨Z1914,Z6056,Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R (R Z7593 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4735 u14 14) u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u84 Z1225 84),(R (R Z5424 u48 48) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u111 Z2234 111),(R (R Z6410 u28 28) u92 92),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3327⟩,⟨⟨(R Z651 u93 93),Z4895,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1555,(R Z5573 u93 93),Z1555,Z1555⟩,⟨(R u121 Z2551 121),(R Z6688 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,(R (R Z5025 u14 14) u78 78),Z915,Z915⟩,⟨Z1796,(R (R Z5831 u45 45) u127 127),Z1796,Z1796⟩,⟨Z2833,(R (R Z7250 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z330 71),Z4264,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,Z5283,Z1123,Z1123⟩,⟨(R u71 Z2016 71),Z6184,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R (R Z7696 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z523,Z4782,Z523,Z523⟩,⟨(R u121 Z1276 121),Z5449,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2277,Z6468,Z2277,Z2277⟩,Z3376⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4932 u14 14) u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5621,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2632,(R (R Z6839 u28 28) u92 92),Z2632,Z2632⟩,Z3610⟩⟩,⟨⟨⟨Z141,(R (R Z3974 u14 14) u78 78),Z141,Z141⟩,⟨Z961,(R (R (R (R Z5041 u14 14) u48 48) u78 78) u127 127),Z961,Z961⟩,⟨Z1827,Z5860,Z1827,Z1827⟩,⟨Z2874,(R Z7439 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4419 u93 93) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5314,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),Z6244,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7750 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z551,(R (R Z4825 u93 93) u127 127),Z551,Z551⟩,⟨Z1339,Z5494,Z1339,Z1339⟩,⟨(R u111 Z2429 111),(R (R Z6538 u28 28) u92 92),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3441⟩,⟨⟨(R Z805 u78 78),(R (R Z4950 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1655 u92 92),(R Z5651 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 Z2693 116),(R (R Z6891 u28 28) u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4974 u14 14) u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5699,Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7027 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4094 u14 14) u48 48) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1050,Z5205,Z1050,Z1050⟩,⟨(R (R Z1893 u38 38) u45 45),Z6002,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2950 121),(R Z7547 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4648 u45 45) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5384,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2217,Z6360,Z2217,Z2217⟩,⟨(R u126 Z3305 126),(R Z7808 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4882 u45 45) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1393,(R Z5529 u93 93),Z1393,Z1393⟩,⟨(R u57 Z2518 57),(R Z6610 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1767,(R Z5810 u127 127),Z1767,Z1767⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7138,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4117 u14 14) u78 78) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5231 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6068,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7633 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4739 u14 14) u78 78),Z493,Z493⟩,⟨Z1232,(R Z5428 u93 93),Z1232,Z1232⟩,⟨(R u42 Z2245 42),Z6422,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3337⟩,⟨⟨(R u7 Z713 7),Z4901,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1559,(R (R Z5580 u93 93) u127 127),Z1559,Z1559⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6738 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),Z935,Z935⟩,⟨Z1808,(R Z5841 u48 48),Z1808,Z1808⟩,⟨Z2839,Z7268,Z2839,Z2839⟩⟩,⟨⟨Z334,Z4322,Z334,Z334⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R (R Z6196 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),(R Z7723 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z531,Z4797,Z531,Z531⟩,⟨Z1296,(R Z5453 u127 127),Z1296,Z1296⟩,⟨Z2287,Z6492,Z2287,Z2287⟩,Z3384⟩,⟨⟨Z775,(R (R (R Z4936 u14 14) u78 78) u127 127),Z775,Z775⟩,⟨Z1614,(R Z5627 u45 45),Z1614,Z1614⟩,⟨(R Z2638 u52 52),(R (R (R Z6843 u28 28) u92 92) u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3615⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4014,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5045 u14 14) u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1836,(R Z5867 u127 127),Z1836,Z1836⟩,⟨Z2878,(R (R Z7449 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R Z4442 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z5321,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u106 106),Z6260,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3200 126),(R (R Z7758 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z559,Z4833,Z559,Z559⟩,⟨Z1358,(R Z5505 u127 127),Z1358,Z1358⟩,⟨(R u111 Z2438 111),(R (R Z6548 u28 28) u92 92),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3469⟩,⟨⟨Z809,(R (R Z4954 u14 14) u78 78),Z809,Z809⟩,⟨Z1659,Z5674,Z1659,Z1659⟩,⟨(R u116 Z2698 116),Z6950,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z821 1),(R (R Z4961 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1674 1),(R Z5679 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6982 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4059 u14 14) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5050 u14 14) u78 78) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1847 116),Z5956,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2911 116),Z7508,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4494,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),(R Z5331 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u42 Z2151 42),Z6304,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3208 126),(R Z7771 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4842 u48 48),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1379,(R (R Z5513 u45 45) u93 93),Z1379,Z1379⟩,⟨(R (R u111 Z2452 111) u127 127),(R (R Z6566 u28 28) u92 92),(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,(R (R Z4979 u14 14) u78 78),Z873,Z873⟩,⟨(R u42 Z1726 42),(R Z5704 u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2758,(R (R Z7097 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4102 u14 14) u78 78),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1072,Z5210,Z1072,Z1072⟩,⟨(R u102 Z1899 102),Z6016,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2955 121),(R (R Z7568 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4682,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1217,Z5409,Z1217,Z1217⟩,⟨Z2223,Z6374,Z2223,Z2223⟩,Z3319⟩,⟨⟨Z599,(R Z4887 u48 48),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5561 u45 45) u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R Z6636 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R (R Z4999 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,(R (R Z5819 u45 45) u48 48),Z1787,Z1787⟩,⟨Z2825,Z7169,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),Z4236,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,Z5244,Z1110,Z1110⟩,⟨Z1977,(R (R Z6130 u28 28) u92 92),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R (R Z7648 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,(R (R Z4746 u14 14) u78 78),Z514,Z514⟩,⟨(R u57 Z1245 57),(R Z5435 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2256 42),Z6446,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3353⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1574,(R (R Z5586 u93 93) u127 127),Z1574,Z1574⟩,⟨Z2596,(R (R Z6783 u28 28) u92 92),Z2596,Z2596⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R (R Z5034 u14 14) u45 45) u78 78),Z943,Z943⟩,⟨Z1817,(R Z5847 u48 48),Z1817,Z1817⟩,⟨Z2852,(R (R Z7322 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z339 7),(R Z4366 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5306 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6212,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7740 u28 28) u92 92),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z543,Z4810,Z543,Z543⟩,⟨Z1319,(R Z5480 u127 127),Z1319,Z1319⟩,⟨Z2293,Z6512,Z2293,Z2293⟩,Z3413⟩,⟨⟨Z790,(R (R Z4943 u14 14) u78 78),Z790,Z790⟩,⟨Z1634,Z5640,Z1634,Z1634⟩,⟨(R u116 Z2646 116),(R Z6851 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4965 u14 14) u78 78) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1694 65),(R (R Z5686 u45 45) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6994 u28 28) u92 92),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z4065 u14 14) u78 78) u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1023,(R (R Z5054 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u116 Z1854 116),Z5980,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2939 57),(R (R Z7522 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4509 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,Z5343,Z1197,Z1197⟩,⟨Z2198,Z6320,Z2198,Z2198⟩,⟨(R (R Z3233 u61 61) u64 64),Z7778,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z577,(R Z4869 u48 48),Z577,Z577⟩,⟨Z1386,(R Z5517 u93 93),Z1386,Z1386⟩,⟨(R u111 Z2490 111),Z6580,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R (R Z4985 u14 14) u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1739 102),(R (R Z5795 u45 45) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2769,Z7119,Z2769,Z2769⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4108 u14 14) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1076,Z5219,Z1076,Z1076⟩,⟨(R u102 Z1905 102),Z6044,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2959 121),(R (R Z7590 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z480,Z4724,Z480,Z480⟩,⟨Z1222,(R Z5419 u93 93),Z1222,Z1222⟩,⟨Z2230,Z6400,Z2230,Z2230⟩,Z3323⟩,⟨⟨Z638,Z4891,Z638,Z638⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5566 u48 48) u93 93),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u121 Z2547 121),(R Z6656 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R (R (R Z5022 u14 14) u48 48) u78 78),Z908,Z908⟩,⟨Z1792,(R (R Z5827 u45 45) u127 127),Z1792,Z1792⟩,⟨Z2829,(R (R Z7217 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z327 71),Z4248,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,Z5254,Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6172,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R (R Z7690 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,(R (R (R Z4750 u14 14) u78 78) u127 127),Z519,Z519⟩,⟨(R u121 Z1265 121),Z5439,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2273,(R (R Z6456 u28 28) u92 92),Z2273,Z2273⟩,Z3372⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4929 u14 14) u45 45) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u93 93),(R Z5597 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2613,(R (R Z6819 u28 28) u92 92),Z2613,Z2613⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5038 u14 14) u48 48) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨Z2864,(R (R Z7413 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z343 7),(R Z4412 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5311 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z6232,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z3105 116),(R (R Z7747 u28 28) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z547,(R Z4817 u93 93),Z547,Z547⟩,⟨(R Z1336 u92 92),(R Z5488 u48 48),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u111 Z2336 111),Z6532,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3427⟩,⟨⟨Z802,(R (R Z4947 u14 14) u78 78),Z802,Z802⟩,⟨Z1652,(R Z5646 u127 127),Z1652,Z1652⟩,⟨Z2656,Z6865,Z2656,Z2656⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z4971 u14 14) u45 45) u78 78) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z5694,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z7005,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4071 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5194 u93 93),Z1046,Z1046⟩,⟨(R u116 Z1864 116),(R (R Z5992 u28 28) u92 92),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2947 57),(R (R Z7530 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4618 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1204 u20 20),Z5354,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2213,Z6350,Z2213,Z2213⟩,⟨(R u126 Z3302 126),(R Z7790 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z585,Z4873,Z585,Z585⟩,⟨(R Z1390 u92 92),(R Z5523 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R Z890 u20 20),(R (R Z4989 u14 14) u78 78),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1757 102),(R Z5800 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2803 126),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4114 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5226 u93 93),Z1088,Z1088⟩,⟨Z1923,Z6060,Z1923,Z1923⟩,⟨(R u121 Z2963 121),(R (R Z7596 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4736 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1226 84),(R Z5425 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2239,(R (R Z6412 u28 28) u92 92),Z2239,Z2239⟩,Z3328⟩,⟨⟨Z705,Z4896,Z705,Z705⟩,⟨Z1556,(R (R Z5576 u93 93) u127 127),Z1556,Z1556⟩,⟨Z2556,Z6700,Z2556,Z2556⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5026 u14 14) u78 78),Z917,Z917⟩,⟨Z1799,(R Z5832 u45 45),Z1799,Z1799⟩,⟨Z2836,(R (R (R Z7252 u28 28) u92 92) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),(R Z4311 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R Z5284 u127 127),Z1124,Z1124⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6188,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3046 121),Z7701,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z525,Z4790,Z525,Z525⟩,⟨(R u121 Z1277 121),Z5450,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2278,Z6472,Z2278,Z2278⟩,Z3378⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4933 u14 14) u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1604 u127 127),Z5622,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u52 52),(R (R Z6840 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3611⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3975 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,(R (R Z5042 u14 14) u78 78),Z969,Z969⟩,⟨Z1829,Z5863,Z1829,Z1829⟩,⟨(R Z2875 u127 127),(R (R Z7444 u28 28) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4421,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5315,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z6248,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3195 126),(R (R Z7753 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z553,Z4826,Z553,Z553⟩,⟨(R Z1340 u92 92),(R Z5498 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u111 Z2431 111),(R (R Z6542 u28 28) u92 92),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3443⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4951 u14 14) u78 78) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1656,(R Z5652 u127 127),Z1656,Z1656⟩,⟨(R u116 Z2695 116),(R (R Z6907 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4975 u14 14) u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7043 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4096 u14 14) u48 48) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,Z5206,Z1053,Z1053⟩,⟨(R Z1894 u38 38),Z6004,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2951 121),Z7548,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4666 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,Z5387,Z1210,Z1210⟩,⟨Z2219,(R (R Z6362 u28 28) u92 92),Z2219,Z2219⟩,⟨(R u126 Z3306 126),Z7822,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4883 u48 48),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1461,(R Z5530 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2522 57),Z6614,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,(R (R (R Z4995 u14 14) u48 48) u78 78),Z895,Z895⟩,⟨Z1768,(R Z5813 u127 127),Z1768,Z1768⟩,⟨(R u126 Z2813 126),(R Z7140 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4118 u14 14) u78 78) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5232 u93 93),Z1103,Z1103⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6076,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7634,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z497,(R (R Z4742 u14 14) u78 78),Z497,Z497⟩,⟨Z1235,(R Z5429 u93 93),Z1235,Z1235⟩,⟨(R u42 Z2246 42),Z6424,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3339⟩,⟨⟨(R u7 Z716 7),(R Z4902 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1560,(R Z5581 u93 93),Z1560,Z1560⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6739,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5030 u14 14) u45 45) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1813,(R (R Z5842 u48 48) u127 127),Z1813,Z1813⟩,⟨Z2840,Z7274,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z335 7),(R Z4342 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,(R Z5302 u127 127),Z1128,Z1128⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6200,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z3059 121),(R (R Z7733 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,(R Z4799 u93 93),Z535,Z535⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5475,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2289 u106 106),(R (R Z6494 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3385⟩,⟨⟨(R Z779 u14 14),(R (R Z4937 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5629 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),(R (R Z6844 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3616⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4028,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),(R (R (R Z5046 u14 14) u78 78) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1842 u52 52),(R Z5868 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2888,(R (R Z7452 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R Z386 u104 104),Z4464,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1167 71),Z5324,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6272,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3201 126),(R (R (R Z7759 u28 28) u92 92) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z561,Z4835,Z561,Z561⟩,⟨(R Z1363 u28 28),(R Z5507 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2440 111),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3470⟩,⟨⟨(R Z810 u78 78),(R (R Z4957 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1663 1),Z5675,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6955,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4962 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1677 1),(R Z5683 u45 45),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6983,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4060 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5051 u14 14) u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1848,Z5964,Z1848,Z1848⟩,⟨(R u116 Z2917 116),(R (R Z7512 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4498,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),(R Z5337 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6310 u28 28) u92 92),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7772,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z573,Z4845,Z573,Z573⟩,⟨Z1381,(R (R Z5514 u48 48) u93 93),Z1381,Z1381⟩,⟨(R (R u111 Z2453 111) u127 127),(R (R Z6568 u28 28) u92 92),(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z881,(R (R Z4982 u14 14) u78 78),Z881,Z881⟩,⟨Z1728,Z5705,Z1728,Z1728⟩,⟨Z2761,Z7098,Z2761,Z2761⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4103 u14 14) u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1073 u93 93),Z5213,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1900 102),Z6028,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2956 121),(R (R Z7578 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4690 u127 127),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u84 Z1219 84),(R Z5411 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2224,Z6380,Z2224,Z2224⟩,Z3320⟩,⟨⟨(R Z620 u14 14),(R (R Z4888 u48 48) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1539 126),(R (R Z5562 u45 45) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),Z6638,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R (R Z5000 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R (R Z5820 u45 45) u48 48),Z1788,Z1788⟩,⟨Z2826,Z7175,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),Z4240,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1112,(R Z5246 u127 127),Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R (R Z6132 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R (R Z7651 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R (R Z4747 u14 14) u78 78),Z515,Z515⟩,⟨(R u57 Z1248 57),(R Z5436 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2257 42),Z6448,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3355⟩,⟨⟨(R u71 Z739 71),(R (R Z4924 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1579,Z5589,Z1579,Z1579⟩,⟨(R u116 Z2598 116),(R (R Z6796 u28 28) u92 92),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R (R (R (R Z5035 u14 14) u45 45) u78 78) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1818,(R (R Z5849 u48 48) u127 127),Z1818,Z1818⟩,⟨Z2854,(R (R (R Z7357 u28 28) u92 92) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4392 u45 45) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5307,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u48 48),(R Z6216 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7741 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z544,Z4811,Z544,Z544⟩,⟨Z1320,(R Z5483 u45 45),Z1320,Z1320⟩,⟨(R Z2294 u106 106),(R Z6514 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3422⟩,⟨⟨Z791,(R (R (R Z4944 u14 14) u45 45) u78 78),Z791,Z791⟩,⟨Z1635,(R Z5642 u127 127),Z1635,Z1635⟩,⟨(R u116 Z2647 116),Z6852,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4966 u14 14) u78 78) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5689 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z189,(R (R (R Z4067 u14 14) u78 78) u93 93),Z189,Z189⟩,⟨Z1032,(R (R (R Z5055 u14 14) u78 78) u127 127),Z1032,Z1032⟩,⟨(R u116 Z1858 116),Z5984,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2941 57),(R (R Z7524 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4510 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R Z5344 u45 45),Z1198,Z1198⟩,⟨Z2204,Z6324,Z2204,Z2204⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7781,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4870,Z579,Z579⟩,⟨Z1387,(R Z5518 u93 93),Z1387,Z1387⟩,⟨Z2499,(R Z6584 u104 104),Z2499,Z2499⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z886 u20 20),(R (R Z4986 u14 14) u78 78),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1744 102),(R Z5796 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2770,(R (R Z7128 u28 28) u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4111 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1077,(R Z5221 u127 127),Z1077,Z1077⟩,⟨Z1909,Z6050,Z1909,Z1909⟩,⟨(R u121 Z2960 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4732 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1223,(R Z5422 u93 93),Z1223,Z1223⟩,⟨(R u111 Z2232 111),Z6404,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3325⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4892,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1553,(R (R Z5568 u48 48) u93 93),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6672,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R (R Z5023 u14 14) u78 78),Z909,Z909⟩,⟨Z1793,(R Z5828 u45 45),Z1793,Z1793⟩,⟨Z2830,(R (R Z7248 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z328 71),(R Z4252 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨(R u7 Z1993 7),Z6176,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z520,Z4775,Z520,Z520⟩,⟨(R u121 Z1270 121),Z5440,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,Z6460,Z2274,Z2274⟩,Z3373⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z4930 u14 14) u48 48) u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5619,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2625,(R (R Z6829 u28 28) u92 92),Z2625,Z2625⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R (R (R Z5039 u14 14) u48 48) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1823,(R Z5856 u127 127),Z1823,Z1823⟩,⟨(R Z2872 u127 127),(R Z7418 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4416 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5312 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z6236,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3120 u92 92),(R (R Z7748 u28 28) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z548,(R Z4820 u93 93),Z548,Z548⟩,⟨(R Z1337 u92 92),(R Z5490 u48 48),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2346 u110 110),(R (R Z6534 u28 28) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3428⟩,⟨⟨Z803,(R (R Z4948 u14 14) u78 78),Z803,Z803⟩,⟨(R Z1653 u92 92),Z5647,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2658,Z6868,Z2658,Z2658⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4972 u14 14) u48 48) u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5696,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2738,Z7008,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4074 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5196,Z1047,Z1047⟩,⟨(R Z1866 u104 104),Z5996,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7535,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4636 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5358,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2215 u47 47),Z6352,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u126 Z3303 126),Z7793,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z587,Z4874,Z587,Z587⟩,⟨(R Z1391 u92 92),(R (R Z5524 u45 45) u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R (R (R Z4990 u14 14) u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1762 u106 106),Z5808,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7133 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4115 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5228 u48 48) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R (R Z6062 u28 28) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2964 121),Z7601,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4737 u14 14) u78 78) u93 93),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u84 Z1227 84),(R Z5426 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,Z3333⟩,⟨⟨(R u7 Z707 7),(R Z4897 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,(R Z5577 u93 93),Z1557,Z1557⟩,⟨Z2560,(R (R Z6721 u28 28) u92 92),Z2560,Z2560⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,(R (R Z5027 u14 14) u78 78),Z928,Z928⟩,⟨Z1802,(R (R Z5836 u45 45) u127 127),Z1802,Z1802⟩,⟨Z2837,(R (R Z7253 u28 28) u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),(R Z4312 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R Z5292 u48 48),Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z6192,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),Z7704,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z526,Z4794,Z526,Z526⟩,⟨(R Z1282 u93 93),Z5451,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2285,(R Z6476 u104 104),Z2285,Z2285⟩,Z3380⟩,⟨⟨Z758,(R (R Z4934 u14 14) u78 78),Z758,Z758⟩,⟨(R (R Z1605 u93 93) u127 127),Z5623,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2635 u52 52),(R (R Z6841 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3613⟩⟩,⟨⟨⟨Z163,(R (R Z3976 u14 14) u78 78),Z163,Z163⟩,⟨(R u84 Z997 84),(R (R Z5043 u14 14) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,Z5864,Z1831,Z1831⟩,⟨(R Z2876 u127 127),(R (R Z7446 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4423,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z5318,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z6252,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z555,Z4829,Z555,Z555⟩,⟨Z1341,Z5500,Z1341,Z1341⟩,⟨(R u111 Z2432 111),(R (R Z6544 u28 28) u92 92),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3445⟩,⟨⟨(R Z807 u78 78),(R (R (R Z4952 u14 14) u78 78) u93 93),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1657 u92 92),(R Z5672 u45 45),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6936 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R (R Z4976 u14 14) u78 78) u93 93),Z859,Z859⟩,⟨(R u42 Z1714 42),(R Z5701 u127 127),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2746,(R (R Z7058 u28 28) u92 92),Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4098 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,(R Z5207 u127 127),Z1056,Z1056⟩,⟨(R (R Z1895 u38 38) u45 45),Z6008,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2952 121),Z7551,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,(R Z4668 u48 48),Z436,Z436⟩,⟨Z1212,(R Z5389 u127 127),Z1212,Z1212⟩,⟨(R u111 Z2220 111),(R (R Z6364 u28 28) u92 92),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3315 u127 127),(R Z7823 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4884 u48 48),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5531 u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z6628,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,(R (R Z4996 u14 14) u78 78),Z899,Z899⟩,⟨Z1771,Z5814,Z1771,Z1771⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7141,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4119 u14 14) u78 78) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1104,(R (R Z5234 u93 93) u127 127),Z1104,Z1104⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6086,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z3018,Z7639,Z3018,Z3018⟩⟩,⟨⟨Z500,(R (R (R Z4743 u14 14) u45 45) u78 78),Z500,Z500⟩,⟨(R u57 Z1239 57),(R (R Z5430 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,Z6428,Z2250,Z2250⟩,Z3341⟩,⟨⟨(R u7 Z719 7),(R Z4903 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,(R Z5582 u93 93),Z1564,Z1564⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6754 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3570⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨(R Z940 u20 20),(R (R (R Z5031 u14 14) u45 45) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1814,(R Z5843 u48 48),Z1814,Z1814⟩,⟨Z2843,(R Z7283 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),Z4346,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨Z2036,Z6204,Z2036,Z2036⟩,⟨(R u121 Z3060 121),(R (R Z7734 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z538,Z4800,Z538,Z538⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5476,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2290 u106 106),(R (R Z6496 u28 28) u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3386⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R Z4938 u14 14) u78 78) u93 93),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5631 u45 45) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),(R (R Z6847 u28 28) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4036,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5047 u14 14) u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1843 u52 52),Z5869,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7457,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,(R Z4486 u48 48),Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5326 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6276 u104 104),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3203 126),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z564,Z4836,Z564,Z564⟩,⟨(R Z1364 u28 28),(R Z5508 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u111 Z2448 111) u127 127),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,Z3471⟩,⟨⟨Z811,(R (R (R Z4958 u14 14) u45 45) u78 78),Z811,Z811⟩,⟨(R u1 Z1666 1),Z5676,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6961 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36495 ok36495)
