import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954846689523597323) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 981879282807029804) (lf 2617548835) (lf 2617548835)) (node (lf 5436383241) (lf 1080969472141819968) (lf 5436383241) (lf 5436383241)) (node (lf 16175177933) (lf 134703328395332) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797105876965343236) (lf 100059450884103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 58827831877675) (lf 1080962874132086836) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223437) (lf 8486529217773582450784) (lf 6510223437) (lf 6510223437)) (node (lf 1859795) (lf 9395896332) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 1008926172627337306) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 100064014319670) (lf 12953460911) (lf 12953460911)) (node (lf 1117015867454554264) (lf 1130494775330652172) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326221) (lf 7453250308979743342630) (lf 3326221) (lf 3326221))) (node (node (lf 10671579283) (lf 1026904284635545624) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 116556688949306) (lf 69823350956087) (lf 69823350956087)) (node (lf 1035953273856082082) (lf 1130531060557086752) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 972885277557784644) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 918828887084204043) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 864785694911365164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979607107) (lf 1026932872340865100) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1130531064315183192) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 112159514787898) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 8412634130898297126964) (lf 3288703013) (lf 3288703013)) (node (lf 1728659) (lf 9150621013826612281444) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 122055723565076) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256524826167014998022) (lf 1080989264223535204) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282405043) (lf 8265096208204882935862) (lf 12282405043) (lf 12282405043)) (node (lf 14832853197) (lf 1130494775867523092) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 118758665027626) (lf 3195163) (lf 3195163))) (node (node (lf 120956615032972) (lf 7822338305145354944536) (lf 120956615032972) (lf 120956615032972)) (node (lf 864796144030826654) (lf 1080989262411497530) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365607) (lf 1130507971215212582) (lf 61029808365607) (lf 61029808365607)) (lf 3424613))) (node (node (node (lf 4630814725) (lf 1080958477897957420) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8486529189186280128556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 8855446078252865290324) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 7969714090555602108424) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957257) (lf 8456192007) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 9150566944242804670516) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 1117024657439916144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056429) (lf 91269800181786) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346069) (lf 6641602569237720039448) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 1026920779055136822) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913288357932668928030) (lf 16442900502) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309867) (lf 12751339582) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 1008889887871205400) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 8486421113790339317824) (lf 13624713411) (lf 13624713411)) (node (lf 16577781927) (lf 1130531061228175402) (lf 16577781927) (lf 16577781927)) (lf 3441009))) (node (node (node (lf 9739988966106397196292) (lf 981883684142137396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 8043600170231632674868) (lf 15637733541) (lf 15637733541)) (node (lf 8707854107422429315212) (lf 1117009264277127252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 7969876220142187741192) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1008918476045942860) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 1080962874132480052) (lf 12819226795) (lf 12819226795)) (node (lf 8120901717) (lf 1103489669972656136) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 7231979448788838760480) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394325) (lf 8412526029114077249560) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341787) (lf 105561572507706) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401054597152) (lf 1130514567479771162) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424585) (lf 122060286967896) (lf 3424585) (lf 3424585))) (node (node (lf 10805829785) (lf 8043591158634331406380) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182403) (lf 981890280339488832) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905372803303) (lf 2007120) (lf 136905372803303) (lf 136905372803303)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 1035911484024225803) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 94565114003500) (lf 11476967587) (lf 11476967587)) (node (lf 7047159889) (lf 954875278302806092) (lf 7047159889) (lf 7047159889)) (node (lf 15906480301) (lf 1130525565817438282) (lf 15906480301) (lf 15906480301))) (node (node (lf 11610988677) (lf 918834388870463542) (lf 11610988677) (lf 11610988677)) (node (lf 90068884478223274941366282) (lf 7822284277342989189172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223377) (lf 1026943868799320160) (lf 6510223377) (lf 6510223377)) (node (lf 2040053) (lf 7231979437793722482700) (lf 2040053) (lf 2040053))) (node (node (lf 14295441557) (lf 1080983766665396314) (lf 14295441557) (lf 14295441557)) (node (lf 11879686289) (lf 8265006136212335362102) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275530) (lf 16845471756) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 111061815083046) (lf 3260687) (lf 3260687))) (node (node (lf 981871590588432522) (lf 1116976278525132824) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705567) (lf 119853881704506) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603336999258325028) (lf 16443015204) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 1044953867785797712) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 981879282806915083) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 9150503889449974857772) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 1035940071595622476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 1103512766159634536) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695883) (lf 119856096297018) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 9150503893848021368884) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369477) (lf 125352782151780) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 7969714098252183502870) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 126450951569415) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 954863185017077814) (lf 12282388627) (lf 12282388627)) (node (lf 1843421) (lf 16845537300) (lf 1843421) (lf 1843421)) (node (lf 3211553) (lf 7453340383171314171946) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 9150503878454858579992) (lf 2214846487) (lf 2214846487)) (node (lf 4362592289) (lf 1080990361923141690) (lf 4362592289) (lf 4362592289)) (node (lf 13208364209916567371814) (lf 1130525563401519142) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3408231))) (node (node (node (lf 13221568645) (lf 819754091852234763) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1035922479409578028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104460) (lf 1026937270387376212) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192107241) (lf 7231889363602151653384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940489) (lf 954868679756480523) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1008905279691817012) (lf 7449485359) (lf 7449485359)) (node (lf 1827033) (lf 1130485978969063432) (lf 1827033) (lf 1827033)) (node (lf 1941725) (lf 107762474844186) (lf 1941725) (lf 1941725))) (node (node (lf 18143619751945) (lf 8043555118842196099096) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841255) (lf 100064014712886) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195679) (lf 137998776270870) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260721) (lf 111063828348996) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 1026904286380720152) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 1130507971886301232) (lf 66527500755045) (lf 66527500755045)) (lf 3359091))) (node (node (node (lf 83572548509828) (lf 1026919677798285319) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879620745) (lf 819754095341912116) (lf 11879620745) (lf 11879620745)) (node (lf 6376005711) (lf 1008926171754922074) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 1044909887320621064) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1035940071326973959) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 1080962875072053300) (lf 16040583343) (lf 16040583343)) (node (lf 6510288921) (lf 137997836746760) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 8560054952304818077732) (lf 3547567) (lf 3547567))) (node (node (lf 7969714099905612644488) (lf 9150395792063801491480) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11584834533905444192282) (lf 1026932871938015290) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709958095008) (lf 1130531060154433562) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195211) (lf 130857453863016) (lf 3195211) (lf 3195211))) (node (node (lf 123705863954585) (lf 810742498040643628) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182341) (lf 8855446067257749012544) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175145189) (lf 16443490398) (lf 16175145189) (lf 16175145189)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 810742500255236140) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 7527136367765052981292) (lf 12013854883) (lf 12013854883)) (node (lf 1477237858288402500) (lf 8265123241897275113548) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 69826572574827) (lf 138003205521488) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046280383705464964) (lf 1026920777309929483) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94569476931722) (lf 8486367063997741006900) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 1035951068054077536) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 87970862596116) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925125) (lf 1035951066443415563) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833297) (lf 8855301946572114755638) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510733373595) (lf 137998105182220) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 127554489745446) (lf 3227925) (lf 3227925))) (node (node (lf 14832328845) (lf 8043645190834743672856) (lf 14832328845) (lf 14832328845)) (node (lf 96114251527134608856825886) (lf 1026943867054456890) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108474179749) (lf 137999715794980) (lf 128108474179749) (lf 128108474179749)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1026915279751708683) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 9150539918246993887276) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 112158642618444) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 666607517010395144) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 927837191354318986) (lf 125353654517818) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 130304007577765) (lf 954862084163272756) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522401300) (lf 1117019159479009382) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307046488) (lf 107762206408726) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12282175639) (lf 126452293746699) (lf 12282175639) (lf 12282175639)) (node (lf 3557072917) (lf 981884782781349942) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 1130525562193559572) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8560262121186212380714) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 954846691000483864) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 136347495776314) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040927463) (lf 16845717546) (lf 16040927463) (lf 16040927463)) (lf 3441003))) (node (node (node (lf 11074183301) (lf 864790093830291508) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 1080958476085968940) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871749) (lf 1035944469642133588) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990184) (lf 9127460872) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11879456905) (lf 1026926274868150283) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 1026919678201331764) (lf 4228243495) (lf 4228243495)) (node (lf 1728663) (lf 1130493675550572552) (lf 1728663) (lf 1728663)) (node (lf 1720444884563640382) (lf 7969903251635556663322) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330573015638421454856) (lf 9150359763266782461976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 135802505322647) (lf 954868679756480570) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070879) (lf 1130491477735243802) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 127556503011396) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 1116976278525526040) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 1130522265537675312) (lf 8121032807) (lf 8121032807)) (lf 3408249))) (node (node (node (lf 352267) (lf 98963160465415) (lf 352267) (lf 352267)) (node (lf 96768164659336) (lf 864790088797077556) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 1026940570264436826) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 91268860657676) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 1080976070084001868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 954863182198292534) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885013) (lf 1130531058946473992) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 11006509092) (lf 3227913) (lf 3227913))) (node (node (lf 972865490711117960) (lf 7822239225953552613400) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 532533) (lf 1117004865827602490) (lf 532533) (lf 532533)) (node (lf 6913040483) (lf 1130496975696117792) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 8191237178713918963774) (lf 3457357) (lf 3457357))) (node (node (lf 15100813465) (lf 819749694074175532) (lf 15100813465) (lf 15100813465)) (node (lf 1026937276495052932) (lf 1026926275271098432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 16443621486) (lf 61030076604459) (lf 61030076604459)) (lf 774702701744422923)))) (node (node (node (node (lf 1204357) (lf 94567328596012) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8486367059599694495788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098593280008) (lf 8486511192379956658252) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 69826572574799) (lf 134706147213392) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 385055) (lf 105557411708939) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 864790092957876276) (lf 3288703019) (lf 3288703019)) (node (lf 14295916739) (lf 1080987064327864416) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 104463537258516) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230218758660702340) (lf 1117015862219309152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607889) (lf 8043699250522946633782) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029609626) (lf 1130534357749841932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 8560081977201117233194) (lf 3277079) (lf 3277079))) (node (node (lf 14832279693) (lf 864774698452910104) (lf 14832279693) (lf 14832279693)) (node (lf 864796144030826654) (lf 1117015860944044090) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074083391570215076) (lf 1130496976098770982) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 94565113888775) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 1008900881645305900) (lf 15369281669) (lf 15369281669)) (node (lf 981897982089117834) (lf 8855419056655101018196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 7969669054559328321544) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 131948912001035) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 8265123228703135580212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 1117019159881777254) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708437720) (lf 127553416003606) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 819742003801809042) (lf 8456585227) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 134152566751380) (lf 8486529194683838267446) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825498701855) (lf 1130493676490096662) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 127555160834096) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 8412697165899917639704) (lf 6375858207) (lf 6375858207)) (node (lf 12953452704) (lf 136347898544186) (lf 12953452704) (lf 12953452704)) (node (lf 16040911075) (lf 138000118448170) (lf 16040911075) (lf 16040911075)) (lf 3285391))) (node (node (node (lf 188423) (lf 954862082686615559) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 1116987274044571692) (lf 15503646887) (lf 15503646887)) (node (lf 1062970472097464516) (lf 1080980466318524500) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132506990739632) (lf 130851011411976) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1812111379) (lf 105562445267008) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1035926877456089140) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1130500272620437512) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 10738073632) (lf 3219847) (lf 3219847))) (node (node (lf 88520954929289) (lf 7084360455804573614104) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107986125593821334) (lf 1035933474257109050) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332689952801) (lf 1130500273828397082) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 14496235600) (lf 3277119) (lf 3277119))) (node (node (lf 10625612834976808763408) (lf 810742494819418156) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6778691653) (lf 8412697187890150195264) (lf 6778691653) (lf 6778691653)) (node (lf 8121098345) (lf 16443228222) (lf 8121098345) (lf 8121098345)) (lf 3506553))) (node (node (node (lf 1400971) (lf 1116991671687872523) (lf 1400971) (lf 1400971)) (node (lf 127555161342088) (lf 1008905279020417076) (lf 127555161342088) (lf 127555161342088)) (node (lf 1827023) (lf 1035947769519194202) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 8560081960708442816524) (lf 2023603) (lf 2023603))) (node (node (lf 10182981044251920580612) (lf 1117009265149542484) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124835161333678096) (lf 1035927976698921014) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711884953) (lf 1130485979237498892) (lf 16711884953) (lf 16711884953)) (node (lf 3195149) (lf 7231979450987862016036) (lf 3195149) (lf 3195149))) (node (node (lf 10404224882845061103626) (lf 918817891968040984) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 1035944469373550650) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 1130507970812559392) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 1071961172301447230) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454617) (lf 819749698637578284) (lf 123708011454617) (lf 123708011454617)) (node (lf 1892559) (lf 8855473088855513284672) (lf 1892559) (lf 1892559)) (node (lf 1630363545428901930) (lf 1130522266477199422) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83566776221707))))) (node (node (node (node (node (lf 155653) (lf 1008889885857349643) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 1008900880973905964) (lf 2885984291) (lf 2885984291)) (node (lf 7047159877) (lf 1116998269160849472) (lf 7047159877) (lf 7047159877)) (node (lf 16175177901) (lf 1103509465208782916) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 100064886734902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 1116991671687921716) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965261) (lf 1026943867457142880) (lf 7583965261) (lf 7583965261)) (node (lf 1859763) (lf 118756651761676) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 1035947767908483083) (lf 14295408787) (lf 14295408787)) (node (lf 16174686383) (lf 7527136373262611120182) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 1130496974353940492) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 96768163708966) (lf 3162383) (lf 3162383))) (node (node (lf 14698143899) (lf 1035911484024504344) (lf 14698143899) (lf 14698143899)) (node (lf 34638576148527) (lf 1008926169741606970) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1130534359092019232) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 1044942872669454404) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 918828891312324652) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 7822338316140471222316) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 8855464088253328293964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324271) (lf 1130534362850115672) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695889) (lf 116553870163979) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 8486421107193269551156) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1035953267077333092) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 130851816718356) (lf 2023655) (lf 2023655))) (node (node (lf 10256632912558071889926) (lf 1117018061242564708) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12148170915) (lf 8486457137089800208438) (lf 12148170915) (lf 12148170915)) (node (lf 1810651) (lf 1130496974890811412) (lf 1810651) (lf 1810651)) (node (lf 3244315) (lf 127554758180906) (lf 3244315) (lf 3244315))) (node (node (lf 120957017686156) (lf 8265060162915189489688) (lf 120957017686156) (lf 120957017686156)) (node (lf 105015575691422) (lf 1117018059967332410) (lf 105015575691422) (lf 105015575691422)) (node (lf 65428391780391) (lf 1130514568285077542) (lf 65428391780391) (lf 65428391780391)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 1116987273641295883) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1026915280154820652) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9150593983432754987092) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662138960) (lf 90169080578056) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3288604689) (lf 8456192011) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 981883683269722164) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1103458883646619656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 93468823470106) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768329) (lf 774702702684110872) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 1035927976967716918) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357382577569822) (lf 16845553686) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178801) (lf 118760007204926) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 1026904285038542872) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 918839884214009920) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 1130534359763107882) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393))) (node (node (node (lf 9731907717) (lf 1008905279020367879) (lf 9731907717) (lf 9731907717)) (node (lf 11879637129) (lf 8264961099116549947444) (lf 11879637129) (lf 11879637129)) (node (lf 1062970472097415308) (lf 8486511200076538052698) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811059) (lf 8560172030501967134728) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1026932871938015239) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1116991671688314932) (lf 16040452267) (lf 16040452267)) (node (lf 5973385241) (lf 1130511267736879112) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 882793493264105504) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 8486313005409049673752) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959775259) (lf 954875276826345530) (lf 3959775259) (lf 3959775259)) (node (lf 123710025179297) (lf 137999044706330) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457353) (lf 127557845188696) (lf 3457353) (lf 3457353))) (node (node (lf 12953329823) (lf 8264952087519248678956) (lf 12953329823) (lf 12953329823)) (node (lf 125908377247941) (lf 8412724209487914467392) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145191) (lf 2056272) (lf 16175145191) (lf 16175145191)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 1116976279800709144) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1080958476085575724) (lf 12013838499) (lf 12013838499)) (node (lf 5973352457) (lf 8855392030659290234956) (lf 5973352457) (lf 5973352457)) (node (lf 1080994217999302828) (lf 1130531063375659082) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13758472325) (lf 954863185889493046) (lf 13758472325) (lf 13758472325)) (node (lf 90068884532267569981440010) (lf 8043645206227906461748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965201) (lf 1035951066711900256) (lf 7583965201) (lf 7583965201)) (node (lf 2007269) (lf 82473304375316) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190661) (lf 1117012563684425818) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686381) (lf 8412580088802280210486) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224209946) (lf 1130507969470382092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 11140726822) (lf 3293455) (lf 3293455))) (node (node (lf 10805797013) (lf 83571339903000) (lf 10805797013) (lf 10805797013)) (node (lf 69823216672815) (lf 1080983764853276730) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727093284) (lf 16845668388) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490139))) (node (node (node (lf 873787397950750852) (lf 981879286095626284) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125905692565667) (lf 918828890439909420) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 8855473095452583051340) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058031) (lf 1130534363923857512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433759) (lf 123154631229498) (lf 1433759) (lf 1433759)) (node (lf 130304007577771) (lf 918833288486420532) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522516036) (lf 9150666049822886068324) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1693419988264484952) (lf 91269531746326) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10268893331) (lf 126450951569419) (lf 10268893331) (lf 10268893331)) (node (lf 819754100241744018) (lf 8265123229802647207990) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832804045) (lf 1130507970007253012) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 8560145027595900534826) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 918817895323631640) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1117019159478976570) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238713586335782) (lf 1130531060959739942) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 98959939239947) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 8855473077860397006892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495237412451287052) (lf 8855464092651374805076) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192107185) (lf 104462731952136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805715085) (lf 954868683447631936) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 8855446060660679245876) (lf 3154468903) (lf 3154468903)) (node (lf 14967054487) (lf 1130488177992351752) (lf 14967054487) (lf 14967054487)) (node (lf 137455329968348) (lf 111061009776666) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 48930482233365) (lf 8264916047727113371672) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841239) (lf 1080963974583681078) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321423) (lf 1130522263792844822) (lf 15101321423) (lf 15101321423)) (node (lf 3309873) (lf 13153992772) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 9150620972045170425880) (lf 14966579351) (lf 14966579351)) (node (lf 1859779) (lf 8412670166292385923136) (lf 1859779) (lf 1859779)) (node (lf 7047274597) (lf 1130514568956166192) (lf 7047274597) (lf 7047274597)) (lf 3391859))) (node (node (node (lf 1138699) (lf 1026919677798285323) (lf 1138699) (lf 1138699)) (node (lf 15637815461) (lf 8855256909476329340980) (lf 15637815461) (lf 15637815461)) (node (lf 7449747535) (lf 8486529214475047567450) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 8560262102494514708488) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 1035940071326973963) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1116991672091082804) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 1103500665089097736) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 972865490711134356) (lf 810731504266543128) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 532539) (lf 1035940071326974010) (lf 532539) (lf 532539)) (node (lf 123709958062240) (lf 1130534358689366042) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342667) (lf 7453367415764194721854) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454623) (lf 8855247897879028072492) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276964839618) (lf 9150593972437638709312) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712016101) (lf 16846143582) (lf 16712016101) (lf 16712016101)) (lf 3473791)))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 7822284272944942678060) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658411016) (lf 981896876067078220) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 62129856929871) (lf 138003608223824) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253969) (lf 100064887128118) (lf 253969) (lf 253969)) (node (lf 95668988559498) (lf 864790091615698996) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107603027) (lf 1080987063388291168) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 720657309608706068) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 1080987063388209159) (lf 14295408773) (lf 14295408773)) (node (lf 12953460881) (lf 9150449851752004452406) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 1130525561656688652) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 130853024677926) (lf 3162391) (lf 3162391))) (node (node (lf 10805747853) (lf 8265006119719660945432) (lf 10805747853) (lf 10805747853)) (node (lf 96114251527134608588390430) (lf 1035951066443415610) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9003074085041039229124) (lf 1130525563267301412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 1026915282369413164) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 954857687458938924) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 9150666036628746534988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957436039342) (lf 7969660047360073564168) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187857) (lf 126450682773515) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 8855392017465150701620) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 126452293779558) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775456473) (lf 10066984982) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671546515) (lf 131948912394247) (lf 10671546515) (lf 10671546515)) (node (lf 1387137825643986964) (lf 8412724203990356328502) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034767) (lf 1130534358286712852) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 111062486171696) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 8855392002071987912728) (lf 6375596059) (lf 6375596059)) (node (lf 12953567408) (lf 8456585274) (lf 12953567408) (lf 12953567408)) (node (lf 131407277777063) (lf 1130507971483648042) (lf 131407277777063) (lf 131407277777063)) (lf 3457387))) (node (node (node (lf 13221666949) (lf 918833285130780679) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 94566456573996) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 8855473099850629562452) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919587504) (lf 118756383326216) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879587985) (lf 1026926277485690944) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 8855464075059188760628) (lf 7449468967) (lf 7449468967)) (node (lf 1826967) (lf 1130494775062216712) (lf 1826967) (lf 1826967)) (node (lf 1720444884563509310) (lf 91270202834976) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954929301) (lf 774702707247513624) (lf 88520954929301) (lf 88520954929301)) (node (lf 855784546461073558) (lf 981890277923356730) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008928926708908190) (lf 1130493676758532122) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 13556645962) (lf 3522871) (lf 3522871))) (node (node (lf 53328528793625) (lf 9150666008041444212760) (lf 53328528793625) (lf 53328528793625)) (node (lf 5704884293) (lf 9150539929242110165056) (lf 5704884293) (lf 5704884293)) (node (lf 66528037642341) (lf 1130525564072607792) (lf 66528037642341) (lf 66528037642341)) (lf 3424633))) (node (node (node (lf 614411) (lf 98963160465419) (lf 614411) (lf 614411)) (node (lf 127555161342116) (lf 918833285130829876) (lf 127555161342116) (lf 127555161342116)) (node (lf 1695947) (lf 1035947768177016922) (lf 1695947) (lf 1695947)) (node (lf 2056439) (lf 7453232280287582666764) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678124) (lf 981884780365168694) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14564368537) (lf 1103512759717183496) (lf 14564368537) (lf 14564368537)) (node (lf 3260681) (lf 118758262374436) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 9150404799263056248856) (lf 1269787) (lf 1269787)) (node (lf 532525) (lf 112158642372666) (lf 532525) (lf 532525)) (node (lf 7181475939) (lf 1130500274231050272) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 8560172060188781084734) (lf 3490125) (lf 3490125))) (node (node (lf 12953329809) (lf 7084369473998944649260) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276964839556) (lf 8855464081656258527296) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 58830516477995) (lf 16846274670) (lf 58830516477995) (lf 58830516477995)) (lf 810731499300257799)))) (node (node (node (node (lf 1335429) (lf 864785690750451719) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1008918473831350348) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 138004682096720) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723245044590002182) (lf 105562444922938) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 7822338320538517733428) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1117015861346893920) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 107762072190996) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1035953265466703883) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 8486421108292781178934) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9224362949183415074970) (lf 1130485979774369812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 104465013653546) (lf 3293463) (lf 3293463))) (node (node (lf 87971266199692) (lf 8855301930079440338968) (lf 87971266199692) (lf 87971266199692)) (node (lf 105565935550638) (lf 123153758814266) (lf 105565935550638) (lf 105565935550638)) (node (lf 9003074085041038983332) (lf 1130500274633703462) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 94565113888779) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 8855446056262632734764) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 8412724220483030745172) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 84671522357256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 131950724382778) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907596) (lf 8412697181293080428596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 1117024657037197418) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933528) (lf 882787995705966614) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1253401) (lf 1117024658312331376) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 1026920777712959542) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364451407) (lf 1130494776001740822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 130853695766576) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 8412724187497681911832) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 1130522265135022122) (lf 15504007335) (lf 15504007335)) (lf 3309935))) (node (node (node (lf 319495) (lf 954862082686615563) (lf 319495) (lf 319495)) (node (lf 1035927981531652258) (lf 819754092120686644) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990904631520952460) (lf 1117009263874359380) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 8781505937789120135176) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 8855473082258443518004) (lf 12819243183) (lf 12819243183)) (node (lf 6510288981) (lf 16442785800) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 118757993938976) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394327) (lf 7527082313574408159256) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107989974220062870) (lf 105560230330426) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287299617) (lf 16845586458) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 14898937936) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884619280) (lf 7084360466799689891884) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 8486484164185122619456) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404901) (lf 16845881406) (lf 132506789404901) (lf 132506789404901)) (lf 3539321))) (node (node (node (lf 1663115) (lf 1116991672963498036) (lf 1663115) (lf 1663115)) (node (lf 127555161325704) (lf 1026919677798334516) (lf 127555161325704) (lf 127555161325704)) (node (lf 1958095) (lf 1080983764853407834) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 104463000387596) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 116556688949255) (lf 10268876947) (lf 10268876947)) (node (lf 11879702701) (lf 100062672142390) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930389) (lf 1130488178260787212) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 1044925280483409956) (lf 3244301) (lf 3244301))) (node (node (lf 10404368998033136959498) (lf 954846689523875864) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356244527) (lf 116555346772026) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 1130514567882424352) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 8781623061066245931070) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454609) (lf 864785690750566444) (lf 123708011454609) (lf 123708011454609)) (node (lf 15436726466) (lf 1035933475868033088) (lf 15436726466) (lf 15436726466)) (node (lf 1630361895557480490) (lf 1130525565012131902) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 83572212318232))))) (node (node (node (node (node (lf 286725) (lf 1008889888743620632) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1026915279751823404) (lf 2886000675) (lf 2886000675)) (node (lf 5973254153) (lf 8265096220299510841420) (lf 5973254153) (lf 5973254153)) (node (lf 15906676941) (lf 138002265931850) (lf 15906676941) (lf 15906676941))) (node (node (lf 11611021453) (lf 864791188308672519) (lf 11611021453) (lf 11611021453)) (node (lf 58827831861283) (lf 98964502691892) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192781) (lf 8855464099248444571744) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 127552744914956) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 119853881704455) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 7822284278442500816950) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 104464745218086) (lf 3211535) (lf 3211535))) (node (node (lf 14698111123) (lf 83569997725720) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 1026940568519524410) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727339076) (lf 1130496975964553252) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391835) (lf 8560262135479863541828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 954857684640038923) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 8265060173910305767468) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 1130531064717836382) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 116557561364538) (lf 1302667) (lf 1302667)) (node (lf 3288702989) (lf 918833287144243252) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 1080989262411546724) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 87970996813846) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856673923078) (lf 125352782102535) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12148170899) (lf 954863183674900534) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 1130500273425743892) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 130853293113386) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 8412634115505134338072) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 125352782102586) (lf 1581121) (lf 1581121)) (node (lf 13208400242012188368994) (lf 137999850012710) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3506533))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 8855464070661142249516) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104516) (lf 1008922873220038740) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657386792662138928) (lf 91268592222216) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5436088337) (lf 9329164346) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 8412724202890844700724) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 1130480481410842632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007277) (lf 96767358402586) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233367) (lf 7084324427007554584600) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578646) (lf 1035927978309894198) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 1130507970141470742) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 127556100358206) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 8855464059666025971736) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 8855355995265201438784) (lf 15235326147) (lf 15235326147)) (node (lf 1908841) (lf 16443113520) (lf 1908841) (lf 1908841)) (lf 3482023))) (node (node (node (lf 10268778629) (lf 1008905279020367883) (lf 10268778629) (lf 10268778629)) (node (lf 15637815463) (lf 8412535051706494795828) (lf 15637815463) (lf 15637815463)) (node (lf 1695823) (lf 1008926170412744794) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 8781532959386884407304) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1026932871938015243) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 98964503085108) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 1130514566271811592) (lf 66526426865689) (lf 66526426865689)) (node (lf 3482023) (lf 91270471270436) (lf 3482023) (lf 3482023))) (node (node (lf 119307817394313) (lf 810731502924365848) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576050203) (lf 981896874993221690) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958095064) (lf 1130522264061280282) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490121) (lf 130856380121176) (lf 3490121) (lf 3490121))) (node (node (lf 15100813471) (lf 8412526040109193527340) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289221) (lf 8486511185782886891584) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 16443441240) (lf 16712016103) (lf 16712016103)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 83571339624455) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 1116987273641410604) (lf 15235063971) (lf 15235063971)) (node (lf 7047094281) (lf 9150539935839179931724) (lf 7047094281) (lf 7047094281)) (node (lf 1957999) (lf 1130534361910591562) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 981884783653765174) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 8265006135112823734324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192721) (lf 8855473106447699329120) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007253) (lf 675621313334919188) (lf 2007253) (lf 2007253))) (node (node (lf 117108257235077) (lf 119856096591962) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 1130514566540247052) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 118758396592166) (lf 3326223) (lf 3326223))) (node (node (lf 10805797005) (lf 7527136356769936703512) (lf 10805797005) (lf 10805797005)) (node (lf 69823216672799) (lf 1117012562409111610) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474425541) (lf 1130507971080994852) (lf 128108474425541) (lf 128108474425541)) (lf 3244383))) (node (node (node (lf 1089541) (lf 1008900880973791243) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 8265096202707324796972) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416455883) (lf 1035940072937799756) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 76974940848136) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695903) (lf 125351036928007) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 8265096207105371308084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 1080989263351119972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307161192) (lf 7453250300183650320406) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615985504407) (lf 1080990361923141643) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 8486484158687564480566) (lf 1482805) (lf 1482805)) (node (lf 1810645) (lf 1130514567077117972) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 8781505956480817807402) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 8265096191712208519192) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 126452293746746) (lf 4362477601) (lf 4362477601)) (node (lf 15638257891) (lf 1130534359494672422) (lf 15638257891) (lf 15638257891)) (lf 3359083))) (node (node (node (lf 11074117765) (lf 98965375107124) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 9150620983040286703660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920055308) (lf 9150611997831264501844) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192074417) (lf 107761266884616) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456909) (lf 1008911878976176192) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 9150593965840568942644) (lf 4228243499) (lf 4228243499)) (node (lf 2023641) (lf 1130491476527284232) (lf 2023641) (lf 2023641)) (node (lf 69826438225983) (lf 10335420442) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945329673) (lf 8412490000317058220056) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 1116992771602710582) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321375) (lf 1130525562327777302) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 118760409858116) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 1035911485635477528) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 8486457142587358347328) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 134701986218032) (lf 66528037642343) (lf 66528037642343)) (lf 3252619))) (node (node (node (lf 106507) (lf 1026919680415924276) (lf 106507) (lf 106507)) (node (lf 15637717129) (lf 9150404814656219037748) (lf 15637717129) (lf 15637717129)) (node (lf 6375989323) (lf 1026940568922259546) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 84671790792716) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 112159515033676) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 864791188308705334) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901657) (lf 1130522262853320712) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 8560081973902582349860) (lf 3178761) (lf 3178761))) (node (node (lf 972861642219094152) (lf 819738698957897752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 483381) (lf 112157300195386) (lf 483381) (lf 483381)) (node (lf 123709823844512) (lf 1130493677161185312) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375437) (lf 882809985938522174) (lf 3375437) (lf 3375437))) (node (node (lf 10805780625) (lf 9150395803058917769260) (lf 10805780625) (lf 10805780625)) (node (lf 954875284410613892) (lf 1008911878103760960) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081641) (lf 16443572328) (lf 16712081641) (lf 16712081641)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561892663303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8265006130714777223212) (lf 12013887651) (lf 12013887651)) (node (lf 1477237858288304136) (lf 981896877409255500) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 62129856929839) (lf 134705744511056) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647185) (lf 1116992772475125814) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 8855301945472603127860) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 1117015860944126048) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 7969714097152671875092) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670933) (lf 1117015860944044039) (lf 14295670933) (lf 14295670933)) (node (lf 16174817457) (lf 864791192469504054) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956933029675210) (lf 1103509461450686476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 1044926379995037734) (lf 3211543) (lf 3211543))) (node (node (lf 14832378005) (lf 8412580072309605793816) (lf 14832378005) (lf 14832378005)) (node (lf 106115691372719) (lf 123152416636986) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074085041039229092) (lf 1103509463061299236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 1035922479140667403) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 981879283881033772) (lf 12148056197) (lf 12148056197)) (node (lf 927853687049044106) (lf 1080976069211586636) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317645164718) (lf 82472499068936) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 7114014731) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 9150539922645040398388) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 9150666050922397696102) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521933528) (lf 118757322850326) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159251) (lf 131948912394251) (lf 12282159251) (lf 12282159251)) (node (lf 99517816152213) (lf 1008906379203444790) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701915) (lf 1130488178931875862) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 11811815472) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 9150539907251877609496) (lf 4228112407) (lf 4228112407)) (node (lf 12953567392) (lf 1117024657037197370) (lf 12953567392) (lf 12953567392)) (node (lf 16577798375) (lf 1130511270018580522) (lf 16577798375) (lf 16577798375)) (lf 3506539))) (node (node (node (lf 13221798021) (lf 918833285130780683) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 9150666019036560490540) (lf 12282355879) (lf 12282355879)) (node (lf 121509793800333) (lf 9150621005030519259220) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990128) (lf 122054918258696) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1204243) (lf 105560230330375) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 9150611980239078457396) (lf 7449600047) (lf 7449600047)) (node (lf 2023575) (lf 1130496974085505032) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 104464342564896) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 6715425574329711493144) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161190) (lf 1008911876090232890) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 1130494776270176282) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 118760812511306) (lf 3391803) (lf 3391803))) (node (node (lf 53328528744465) (lf 1116976278928293912) (lf 53328528744465) (lf 53328528744465)) (node (lf 6778626117) (lf 954868682575216704) (lf 6778626117) (lf 6778626117)) (node (lf 7584161893) (lf 1103509463866605616) (lf 7584161893) (lf 7584161893)) (lf 3449251))) (node (node (node (lf 1155211) (lf 98965375500340) (lf 1155211) (lf 1155211)) (node (lf 1044931881714614408) (lf 954862082686664756) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14966972619) (lf 8855473103149164445786) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 93467883945996) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 112159515197516) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 1008906378532044854) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711950553) (lf 1130534357481406472) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 819738703521300504) (lf 50031738740763) (lf 50031738740763)) (node (lf 434221) (lf 1008922871206674490) (lf 434221) (lf 434221)) (node (lf 7181492323) (lf 16442982432) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 8781532989073698357310) (lf 3178833) (lf 3178833))) (node (node (lf 15100813457) (lf 819749697295401004) (lf 15100813457) (lf 15100813457)) (node (lf 1695939) (lf 1026926276613275712) (lf 1695939) (lf 1695939)) (node (lf 1630363545429098570) (lf 1130514569895690302) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810731499300257803)))) (node (node (node (node (lf 1597573) (lf 864785690750451723) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 8855301941074556616748) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 9150593979034708475980) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 1130525566756962392) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 112155286781959) (lf 1187979) (lf 1187979)) (node (lf 3020251173) (lf 8043699249423435006004) (lf 3020251173) (lf 3020251173)) (node (lf 1794259) (lf 1035953265735155812) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 9932767252) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 125351439925259) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 918834386655871030) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 1130491477332590612) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 107763548586026) (lf 3326231) (lf 3326231))) (node (node (lf 120957017735316) (lf 9150449835259330035736) (lf 120957017735316) (lf 120957017735316)) (node (lf 105565935550622) (lf 1035953265466703930) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 16443031590) (lf 1892455) (lf 1892455)) (lf 3375461))) (node (node (node (lf 2483200005) (lf 94567328989228) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 9150593961442522431532) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 8486511196778003169364) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 87970057289736) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 136347495383051) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 981883681927544884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 131949851967594) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905574121688) (lf 87971265249306) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 18143619768341) (lf 131949851967499) (lf 18143619768341) (lf 18143619768341)) (node (lf 134152566636692) (lf 8855464076158700388406) (lf 134152566636692) (lf 134152566636692)) (node (lf 12913153249393756454942) (lf 1130496975025029142) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 7231979457584931782704) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 8855446045267516456984) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 8043699256020504772672) (lf 5033730115) (lf 5033730115)) (node (lf 16577847527) (lf 1130525563669954602) (lf 16577847527) (lf 16577847527)) (lf 3375473))) (node (node (node (lf 1122313) (lf 954862086377865268) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 7084369478396991160372) (lf 11879637157) (lf 11879637157)) (node (lf 1062962225558880396) (lf 116556689129556) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 7453367386077380771848) (lf 974931) (lf 974931))) (node (node (lf 3422773267) (lf 105561572507659) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 9150620987438333214772) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 16845438984) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 122056528871456) (lf 3252619) (lf 3252619))) (node (node (lf 119307280507017) (lf 7822230218754297856024) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 1080969471201902650) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 1130507970409906202) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375433) (lf 15570108496) (lf 3375433) (lf 3375433))) (node (node (lf 10625756967207516225552) (lf 7527082324569524437036) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289283) (lf 981890278997311552) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835916005) (lf 16443277380) (lf 136904835916005) (lf 136904835916005)) (lf 3187075))) (node (node (node (lf 1155085) (lf 98964502642695) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1035926877187293236) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 119855224012890) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 107761535320076) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 116556688949259) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 1080963973643714614) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493337) (lf 1130491476795719692) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260685) (lf 8560262117887677497380) (lf 3260685) (lf 3260685))) (node (node (lf 10404369013426501148682) (lf 981868287690752024) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823350956091) (lf 1080980466318344250) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 137999447359520) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 8781695118660283990078) (lf 3424597) (lf 3424597))) (node (node (lf 8265006124671624741008) (lf 918828887084318764) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5973352517) (lf 1080969471202246720) (lf 5973352517) (lf 5973352517)) (node (lf 13355938164155175485482) (lf 1130531062570352702) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 864774695634010119))))) (node (node (node (node (node (lf 286727) (lf 1026904284635267079) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 1035922479140782124) (lf 11208532131) (lf 11208532131)) (node (lf 7046995977) (lf 8486457149184428113996) (lf 7046995977) (lf 7046995977)) (node (lf 15906676909) (lf 1130522267282505802) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758505101) (lf 864791188308672523) (lf 13758505101) (lf 13758505101)) (node (lf 90067113590792198824411146) (lf 7527136372163099492404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7584096337) (lf 9150612004428334268512) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056518695862450) (lf 130851279847436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957909) (lf 119856096428122) (lf 12147957909) (lf 12147957909)) (node (lf 12953460909) (lf 8043645207327418089526) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 16442818572) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 107763280150566) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 1080947480969297944) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705583) (lf 1035947767908483130) (lf 69823216705583) (lf 69823216705583)) (node (lf 1603338648727339044) (lf 1130500274499485732) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440987) (lf 999917870841004112) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 954857688331354156) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 8855355984270085161004) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385855918090) (lf 1026932873683042380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361578709332299202606) (lf 1130534363252768862) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433739) (lf 119852807700491) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 8855355988668131672116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1117018059967381604) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 720658409120333846) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856606773254) (lf 125352782102539) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 8855392018564662329398) (lf 12282388643) (lf 12282388643)) (node (lf 15101305037) (lf 16442884116) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 7231979454286396899370) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 8855355973274968883224) (lf 2214846491) (lf 2214846491)) (node (lf 4362592305) (lf 126450951569466) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798886) (lf 1130522264866586662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079))) (node (node (node (lf 11074084997) (lf 94567329153068) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 9150611975841031946284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12248998395249496195084) (lf 8486529211176512684116) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657386792259289136) (lf 93467615510536) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5436219409) (lf 954868679756480519) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 8486511179185817124916) (lf 4228259887) (lf 4228259887)) (node (lf 1777875) (lf 1130484879457419272) (lf 1777875) (lf 1777875)) (node (lf 2007261) (lf 104463939911706) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 7822194189957278826520) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512780695877238806) (lf 1080963973644107830) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195727) (lf 1130514567211335702) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 130854635290686) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 9150611964845915668504) (lf 14966579355) (lf 14966579355)) (node (lf 1663171) (lf 918839885556187200) (lf 1663171) (lf 1663171)) (node (lf 62129454243941) (lf 16845766704) (lf 62129454243941) (lf 62129454243941)) (lf 3506545))) (node (node (node (lf 10268844169) (lf 1008905281906409524) (lf 10268844169) (lf 10268844169)) (node (lf 15637733513) (lf 8486322028001467220020) (lf 15637733513) (lf 15637733513)) (node (lf 5436465227) (lf 8855446081551400173658) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 972852292208951304) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 1026932874555457612) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 9150666023434607001652) (lf 16040452263) (lf 16040452263)) (node (lf 8120967257) (lf 134699301863432) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 93469494558756) (lf 3514795) (lf 3514795))) (node (node (lf 720660063086346376) (lf 8855247886883911794712) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 32439015923739) (lf 1008918473160097850) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764448) (lf 1130525562596212762) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162443) (lf 127558247841886) (lf 3162443) (lf 3162443))) (node (node (lf 106113677910169) (lf 8486313016404165951532) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840311429) (lf 1008911876761583680) (lf 125907840311429) (lf 125907840311429)) (node (lf 136905372803301) (lf 16846094424) (lf 136905372803301) (lf 136905372803301)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 810742494416699403) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 94566456180780) (lf 11476983971) (lf 11476983971)) (node (lf 7047159817) (lf 954875279644983372) (lf 7047159817) (lf 7047159817)) (node (lf 62129856929895) (lf 134704670638160) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 13758734477) (lf 1008906381418037302) (lf 13758734477) (lf 13758734477)) (node (lf 95669055742090) (lf 8412580087702768582708) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553901350691461298487312) (lf 9150621011627589025888) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007221) (lf 7969669061156398088212) (lf 2007221) (lf 2007221))) (node (node (lf 117110136316053) (lf 1026943867054456839) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 864791191127326774) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610379350219) (lf 134699570298892) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 122056931524646) (lf 3195157) (lf 3195157))) (node (node (lf 10403094669) (lf 7822284261949826400280) (lf 10403094669) (lf 10403094669)) (node (lf 96111964126363120197550110) (lf 119855223881786) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 134701180911652) (lf 125909316706469) (lf 125909316706469)) (lf 3277151))) (node (node (node (lf 872488965) (lf 1008900883859898412) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 8855392013067104190508) (lf 12148121765) (lf 12148121765)) (node (lf 120410282221763) (lf 1080976068272013388) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235950) (lf 81372987424776) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695919) (lf 125351036928011) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 8412670159695316156468) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 1117018060370149476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161176) (lf 104463671476246) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671562903) (lf 1117019159478976523) (lf 10671562903) (lf 10671562903)) (node (lf 3557187621) (lf 981884781439172662) (lf 3557187621) (lf 3557187621)) (node (lf 1810637) (lf 137998642053140) (lf 1810637) (lf 1810637)) (node (lf 3309861) (lf 7969903260431649685546) (lf 3309861) (lf 3309861))) (node (node (lf 2080595991) (lf 8412670144302153367576) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 131948912394298) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643239) (lf 1130500274902138922) (lf 128108608643239) (lf 128108608643239)) (lf 3391851))) (node (node (node (lf 13221601413) (lf 864790088797028363) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1035922480751755308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 1026937271729553492) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057856689) (lf 111059801817096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715081) (lf 1026926274868150279) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 1008905281033994292) (lf 7449468971) (lf 7449468971)) (node (lf 1777815) (lf 1103472077786349576) (lf 1777815) (lf 1777815)) (node (lf 1720444884563640414) (lf 118757591285786) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48930482233353) (lf 8855211858086892765208) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322663) (lf 918839882200645690) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070927) (lf 1130534358420930582) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 122058944790596) (lf 3473717) (lf 3473717))) (node (node (lf 8191210140627843104918) (lf 1080947480969691160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 954868681233039424) (lf 15235375299) (lf 15235375299)) (node (lf 7584161895) (lf 138000521101360) (lf 7584161895) (lf 7584161895)) (lf 3375481))) (node (node (node (lf 221195) (lf 1035926877187244043) (lf 221195) (lf 221195)) (node (lf 15637815433) (lf 819754096684089396) (lf 15637815433) (lf 15637815433)) (node (lf 7449731147) (lf 9150612001129799385178) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 8560027917512914272268) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 1080976068271767563) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672337) (lf 918834384642457654) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272277) (lf 1130525561388253192) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 111061680865316) (lf 3211529) (lf 3211529))) (node (node (lf 972865490711134344) (lf 7084369463003828371480) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 483373) (lf 1080976068271767610) (lf 483373) (lf 483373)) (node (lf 1859683) (lf 1130494776672829472) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 7969876249829001691198) (lf 3391821) (lf 3391821))) (node (node (lf 12953329817) (lf 810742499382820908) (lf 12953329817) (lf 12953329817)) (node (lf 1026932878448541828) (lf 8486529200181396406336) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 16846225512) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 774702701744422919)))) (node (node (node (node (lf 1138821) (lf 94561892663307) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 8412580083304722071596) (lf 15235113123) (lf 15235113123)) (node (lf 1477237858288402440) (lf 8412724216084984234060) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 69826572574823) (lf 138004279394384) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385035) (lf 100064014286859) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 9150449850652492824628) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 9150666047623862812768) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 91269397528596) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 1117015860944044043) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686353) (lf 7822338321638029361206) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956933029675162) (lf 1130531059214909452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 96768432144426) (lf 3227927) (lf 3227927))) (node (node (lf 14832377997) (lf 8486367048604578218008) (lf 14832377997) (lf 14832377997)) (node (lf 106115691372703) (lf 1080987063388209210) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003056068993060733092) (lf 1130534359360454692) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 1035922481624170540) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 8412724198492798189612) (lf 15369412773) (lf 15369412773)) (node (lf 981897982156300426) (lf 8412697198885266473044) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 675614716265152520) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 9329000506) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 954862085505450036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 1080990362862747750) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437736) (lf 122055857782806) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282224791) (lf 136348770959466) (lf 12282224791) (lf 12282224791)) (node (lf 134152566751396) (lf 1008906380545622070) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825498701903) (lf 1130491477466808342) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 118759067680816) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 954846692342661144) (lf 6375596055) (lf 6375596055)) (node (lf 106115624206496) (lf 131949851967546) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638257831) (lf 1130514568553513002) (lf 15638257831) (lf 15638257831)) (lf 3244399))) (node (node (node (lf 73735) (lf 918833289358835764) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 1080958477025542188) (lf 15503581351) (lf 15503581351)) (node (lf 130305886822541) (lf 1035944470984310868) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124957360) (lf 127552476479496) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1543675923) (lf 105560230330379) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1026919679543509044) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621060246) (lf 1103478674856214536) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195139) (lf 107762877497376) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 810731499703140376) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107989974220161174) (lf 1026926274868150330) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018385) (lf 1130496975293464602) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 127556905664586) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293657) (lf 6715425585324827770924) (lf 53330676293657) (lf 53330676293657)) (node (lf 5167947781) (lf 8265123235300205346880) (lf 5167947781) (lf 5167947781)) (node (lf 8121032805) (lf 1130534360165761072) (lf 8121032805) (lf 8121032805)) (lf 3473785))) (node (node (node (lf 1269899) (lf 1080962874132037643) (lf 1269899) (lf 1269899)) (node (lf 127554490237064) (lf 981883680853540916) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040714443) (lf 9150621008329054142554) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8560054939110678544396) (lf 2023635) (lf 2023635))) (node (node (lf 10182836929063844724740) (lf 1035944469373550603) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 91882494649641645491191824) (lf 1026920777309962294) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272217) (lf 1130484879725854732) (lf 15101272217) (lf 15101272217)) (node (lf 3178765) (lf 130852890460196) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 864774695634288664) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 1026937269984591930) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 16845635616) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 8560199081786545356862) (lf 3342673) (lf 3342673))) (node (node (lf 15101075617) (lf 9150404810258172526636) (lf 15101075617) (lf 15101075617)) (node (lf 1892547) (lf 1035933474525855808) (lf 1892547) (lf 1892547)) (node (lf 1630363545429098538) (lf 138001460625470) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 83566776221703)))) (node (node (node (node (lf 1204363) (lf 864785695783780396) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 9150449846254446313516) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 8486529206778466173004) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 1103509466550960216) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 112155286781963) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 8265060178308352278580) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 8855473108646722584676) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 118757188632596) (lf 2040055) (lf 2040055))) (node (node (lf 84022336846697872777953286) (lf 1080989262411497483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 918834387998048310) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 1130493676355878932) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 11409162282) (lf 3490073) (lf 3490073))) (node (node (lf 120957017735308) (lf 864774699795087384) (lf 120957017735308) (lf 120957017735308)) (node (lf 105565935485086) (lf 125351439925306) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029942616103) (lf 16845684774) (lf 61029942616103) (lf 61029942616103)) (lf 3391845))) (node (node (node (lf 4630683653) (lf 1080958476085461003) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 1008900882987483180) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 1008922871877861460) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 720650712538939400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 136348770959418) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 8855419039062914973748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 136347898544234) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 90170288537626) (lf 2056411) (lf 2056411))) (node (node (lf 13745439023113) (lf 136348771008632) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 9150611981338590085174) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 1130500273559961622) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 107764890763326) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 9150593950447406153752) (lf 12819112095) (lf 12819112095)) (node (lf 1614019) (lf 8412634137495366893632) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1103509463463952426) (lf 16040911015) (lf 16040911015)) (lf 3408241))) (node (node (node (lf 1677860873) (lf 981883680853491723) (lf 1677860873) (lf 1677860873)) (node (lf 11208532105) (lf 7527091336166825705524) (lf 11208532105) (lf 11208532105)) (node (lf 1062970472097464460) (lf 1080980467258097748) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974899) (lf 882780299124572168) (lf 974899) (lf 974899))) (node (node (lf 5570256915) (lf 981896878281670732) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 1035926878798266420) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 1130507969201946632) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 127554087092256) (lf 3293443) (lf 3293443))) (node (node (lf 88520954912905) (lf 8264952076524132401176) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341803) (lf 1116998268757737530) (lf 4228341803) (lf 4228341803)) (node (lf 1585320401457315872) (lf 1130511268944838682) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408201) (lf 15972810832) (lf 3408201) (lf 3408201))) (node (node (lf 87046201075363972919787536) (lf 7822230229749414133804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 8855419045659984740416) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 16845979722) (lf 15638257893) (lf 15638257893)) (lf 3219847))) (node (node (node (lf 9887652990688889487364) (lf 98964502642699) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 58827026571307) (lf 98963160514612) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583965263) (lf 1080983765792981082) (lf 7583965263) (lf 7583965263)) (node (lf 2056371) (lf 111060070252556) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235091) (lf 1008926169741606923) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 1116992771199549494) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930329) (lf 1130493675819008012) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293453) (lf 93469628776486) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 1008889885857628184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 1117009263874179130) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 1130525562998865952) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 909834882237677636) (lf 3473749) (lf 3473749))) (node (node (lf 1335331) (lf 954857684640153644) (lf 1335331) (lf 1335331)) (node (lf 7047094341) (lf 105561572851776) (lf 7047094341) (lf 7047094341)) (node (lf 16175177957) (lf 1130534361105285182) (lf 16175177957) (lf 16175177957)) (lf 918817891967762439))))))
set_option maxRecDepth 524288 in
private def p34059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368c704805b216e11c40d987350dba1c1c04d80c71c09433638187dd0ded430e03c82e1051e430c83f50cb81720a8c17a50c9975a18445d350c78d86431c034815902aa0672863c6c3008601140d046e381361b8c38650c58e0e026a861c07505c20a3c1568270a17f07fc14950b7840a0922848c67f0ce60d641dc839aa07b00941494e17831a35ca6c8c1f70aa5057e022815e94af01dc81e474b9be60b943a5907f217e42440d2839f074609646e383a5059e01c4684829b0d82195452b863f0c7a385c13090b71b21295e5258a5714a142466f990bf0e9641fc82182e5212206fc1cf83a3069a09646e38d09074a1afc14d90c108ca11ac23890c3016207ec2a98e12a187211c41e861d106d295e30e8a56a1230b941dc839b073e0cfc1a681cd038a371c16780711a120a6c05c8deb1a8611c402c809b0e061b543a182f50c7a42441338deea18301c414d80b9000d42fe3a5907f208636c285ec717023d42ee7ec8d60a1730184001811e85ef0bdc04d50b7817200e4859c07f05e2426637c908f8fbe1d123a5d09905ca01d48478df30e9606940e681c9038a06fc1dc839b067e097c6a190b31b8d42d6851809aa16742a484850b18f9a1c5a856cc0117fa18745fc50a38e2e426e3e68706a123337402c82c9017e35dc6ad909b0286036c3848fd3023d1d2e1729091213201d48478df3073e0e8c05883a507720d340c690a3052a42b217bc70b05ee1b86370874aa15b42b423c90afa15e359c0db8d34a15f06bc0d98d4ca15b371c8548465000e097c852400785921afc17890390e86001c02c86d51a7a1cec7ec8289215717c46a350a980de01c46ab50a5818e02fc67450a3840e013403a86c10cfe19f433d866b0122064c19c80f104823f3c13083df0b2542661728075211e37cc84c839f07460e941a69091077202c40c690a31b62350c6e38d5b059e06bc85250a78c3a279a852c06f08ca016481c80c71bc5428e6e390a19b160a5c6d8509f8fba1c4a84ccd8b2132371a835c05920d5427602c8033017a050c81ac061013640d437650999be60b9403a908f1b6206fc0e481cd034a0a5c84c80c3018e35f284cc2cf00e242643a186d50e06426e6a18deb00b211c404d5099859e0bd484bc63f1bc542561cd9093874606fc1dc5091813e032c815508f841e0a4a846c33f074a420a845cfd705e14226162805b013640e438383a50dba0e6c39a833f048d421e1d2833f0735415682a8730a10b0b941ac508385e23f5c12350818fba1cc283fc6c105760afc03c82e120f541f615f907b84120a4a83cc7210fbe1c1283bc1bf20eb0b6c1d7839ea0e71c9c0ed506781b60164833506f818641ba838c39f01620e94232906f83b2026c81a8726a0db1b543768060a0d7036c834c09b20cf1c1c832c6dd20c71c5c0905061838a408282fc0e102714176123905b8e321ee439b5059823e018482bc71320ab1f74376470f8fbe1c3a829c7e50f9141460619038a08701e4821504f808641360ac80689f9301ec7e4504b8e36081412386e10e7141263f387af8fc21eba823c0c503b1411639c809b0dc21c2a81ec6bf2079410e170828ea08301dc81e503f840a091a81ec0e9031140ce8198e1aa07707bc034503985e240de04d8743206b1f7438150338d7e031c17887430daa1c0c04d8467205d40c635f846d205f3f6470647c3813e02841d146e58dca1f0a816c0a101a240ae1dc839ea053032403450278d221b44812cf970d55408e11b8336a0431afc80fc0770311407626b84791f593e6e3488f9aa03719f4339839d87f611e426b439b873a02ac1cd501985d218dc80bc0ad073d3f8e3608753862a1962374c4e7090e17647f146b98dd21d4a109c68d09e21ae2108c21104261a1a7f4c52f1fd14056243855ca02712b4373c7810d5e1b9c3ec46eb8dd61f8a808c13106b1403e0438462a01b1a4c2e886aaa0171a4436950098fa21d363f0874ca00f1a3c80346eb8dd61f3c357500786420ce2802ca1706d62812801c6a10f05400634485ed0d6d178634485e09fff1a443574ffd9f9a00aa7fdc77d09593fe634c86d28ea31f943a84ff78aba1dec3f087949feb04240ce4ff38d1a1254279852d021212fa3c1c6890d711df63ea877c8e3f1b9c38f47798ef21ad63f287828bc3178435a4ff183ee15b27f7cfeb0d0d0c661db830586320c140584fed8c921b2a7f5c025004e16027f4c1f3010e067a7f3c2df05193f9636786430fc61f943de4fe38d563f862ae8fdf8fa61f543cb4fdd8032009c1f64fdb878e3eca7ecc07b08e60f1c21c43378d1e0cda7ebc7310fba1d0a7eac6a307f5057e067815f00d13f4e3dc87189fa30fec2d685b50d0d3f3e054802a9f9b082c10686869f971a8c23983fa9f9311d421c4fc78c0218245224fc588fa02c27e1c52708bd3f0633a868109ad3efe34e86ba9f7b119c2474fbb819e05940344fb98a4e118a7dbc6090d951af634486bc9f6b034c18d4fb380f611cc2194fb199ca14146774faf8d1e08dc2cd4fad877e0fea7d5c23f045a00aa7d4c69509d61aba7d3c6090cfa19bc7d2c52f0d953e8e35685871f431f443cfc7e10f3d3e7e29386ca9f3b1a1433b825906b13e6e3568f998da23e5e3e78f958fca1f8a7c9c6950d5d3e4624c849b00553e3e309861501353e3610782df04b53e2e24184871839) (ReplayFast.packedGroup 6 0x19cc3608a5306160c1c65e839b073e07140e48ca906b1290e88e866b0cfe19ec33986c1223e3574521830b060e449c894837d197a0d54654c25d04ca09646b485951966171c6545129a23a447c6ae8a43060e449c17d830b0cfe19cc894825906a944a63178d911ad5290e88f8d5d223a19ac33f867b0ce61b04529837d070a286c4fa831514a20d5412e826504b235a42ca8a490b8e290a893d12706f20e145ff512796920df4587511f94ae447433f867306ae447c1838a53224e27d288fc67f0ce60d5c88e911f161e2ffc893c3851bb5447e33f867306ae44746ed837d06f22d2288ec67f0ce62ecc504830705f62d6c88e8d5b14ae0d5c88f51258b86448e23d8632a23b0e7c0e28d5a9fc719fc339836f17663f8c88e91071ab6295c88981c5073e0d6418a8259175e2e9c3179104a23b3f8c1b7911d1ab544861c08afaa23b2ecc33f867314ae0d5c57d9121223a2d6a890c8b70d7e2e245d986c30d820ed41808315062606ec5d7818d016207dc5ca85351bd611d422f8de3090a2db27f1c36f1fc6356c52b8bb30cfe19cc1d9835716b6447e57d911d8702376a88dc1f7076d3f8e7f18d5aa23307241ac4fe3852a410c7f18dc6a22f426c6fa51159bea11bc6ff510f80ee443a889d107222307141d1510f85220a3c01280ab204144360ff8290a21717247d14a578386295a884c02f0062342c0c78d2aa20f0ba416d82eea20b185c6f94fe3838a295c33f867305d60bbc17483a3073e0d6412c83b90c5e06347f1826119fd33de0a1813f1a3a063467b47e38fca1f8c80551039aae17c46b0502d813e033c8164fb19f62332a880c485083a381287cc6c108fa1964319509585d60bbc174909521f20bac17782e90cfe19cc1ac81c9073e0ee423d86370b6209e413980cf21ff056487ec04700d143ee23e8552a1f30bac87ac2ef05d243d41dc81bf0746096487bc47b0c6d43d61cd8259203143ce05690f18c6e18cc877c5e30cb143b623690c2a1d7038c8304d1f9a3e04f469c50e985d60bba873cd7b0352351a51aca351a6a069c69b50d9834a35c40d381a91aae295c69e473b8fba1cea67fd0d919fe340a872c6bf21c73f646db508980f20b841478293052a07fc84450e18f9a1cd286fcd3d1a46335486ec13f023d436e05f80b919894366151829b1b09435e39590d58f9a1bc2869c6bf1fb23392827c05b209d43460a181d8a19f1afc23790c39fb2368a36ec0590db90bbe35f8fd905dd4306063809a85df0bbc6ef50ad97520db456d50a5815a0e8a84dc6bf1fb1424606180bf199936465fb90ad0c2e2ffa36ec09b0e0e1b7438b8126946b06a40d78d508b471cf484782f485df0bbc6a1874b05de424431280af037e19cc33f83590736168c0db86bf1b2237aa2d1c74b05de424431282e10ce619fc1ac839b074a37cc2378dc71b624304684818d1ab637cc3a582ef212218941708db10be228d423780731b8e0b2436086551bc6031c31f85a299ff0a5c67f505396922d1c30b8b42a09f00c403046258cfe19cc0df835907450bbe3a5862505dd40de3ef86f8a05740dc17a4a358e96367a177c2ef0f6f1afc36acfd91bbd168e102805b0d7e31ec5d785a302ea1b5404d87430e0e0be436e83a50e6a0e6c36cc33f207d0bbe3db81c914ae371c6f986c30d821afc2f882ef09a6359c179865518f632f429a8c93099e1592179c63f1ac50bbe6f987b705de1d2c17985f10db2134c6d446d98d821afc2828c7d0c2e195463d42f39be61edc0e48a5721520bbc6e3829905e5168e381873b013605d414545a19f2a1e72283c4d31c250d9e2698d1285e7167c2d085a3040a016c2f882c90d821afc144873b0e7a1b5436c87430e6640fc19f839b074a0bcc30b8a5318fa2ecc15c82330a0e0d9c10d8ca90b0e199c829879c920b0d8c5c447b78392295c85482ef1be6371c164874b0d7e36646ab805b1fb2134c4828db71b7a11bc0d9850501361c0c38287070daa1b6436e87430ed21cd43db8247067e0e6c1d282f90c2e183c63e47b78d7e3f646db846f0d82004c214860f0c3a195463f42ef8392295c6f98dc705921d2c35f8fd909a60bbc3128d991b7a355c6db84710f6d241605980c3017e02e46b88cd5209e340a3dbc1c909a636f428281b300e6016c52b87b7013602cc05f90c719a91ede039805b0e0a1c1c36c86dd0e421cd4124800f02f5189603c82e1051e0a4c861822304e641fc0e486c100860324136806905720564170902a85df07242698a571be6371c164874b05de18942f889051aaa1edc6d4490580e2016c10290b705121ccc3ef873c8f6f37cc3a58dc703920bbc31285f108de09f403882c90d821afc33d8673036614144828c73146a170c15c826d214a026c38386dd1b3e1cd485b462580e2072426986bf1fb2295c6b08da31c1206cc1028471211202cc06180bf017235ec672904f1a190bbe03884d30d7e3f6452b82c90c4a18fc17787b71ac2368c70481b300b642dc23890449267426c39a47b78d7e17c470987b700b6434448247b788de384c03887b70dba1cd485b8da4925307dc1dc47b78e0e026c0d98d628c4b134c52b82c9219e11bc2f886250f6e1b7439a89291b52016c85b49298d821afc49986530bc624a48698c7292671afc4998c7b21a742dc868c5051aa9433e03884d30d7e3f6452b82c91ac2)) (q (ReplayFast.packedGroup 6 0x3684889837b083e026a001c1a5015a02ac05286bf038a071c0dd8097226e0dfc001915f1b4236a46b79189231e36648878293052a00a421c8da300e642f41d58d9b230645ac3dc8d010dfa01fa85ec1432312457c0ec91390e5a45743dc8d210dfa063c03f8d00800702b40559159232242d48c08002a16b1afc038807321c5000e8ac837f226e06ec0e281a500ae42d46d98d71017a050c8cf809b0e0e466c3e680032179467e8ac80ad01560b5485c8dc2a33744dc0dd91591ae2050c05e906ca16b44dc0dd90b5232f050c6bb50b5a32e0dfc89b81c5034a015c8cd80032212047c16690b4a06b015c81a519d859a0b0c6e4519b838a069405680ab00ae465c836809b23330b3416790b91bfd41b602b906c99fb33f40c78d1ca32f06ec8cac0bd232703046be5191838e37aa1bfc1c706fe37aa36ac0ad015611bc85c8e2686ff44dc04b81bb038a069405680ab014a015c35f86d522be36846b7814321da46248c78d99221e0a4c14a80290872368c039837f0fbe1be403f8d0122d6366c1d582c720710dfe382872901360dfc0ec518f812e46248769137037635bc0a181c51b42457c0d2805700e20b3481a5189805e00c4680818f1a4143b635f90ec8dab02b405586d5230311c485c9030a2fb0b546e1509d87560be236ac6bf213a1b5289dcfd91be942768ac8173148642742f88db0a13b0cfc84e913b0b7e37ca89dc0ad0156096c31b82071b2d42760399159226e06ec0e281a5015a02ac85c8dff1b06370c166909ca26f295c6a150bf815a02ac85cc5bf0c6d3e3e05680ab0b6618da04bc1bb038e071452b81a50156015c04b8f8f1a6e35146a680bd05a245f485c918101361c1c3e687350156029481f8247217e34f285cca57038a3e3c6a282d1037634dc05e80970cfe19cc121835d02e6290c02b83b71a7e0eac443912c9f1f06ec02e8f8f217202f48488d72a173025c0dd81c714ae069402b918905a2416489b81431a3a35fc0c78cfd00da416c39c87912275416e05580a5207e091c85f8d70a0b3015c85c87910e72091c007800520b13e3e04b81bb038e069405580a500ae4624168905b1f1e35fc0a190b90f221ce481f8247231b42fc6de50b980ae1bd438d90b8a0b746241688097037606940558057017a02d467e818f22d634746b8813f01ae40fc82d811e9f1f46241688097034a02b405580571f1e1ee43848737048e0934006859d013618dc8c5c47120613e3e8c482d1012e295c0e2867f0ce6090c1ae8173148606ec0d280ad0156015c8c1918b112e463418586331696360c3078f8f126724cc126518d9602443c4fc82811ae1462e0dd80ad01561b346c186331b0210346be5189812e07140dd81a500ae44246bc80bd0286018437687dd0e2604926c0cd810c9a360a8c3c6bf16620df457951859fb235ea8c1c719034a015c0a181249a37026c1c987090f721d6204bc09702e6290c0dd81c514ae015c69b8d45017a0b4468d83b722f20eac8968899070a2372896ca57037634dc0e28d450756071c6a6917d034a02ac04d90390e060a543ee910f0e8634f417c82810c7244b45b04d1b94ae071c6a6917d038a351416881bb1a6e02f40d280ad0156029402b86bf2302026c38187dd0dee346c67c802f010210ec21b8d47087e3522836d06d0e05346e52b81c71a9a45f40e28d4505a206ec69b80bd034a015c055918101361c0c3ee86ed031e346c018814900c14606038806d1a7a45ac67c517d8d7e11b47ec8d46812f06ec0e280ab00ae0d048848d79017a050c03086ed0dde1f743ef87030e261be48be8097058a0b2c6e48db3221e45ac14a807f1a1545f60e281bb1af2050c0d2805722fa34ac06b8120a2ff11b404d517d838a06ec6bc80bd038e37ec0d28057031e342c036809b22f711b488b51799b920d0469f517785b644428bad11316b51d063c88740a2e7361c6d7917180f241ea8b7d16f1ad50a9e10482a6a2df0d946e1516d84120aea8b5c07505520a3a8b4c64d0c65459e866809aa2cb1c1404d516386ca41e604d907902f1458616e8650a2bf02f405a8d6f031a34028aec0d901ae355452b8d3aa2b736bc1b28dc8a2b301e416f42a780f20a9c1485137827e44da8abd0d703b1449633d86732249455609f8d28a2a7435437d515181b6047a8a7c2db073d4536635841d183d452e0388286a2930dc48a3c36b14fd45160a681471a35450e16b8292a2830db489fc37116b544f652b867f0ce6059c8758356a2771c2c04d846d213635ea3aac7e10ea944e602b80bd0352076408f90b10e5533de361902101c6068c03e8a5719ee346c89bc1491a6d44d63bb875b0e0144ce29a86e8a26341dc6ac46e38dc61dda16fc20f05be0a4a897c7910dbd44b652b80ad038e18cc6a686cd1a9d44ae02181a2a253124c2729012a24f1a4435647858fc21e123e9c7d50fa54486385809aa23f357452b8d44a20b350c529ca571ab51dee3f0877a9487290c5298d5b220a376a88ec2931b65441652b911d220a19fc3398356a23b19fc339835722270e948939121176544161d990f5a24e2d6a7f1c05b207e091c85f8d5694a7290c52990951ab132a639a824694a719fc3398a57222643d41ac4a439fc619fc3398a43220e294c6ad8a57222607141cf8359060e0c5412c8a510c5e44145244a539486441c335867f0cf6) (ReplayFast.packedGroup 6 0x37ec6b385331b7a0d94654846f1a0132a62998dbd040a000c6b3806f034a015c35f809b0e0a1f7c39e828b0eaf17c468045338006359c03781a5015a02ac05280570d7e0a4c01481ff087238242378b0686ff1edc04b81bd03921afc1bf83b70a6632a43ab8d1b1ade36846d18d9b0d9a3f8a68dcd1b039206f41db80ab014a1afc0ff820121c60a4c8b986cd1ae236dc7f1c3ab0a0a2f8268dc471034a015c037809b0e121ee43c787070f9a1cd438187dd0e8607240de83b70e62091c19f90450d9a346c7f18d7b0a0a1caa822c471034a02ac0528df51b663724282828f052a0bd430b85429a371b347f183ab1a361caa7f1c06f08e21afc5f0918f1a3714146e54ca9812e07240de83b708e2000c0d280ab014a35546ae8d511ab2355c36683ab052623740ff918e8a67025c0e481bd06fe0edc2388003034a01c42998d551aba35446ac82050756463a1bfc4710f6e000c35f837f148635546548fd9220532a600181a5015a02ac0528057052645ac01481ff19f601b4583c731120b16741fd437f88e21edc0d2805700de026c29987570e121ee43c787030fba1bdc04b81c90156029458386cd120a14146db828f22d60a541bf8d0c960f01bc05580a51b660a3c8b5829506fe342a482c1a50a850d861b08b8e8eaf02b405580a50d7e106c21c802905264392299c4710f6e069402b806f01361c243dc8759012e06f40e486bf1fb2069435f8757120a14cc6fa49058d9a0d941d483908eaf1afc3ab8d78912f17c45c447b7812e06f48ca47579af60d942f8850517111cc68228248812f025c6a145338a0a0e4e2f8890483d302b405591688237025c0e58d42812f19fc339811b012e367c299915d06ee0d740f483410726036c16883770236000c0d280570eae073c6f5919b0402457a29dc6bf08de46120f4c0971b3e14cc8ae8341023619fc339837706ba0e4c1688057017e14ec0f487570e62389a3abc341160e0e4a398c06f05a21afc3988dbd06ca2bcc5808ca915f51cc60d280ad0156029435f8293051e00a414a8439207211bc70441e980ae0b441a080bf0a760e4c0378003034a02ac052889703d21cc436684711a351cc6819916f052a0a3a29dc0ad015618dc319859d0c72461c126439385a2000c0d280ad0156029429d8fe30e621cd43ee87cd0e861d5c1c986cd1ad618cc31c87b71ab202fc17c47b7815a02ac31980030c9a1eda8cdc0ab03d20d948b98db1054e362a0f4c6bf03d22bca8aed15d1bb546462f88db2a31f0b4c02b80bf01361c0c38387dd0f9a1d0c39a82f9049218e4307859d1b21461e7eb82f8a2bb02ac08d80970c4a35da89bc2931ae1365e30682ee8a67025c08d8003015614cc88e8d971aba18946a8511d838207346bc4d978156046c04b85331b2e0e946cf80ad014a44dc8ae9187058a0b2c169911d22f1461e06d806f034a015c35f8df7018211a404d87050fbe1c847ec8df5230714140bd51818fc21f2e3e58666a2bb438c06d81a500ae45748afd067048d457605680ab014a0b1416582d31b9244766d98dff223a0a3a89bcd9f012e046c05680ab0c4a0e6c19f8897058a0b2c1698d731ae2360c821911d861618ca833c7390f221c6c0934d979bf618946bf45339b3e025c08d80030cfe19cc1bb835d0a6614ec5838dea9ad3082415f4ca9834a1afc654824d0e721e44385809b083e34067ec8e08995302b4055859d0c3a18dc7134b0786820b440e0889781b6069402b81270e321ee439b905a8a77359c0e08d508a670d041688003015a02ac299853b0d9a35ac31b85b10f6f35a42068d628a77225c00181a500ae1afc7ec8d6108da14ec04d86dd0e0e003c3e68ca88a77000c0608d628a670ddc08d80030a62073c8c381a500de036c0f4837d03c207944ba8b370a66017c36e41e981b601bc0d28b010a7614d436e8af503d2017c4b6472b8d7e461c1bc8381171d092e35f8b0717c20e145a94097812e367c125833f073607441dc81cd028602f400181a500ae356c6f580db0e56362c88e83828e57000c6ad806f028602f40d28057054e36c483382cb013611b43db438380ae365a04bc0970286000c1c18d010e563572680c1a5070634040a180bd05a24162680c3830006025c0a18d550e57036c89c438f86ca0e3a1c1c0970e56368489b8d010006355404b8143017a069405580a500ae0764832872d07060d943dc8d990e920a3c8b5829505e2366a89bc0031aaa01bc04b8143017a069405580a500ae0764832872d06ca1ee46cc86fd217b0a3c14a837ea0cb036c03790bc8e57000c0a180bd034a015c1a08d5d01b61cac0ec4097874a025c8328d9ea23b1bb43ee87130241438e05580a503fe081488e506580060cfc1cd83411aba036c0a180bd034a015c87181db0e57419439550e383a2000c19f839b0682046c0e790e3099237e2871c55b1bed42f60bc90650e45365e019806086ff00bc03f437b9b860a9c6cb4097812e092e36181d10006067c02b8143034a0dec8a887130fba1bb438c87b90e6e050c05e81a5015a02ac02b905900c20b1416582d3000a00cc8b9824b22d6167431b8dc286f7050c05e8003034a02ac82c82c5059635648b58d56812f000c0a180bd0236069402b86bf1aaa01bc06d91510e321c5c3dc87cd0e121c8c0bc817b218601bc0d2867f0ce614146d481cd06ba))) (q (q (ReplayFast.packedGroup 6 0x7246f98003012e456485481a500ae026c38287df0ed2001c35f91691fb244e400880db20ca351a89ccd770006025c8ac90a9034a015c04d87070f9a1c5c89c5169812e43d68ac8db0a1571c143ef87690e4242a40d286bf02fa05ec00890ab06ca37fc7ec90651be942ae38487b90f1e36cc6b88dbd1b861b3429f85591b711c36386809a800f000c04b91592152069405680ab00ae1afc00381bd037e07048c28d9323061b541b2809b0e0a1f7c3908fd920d714ec06d81788a7735342828d4682ef389c282902e800f025c0d280ad01561afc00381cd0396364c0bb906b1fb242e488a8365210e364429d50879a9e11bc6a34d9180ae3642835d15921721d5a6c9d19922b236cc85c8f8e82ef001c0e58003012e456485481a5015a02ac02b86bf01361c143ef87210e7a3f6485c903302ee05e400780db051642ac6a74177800e40cc38387cd0e2e073429881a502ee0d946c98d78a0671c1c3e687170e061f7439381cd012e45646d990331ae114ee29d8d829a03119c70d4757a1ca11bc6e143919f1e45a2003c003012e456485481a500ae460c36a8007039e046c6f982cf01361c0c38387dd0f9a1c9c38b83911a9a421c6bf4391812e45648c18003000e046c6f982cf0daa42a40d286bf0a0a3f646bd8d47028641aa003c0970daa45648c180032152069402b86bf039246141b282cd01361c143ef87210e7a046c0bc800f050e0a2c14a80070eae389a003c003012e456485481a500ae026c38587910f761c243dc8759000e027c055866b0cf61b04282902f0d9a0e441d2831b04ba099487a86390b2a189c2e58ba48dab02b405586bf2172462c36a8d00a05f1afc81751858d7e37ec7ec85051be9460e87285051b7945f62f88df4a2f7036c69e51699b660b3c6ff4d93a22e364a843c14303b2421c8a85139a22e350a88ec6cd0a85445e02b8143024143d61328deea1db025c8ac8003213b290c8818d6aa0cb17c421450338006025c8ac8d57034a015c0e58d3d02864544832837903b13e3e166917c9b23050c832437f8be20a2c007817885ef0b341b28011002605fc210828a800f371c04b80ad01561b040038f8f0c65001e17b8003012e456485481a500ae1d2c6548007223a35e46ae8dff1b6637ec0de853b1a8a026c06d8705222e1f7c282872106c605fa003c37f012e45643a582f7000637cc29d80071aa235c41db836516c22d6c2f88d908a7711bc29d4007838237cc00386cd1bd5001e001809722b242a43a58ca9034a015c04d87090f721d641bf8391037a37cc6d88003012e456485481a506ca290c140800686ff015c001809705ee1d2c8ac8ca9074e0dfa6c8c6bf0d9a1bc40e091848de31afc680453b8d7e14ec23881c11a010dfe8ac90a9034a44746bc8d5d1bf606f48bd8d450136036c38287df0e42460c88b42f7812e02b4055837f0c661d2c378837f012e02b405586330e9607441db82f71b22456465480032152069402b90330006025c8ac90a9034a015c81c86130c322ffa6c8c0ad015618cc04b91591b2237fc6d9863d052e37f41308d8c9b230bb405680ab0c66025c8ac8003213a2d6c87a916f04b2364284ec2ed015a02ac319909d16c242fe3088df2a13b025c8ac82811b610bde0e88097015a02ac1bf86330e960edc8ac80030d7e0bdc3788c0117be2d745fe82811b86355c6d986cd02ee0e146de81cb1a7a40c60a191388de30eac6ed42f7812e456405680ab06fe18cc3a58ca903a20edc00181a500ae1bc485482f718022d745fe862122de37fa378c3ab1bfe1bc423791168de3000c04b91592152069402b902a86ff025c8ac86c106fe42fc3a58653195240c43784d939bf6072c6a246f18c72025c8ac8d9300ae00cc03086f10f9a1d1c17a909d052e36ca6c9c09722b2000c0d280571b26072c8768d391b1a354c6c2836520c943b613080969b2709846c950bf812e1b047c750458e06026a818d031039637aa818c1431a850dfe04b86c106fe11c48188f8f9f1e19621bfc6390006025c8ac90a9034a015c360811b0e96194c654915904c20dfa654d19d058e36ca1bfc09b20561c0c3ee8743213a36cc14b8d8c823742fc04bc003034a02b405580570236025c0e481bd06fe18cc31c8ca9208a35546b78da11b5243b403780bd01361c0c3ee874322d242746cd5169a08a0dfc0f48dab081a3692822cca9015a02ac1bf86370b3a025c0de811b0006015c8228d671afe01bc05e9169230f1afc70991739fb2119c7045169834a026c38387cd0e6a02ac0528731216e4632822cca9015a02ac1bf86370b3a025c0de8003034a029402b86bf208a354405e915d22be0a4c01481ff08721cc40398d60a2bf42a46ab82050e61457635f846d2175411665480ad01560dfc31b859d012e06f40d280570d7e01bc822913723261cc42369184a26f02ac05281ff040a44da822c06f195202b4055837f0c6e16740d280a500ae1afc05e8fd9208a07fc00782050526439423685050136438e38287df0e4205ea822c73108d23f8e2368e049a370d945c14ca9815a02ac1bf8633012e07240528ca905a20b141658db30f6e3722654c0ad01560dfc3198097039202946d082cd058e36646cd87b786160a3a1bfc09703920dfc299c53305a60b546d045339b5a0b446ff437f9be61edc04b81c90236000c35f837f1b52) (ReplayFast.packedGroup 6 0x1da41bf8e1da0ca108c6d9843f1fae342a6ffc6cd1c11365e36186bf0d82365c366853f0902108c60a90e51fae117a6cbce091b7a108c7eb843f1a25360e02b809508f6119403781b10a66026c68d87090f721e3c6c1840b03621194819911d1a9a133c70e4d838d7e36a46d683618d9a0d8268dc7050fbe1c840d8809500de0dec1b2817c8b671b0c2b480950d7e389c6c1837b0ab2346a1bfc01102f502561bf8dff012a43246cb91ad237a0b943a585b30c6d46b68db86bf012a000c864855306fe46b288ac6c32389365e8e191151b2e445404a8003219246fa88ad1c30c1a0dfc35f91c11fb244528e1d1b70d7e025400190c90aa60dfc6f991ad237246f61bf91b71bed46b636191ad238946de864837f236e463c6f9846b23861d2c6e482c92379470e86480950d7e000c2a991b70d860b648e19077238b13242b651c3a19246dc8c78df308d6364c8de51b7812a000c86491b71be611ac8e091bf05dd470629991bca37f1afc2a986c30cfe19cc16d9077074615b42658358a37b02541bf806f00ae46ee26984c91a8a37e406d81af028e41a28dbc09506fe43248da91b723731b0417490f0a36f02541bf84c9081637e28dac6bf0006154c36182dd099218cc2b6864d20ee46ce2068dfca3371b048cd51b182e6069c51a8d79235f0d341d151ada0ee37da8d5c6bf235301ec21c45078c722ecc30b8506a19311e404a4507a1922ea21bfc09500060dfc05980bf016a03046e7917b06ca344403a84792326426c283519f868217c457d450786ee14c433f86731c0a141c8d08da506ba0d048d18afb0be2386a8c9c2d9016145ee6888fd71b7134666e18fd71a31444e360846b233640ba1bfc6bf1fb20dfa708c07b0d7e10e41e084370d820b6405880cd1f710dfe8c981b1012a0dfc2328e1109a613246a38e07028e444c8c78e0d08d63812889cd47059a45ec6d14e11812a464c1bf846506ca11bc233841f1c22463c70d4e11916e1afc00184650aa60ddc33f86731c22468c8cf8dad09a60d041ae8afa9c230ddc298867f0ce6134c264835d22262d6c1db81f9130a46840a38e10a3470b748ca437fa3260b340d8809500de015c04d87050e0e1f7c3e687210e7a1c5c8d1837f09a6351c06d84c90242051c70351a3a3260b3403781b100ae026c38387cd0e2e025423c91a72352369c8d1903309a6351a8d4c2e70c6e46942d9c5b321f1469e02b919f0992036c09081471c45469616c90b8a3471afc04a800308f2154c2aa9193059a01bc0d8805701361c1c3e687170e0a1f7c39e87030fba1dd41b285311b4e0814145841d2066467c003862d0c723ef48d0c5071a91001e02b8006a33f134c6a75033836201bc819405f80ae017a1bfc365059a06c4037837ea3370b9c31986370b6619628ccc47d1c35464e84d9193233211ac2378e04a333464c16a81b1012a01bc02b809b0e0e1f3438b919922b236ee2698d3d01b6132409081471b7546668c9809521da466404a81b105aa01bc02b809b0e0e1f3438b919b1b4f015c2698d3b01b6132409081471b4d466e03c82d500ae026c38387cd0e2e1c0c3ee874306ee134c2648dd123360a4414a83a705e1466e38387cd0e6a015c01481ff0492167480d4dd180ae45e46e88d3f028e04928ccc079012a000c16b91958d861afc23c855301621324069856ca1db0b5403781b11b32134c8765193812a46347068d011b8601e416f8dad06ee14cc0d8806f09a640cc6a7437b8e0e1f3439a87030fba1bb46e1807905be36b41bb85330006015c1bd82d704020e0c14982470276009419f83410272353a8c6c47d231a463e17390b8a31b000c23e81b120c645ac26984c9215636646dd8d3d22fb051c8bdc34120b145ae16382d11b3545a623e81b100de134c8558d9921db40cc69e50ab8d820b8c87850638d7e11f42a981b100de1b0c16e84d3099215b406980b100f236dc6cc8db91a7a0b44233903381b60d0436e4fd785ae45aa04acdeb213602526ffc0bd017e03046fb8dcf20ee35f26c8c3c1019a118a3c6c08f08c51b563168639053240aa2a1c2f91fae40fa08dc0bf016a341204bc559115502562828dde80bf18dc003c59d0e61000e00180070182358c04b80ad01561afc08d81bf0382426c36a90b9012a017c6fd8e091c4e0d9444b405f812a1b5484d811b037e1afc2a18b89171e017c366917c80bf0694001809722b242a436a811b037a06fc04a80ab015a001c85c87570e461f3438b8d4f01b6015c02f81208a87046c0df8007018202541b28df6812b02ac0568097000e42e48ac8dc3023606fc6d981c11b7a1b340de8d3d01b61b5404a81a500ae150c3c687cd00be418a36ac0070182426c702811b0a0a001c06081c11c25046e8ca8007812e02b405586bf000e3f6485c90ec800f000c04b91592152069405680ab00ae001c08d81bd037e07046c986d501361c143ef872102f640cc8bd47579a9e37fc06d836502fd046e0038003012e456485481a5015a02ac02b86bf215607340e58d9302363f643ab90330e421f7c382809b210e44541b28b8f171236443108d82a06705ec0be80db06ca35123abc0ab015a025c0e68d930006456485481a500ae1d5c819809aa27335146a382f720c942ae04b91592156046c6f982cf1b6142ae08d80970daa001c00191592152069402b809b2156)) (q (ReplayFast.packedGroup 6 0x1bc02b82f71be6368416f863f18ca01e42ce902b0e620a5488642f7802214cc037805701361c0c3ee874301be017c3608655012a1afc17b863f18fe2e2c1be82f885ef00442998dad0816388c26790331a9d0b7e35f8df31b6618fc7ec8b2e836740bc6e1916f05ee2e2c241842282ff1afc31f86cd18fd037e02f86c10022195404a806f00ae1afc6e48dd7121a06c416a807905be026c6cd87070f9a1c5c0d98dd30d9a037c0bf41b389a613246e8417f836201bc02b82d501361c2c3c887bb0e121ee43c780950d9a14fc243862681bf31f43078c7e8023004402f80dd88f646e2008c05f002211ec8cd4011802201360d881af036500462f9847b00be025403780570d7e00446d08fd921560b146fa8db30136081438280070fbe18dc31687210ed2029c050863920560a5414d82971a16363402680910876109c140817c802317cc306805f012a01bc02b86bf0d820b1c04d87050fbe1c8400886590b8a31d41b28b89171e05fc06f80dd0b622e1c2ba86970b4a46043d44c7580be1b04008865908f642ac2d8840107f60efc6da401180de015c2f982c701361c143ef87690e4211ec04a86bf0c5a31d41b2817f171600440078483000e108c8614c7588f618b431982e30b621f2e2068dc08be7183402f809500de015c35f86c11b9206c47ec847b2156372c8c78daf22b6366c8b5820517122e3c003809b0be618b45c387050cb21a5c3ef85c50b4a1c843d4817f0fc2037c06e87ca98cb18fc4834b2f9bea17c463d490d8d7e456c6eb8b89171e18445c549078d7e31fc63d861d18e90d8605780a905260a3c0ff82952105017e001805f05b20d8423289072172462c6f9846f0d7e384c7028e110aa5241e232846b08ce463c817437f8d7e0d943668b8e86f711ec70d43619bc6017c16c800306c206c40d791b120ee06ce0d984d31a890d861bd805f00060b641d1834d067e41dc1b0915906fe463c6f9437b86c2017c16c809500de000c02b86bf1b26026c38387cd0e2e0dec8c7890d1be637ec7ec9195120e37d2486c2d922b2025400186bf0b66225c1b288a92329225e02b8dba8b671afc6de8e271fb20d9444b8e0886f701bc02b836100be0b646c9809b22b2025435f890d0b660dea486c361234a017a2d9c36100be0b648ac809502e6000c35f85b301a602c4454890d0d9a45ba2d9c7090f721e3c298805f22b2025435f85b30d9a2e3c29f83650ab235c21c9c43f11bd0d8602f82d922b2000c1b0837720ee0e8c8d8833f069a11ec6f9837f80de015c6d882cf01361c1c3e687171a86465c8a8436186c211e40d9436180be456423d80950d7e0d841bdcdb31be63f641c98df486c3017c8ac847b072201bc02b809b012a1afc3608d1b06c20dec1b28b89171e184430e8b8b170e16dc328437b88f236f21b0c6bf06c106ce0d881b31bf5017e001867f0ce6017c16d83a306b20dec59784d306fd2cbe23291bf0ead0dee6f18d1700be0b6c001839f20ee025436186bf237e15a41bd8d6f1b5215646348c6512020c1431990bf18cd0dee83b837b05b6000c1cf8b2f1be60c543194d179bc602a402f82db000641dc68b919506f5345e02f847b1be602a46cf82db00064654597cd1700060b6c1d1833f20ee1b0c2b48b2f1bd5345e83b8d76965f01bc02b82d3012a1afc2ac8c6918ca1874499c93301350dee0d981a71afd017e1bd805f1bed241e35f80792322241a02fc37b012a000c35f867f0ce6017c1bf8d171fb2134c1ae90871c36433c1a08b310c422cba1bfc6bf1fb23f8c709405f83620254037800300ae017c68b853301361c1c3e687171b4e017c1bd8003012a345c29985312066468202fc1b100de015c1bd837f00be14cc04d87090f721e3c70d8e130362025488e405f80060b7431990e31b4a36e4168820500bd0dfe0d8837b012a01bc02b86bf015202bc23d853301361c0c3ee86f71c26386c3668b8f06ca36e485e917a86f70dec1bf8e1d08ca11ac23391b5205d38761bf837b00de015c23c91b50a6646ea6ffc7df0ed10dfe1bd809500060dfc23584671a2e40ba1bfc1b106f60254037800300ae1b0c35f837f0aa6345c299809b0e0a1c1c3ef87cd0e421cf43b48717234e369c7ec84d3099240cc89c856d21da034c6cbc07905ae02c26c1c07b086d345e35f82dd1fb246548318b0786ca22a21bfc47906f7025403780570d7e0dfc3ab837b1bf636840d98fd91bea345c2998df301361c143ef8769160e387268bc2dd0c6619348d947578d7e11a48b9437b83620dfc04a806f0006015c35f8d170a66026c38487b90f1e0dec6d48dad0d9a2e3c486853f06ca15646cc8d6f05ae034c058437b8d7e3f6403781b100ae026c38287df0ed202542058dff06f60d945c78d83036201bc04a87050fbe1c843ab84cf1c450dee38487b90f1e1c143ef8769036202540378d9706f537fe03781b100ae2c1e1dd8013160d360e8328dfe9a2f000c35f82dd0c6618dc7ec864d0b3a438c6c18d17081a36aa68bc1b1012a01bc00180570d7e0b4404d87050fbe1da42068e0b1b82108c21f83651a2e22a406680b09b0706c403780570022360c6cc90c9059a026a871c079051e0c4618880b0a193025403790e29b07004c0d8806f00ae0b44398437f812a01bc02b86bf08ca360c6fd81b31fb211ec6fa85331be6026c38287df0e42) (q (ReplayFast.packedGroup 6 0x10dc02b87030fba1bb402f85f10f52348a02fc7030fba1bb402b87a91a65001600381230022000c36186bf0d8214cc02f807714ae06240718005036a06ac1b08d3f1a9e351c69b84790aa6063426481f10caa352422f8cf91a9618fc21f9145134d001609180070a66017c35f807700060624071811b14ae150c00385330246017c52b867f0ce60d742a08005049b11bc6804005a21e01cc35f80770006062407180d50236295c02b809b0e061c1c3ee87cd0dda1c5c63a85f3000a462469d87691a410016039805701361c1c3e687350e061f743a186f7052a004452182f52072183c3958731049a107400282010682020c69c82ad19f117ce02b8d3f1a4a17cc6cd45418d7e01dc001818901c6035452b890d18c9017e0088d6b06f635646b08d5500e611bc02f82f3836a0d842698d3480bf02fc03c80111486015c04d87030e0e1c243ee87cd0f721bb43a187350f1e0bcc69a83411266091c30781ff00bd0bce05f80790022134c6b386cd0a820094148829505e60bd22a0c0790022015c2a0838300c2354c0168035041200ac1df8d5e8a8300442698d67099e15042748d64886f1d5c6a741b38022356a003c12308f6466c23d812300221b5452b8007036a06e41b084c91a96102c8d04007824611ec36a807714ae000c08d86bf0312038c3e582e301aa45ac02b80071b3234ec6908da300e204fc09087130e321f743dc86ed0e1206cc04d400788f61afc00181230daa01dc0c4802707f611ec35f800302461b5403b8a570236062407187cb05c603548b580570b3a10dc85b8071040a1ce400387910dea1c6c0d98d470682049a0d9c46703651f2e36090f0886f348c21b8d3c8dab45ac0088d591ac2355405f86d509a6132469a8d65036a45f236ac0112156355c10280731ab202fc02b83611ace457400386d48a87368c6a38d2d086f0d0409f9058823702f405f8e1702350e468ce8ca91b5d06ce17c8da51a9234bc09f904e8247004452186bf0a86048c6f981b30be244ea0d9c12307220b5c6d941238a86000c36186bf0d8206cc091915905b219341bd807b086e10e46c8919282471afc7ec85430a6606cc0088a430006015c35f87cb00ee295c0c4864d004e035407182d718ca31f42f88da31a8e34b41028341027e048c38c87b90e6e24141274c7d94ae36dc69e81b51219319602b8d4f1b8636b40da8341209631d2486c6bf00ee000c0c480e301aa295c0088a4300ae01cc23785f11b32348c69e813f0682047c38c87b90e12026c05e80b51ae2063468147cb80060dec03c82d7051e0c24058464d8d861afc326437b802242720d9c01114861afc3e5890d22b20dec6dc85f103652cbe69e90311ae1243600887cb121a0d8405780a90a86000c35f85331ac6295c0c4802501aa038c1498fd905f23192486c0af0152004452180030d7e466423a8d631c0a06242f88025052636e23e5c0af0152150c00880030d7e11e41b08c7d22b23e3c5978a57031200944868fd90b3a45647c7801106c203042328a4300ae16dc3e5807101361c2c3c887bb18fe17c43788e0b0d9a18ec3134c7f881a38aa63ec01108f20d842a18533018202bc05480030d7e2cbc52b8189004a035407182931fb2319623280111486015c632807101361c1c3e6871718ea17c46d18d470be634b263ac0571a9e34cc2f98dac98cb119405780a900ae017429f8d991a7a01cc1a0809b2146437a597c0c108ca02bc05480111486015c35f8d6b1fb2440c6b082a71fae0a3c0398d5319f60a5404d8033087e43340414897836a353c6a387578be234f22f9c34121b9150e00880030d861afc16e85f305ba004400186c30d7e11ec44b847b0a860b740088003170e2cbc63291950ead2cbe16e8b2f0c65319616e847b0c6618dc2ce854305f2004400180570cfe19cc8ca90e3060a0d84125835d14ae3554168915e970f1b0c35f86c100ee01d403d8cfb08be0e4c6b04b2f80060c5c8c9490d8cfe19cc1ab825a91eb0b446cc454385ba004400186c30d7e150c2f9cd5d00ee0624071847b0be5150e16e801100061b0c35f847b0a86225e6b1864d80ee062407185f38be602c22a1c47b231e0b7417c847b0c6e16742a182cd04fa004452180570d861afc3608fd90c9a01dc03a8d551ac2117c233841d114223d41c4915e8c9b1afc17c847b1fb20b74319864d0a860b3403880110006015c8d180b106c21d5c069809b0e061f743ba8897081a382a44bc64d0c720be43068011148610747de840d1c4a15646c047a980621da609f80608be7033406981a28723004400186bf1aba36cc03b83908a870b74001847b0c6e18cc2d890e30f9636e229fc01100061afc6b08db7072340f40c44361836a06e46a68a571acd004600882f98182378a17bc0570a850b7e36090ee802300446f1424b8e56092a0d9cfd91c0905fe23290aa812b015c1b0405f85220a54815401180be025435f867f0ce60044232846b08ce1d5c817911323723f642698df51b4646341ae8d4701bf0d941a08af28023017c00882ef00be1b040088655012a01bc02b86bf01be0bdc8ac839105be06c404d87070f9a1c5c0d9863f02fe2e2c2d98365112d06ce00882f722b20e440378057012a017c360865501be0b7c0d8809b0e0a1f7c3b4873d0e4205cc35f81b285ef0134008853301be017c3608655012a) (ReplayFast.packedGroup 6 0xb5c14980251fae1b0c33f8673087102560018cf508de334c02d80948a0f1afc5968b43083a2c6a21cc355027205540d042f3809a11ec16b90e30c650b2e05d86dc84ff1b04361845f0d7e14ec6a48cf9087e2d9460a8385163102560018cd319d2334466282d1007210fc05d805fa2ce020a026c05f009a0bcc6ae405fa152017c04a909d04fe376c33f867306ba00441b282cb1b46351c706805b040a036c1a08b0115f618741c9d067049d0b2e33f867306ba0b2c1bfcd9f06f70d046a1430585f216cc1bf8df285f3141429d83411b510b2e1b2888115f610dc06d81270e2e1f343918178855b000c6698cc9233e33d213fc095213a017c008800319aa36cc6cc8d3d00b6036c1a081270e321ee439b8269049b36141008246836709bc2e140df8d7e36f48c186cd1661025633f867300be0d7400186c30d820b7406f8a431aba35846658d551a6a358c068834108f602c403a8095170d037e16e805f0d861b040d9847b0c6e16c406f919500ea132422f824d1bee37f42048df8849b1afc1b288a9116e228420e8dde81bf0b7433f867306ba1b0c35f86c101be0344058807508be09346fa91851bee0e4c685424d8d7e0d9444188a9116e228429d841d0682368a06fc67f0ce60d7400186bf19a6332466f8fb101bd06ce16e867f0ce60d7400186c30d7e1b0466a8db31b6e366469e80d1068211ec05880751126223404ac45f083a222202fcdb1012a017c84e40dd860202c202fc05f01b9048e18180b0823717c42838bae81bb000c35f8cdf19ca33d41b285f11712134c7d840959b62000c16e809501a611ec05884d3002e046c06e8cca8237034c82640dd80061afc7d88b0719bd025616e80030d861b0404a8a431ac2332c6b18d5101a211ec05884d300ea2e1c2b48d6708be10742ac88e0812b0b746d88011215211ec31b84d30b3a02546d48e091afe384c02d820508ce025e0628730812b1b0c269856905ba000c04a8fb1230a141406883651c0a35ec04b80b0812b1b0c269856905ba000c35f809506ca337c6fb8d7901a2156448080b0812b0b7400186bf11522e0c05884cf01a233b42ab8ce88127000c66680c519d1017e06890c68023004416682cb1b41004647a8db2800f14146f54005a24a18ba001d09b000a4254003800501261d2c001801100ee0b941cf83a3077207cc058847d069a017c69f81b71ba5024e0088005000e000c17283a3069a0cfc1cf83a522b241dc32681b3023611f46f94011800a001c00182e507460d348ac805f146a42bc1bd90770499001e00280030d7e037403d800714ae06240138439015e11d41cf83a30c4a0e9419f811a800f037403d800700be024c04c80050022000c35f8d551ab2048c6ab82e1073e0e8c14983a5067e00a404a84388247001c0088d591aaa037400282ef00be024c04c800500060ba423b839f074618cc1d2833f0c720bda06ec0dd000e001409182ee8367017c0088a4321b217c48734123800a000c52b800705d20e7c1d18625074a0cfc08d847d2371046e35f80770006062406a8a5700be046c81881b71afd046e69b81ad1a990376003805f0126026400280110006015c6aa8d5901ba01e482182e105260a541cf83a303fe423206ec01100be024c04c800500060dec6ab82e9073e0e8c1d2833f05ee18e4891405fa1360be4002805f00060b941d1834d22b2046c091874b01ba0012091c6bf024601dc001818901aa001487583a3067e0e7c1d280111486017436190770c9a33dc89e8b2f03460b3c141827f1be625f44a1847d011e0c3c2b48979130e44044bf4123800a000c1cf801114860dec6ab82c3050609fc6ac847b0c660c1418788188237001402f800305ca0e7c02b86bf036601dc0c490eb01aa046c1dc81f301621194091809b00e201cc29f4123800a000c17283a3067e015c38387cd0e2e048c8aa811e82470044882411b8d7e01dc001818901aa001487582e507460d3419f839f074a456402b90770c9a33dc59780a308ca01c4838809b1a3a00c4836405f800a19fc339805f0246295c08d835922ed048e05f80bd000a00448988d5080bf0014001867f0ce6017c16083a30366295c1ac405f800e0014177805f08ca001400391b880bf001402f91070d7e01dc001818901aa009452b800500ae0e7c1d1862505260e9419f8cf7165e01c404d87030e0e1f743e687270e2e076408f8d3680bf001c0088d591ac2355402f84671ac5017e0088d6100e60014001805701364224383837b1aae1f3417487350db20e8a003c0050022000c33f867305b60e8c5298358800b1afc002913b0022001488f8d5d0d7e01dc001818901c634ac09f8123023644245218073000e36848ac8db3072217c46f9805f206a06dc6fd824d88fa466a02fc465231d001e0398011000a447c6ae86bf00ee000c0c480e31a5604fc091811b2212413c37787df0df2001c0d48d791bee0634685843f0101001e09180050022447c6ae86bf00ee000c0c480e31a5604fc08d904f0dda1f7438980d500ae0482002d09b0022290c003800522b20dec52b8897000e00148ac837b0d7e01dc001818901c6048c08d8a571f1e015c02f8d471a5a36dc018813f00e241b404d84652226381202fc007000a45641bd86bf00ee000c0c480e30246046c52b8f8f00ae01cc02f824d0135017e0088a4322b2))))) (q (q (q (ReplayFast.packedGroup 6 0x332402d82d100e606ac1a0809319ea11bc2f88cd5221e0a9c7eb82d705260a546688cc5004a02dc01c805f204210740e38b310d9a33ba049c07300b6000c16e8ce90126119c04d87070f9a1cd40bb824f03fe08141498cd482ef0b742ce90f6800f356c6ed800722b219fc33986c105e60be4156826704be0ecc15c8ddf060a0d9c269835702ed0d9e17390f8860b0d9435f8dc71bd6141450082971b150be687a800685e7001c16fc263055b000c66e4287825203c20bbc1771be5092606180b71a09073e23d918e800f356c0038dda809b0b8c31b4007800e013436086550cfe19cc1d98df31b8e0d541d3909716ba30041c28b1082ff10e41be8b1e82ef0d940bb417d827601a208dc05b0491025603c86c120fa0a3a003c095000e377a04ac6c1009a025417190f2800f1b04026809500f20b8c147829304120afc08d80cb016211f400381ce823702541718079051e0a54026916b036201bc08d8da31b9635ec02d83ab018605fc81c411b809a1b0404a82e321e61b0403c82e3051e0a4c10482bf052a45ac0d8806f000605fc08d847d016203240be8cd882370edc8b581b100de046c0be80c904ff11ec058417d8006334c666909100b60eac81c411b8d861afc6b98dd30a0a15a46e7855917ae2e0c1be8c68812b025405680ab0c6e18cc02682de812b02546ef40df818e11a404d40978b9e3f9204acd9f009a025435f80df012e11f42a9817d023507a623390c082fb010c06781f100d1046e35f853122d61b0c36082bb08be046c1b2817d1b9e344414d8a09140210744fe417d88ce05f468280c720660d9c67c417d88ce0d9406780bb087e40cc4fe829b053e34fc87f8d86823745ac6d78d031b7202e42339168812f016c8b581b1023605f41b281e91c26119c0378dd3018e026c38287df0e42064c04b8d3082fb07a46de411b8d861afc36082bb08be046c1b2827f02fa373c709829b0a0a280213fcd1303d314140e7c67f0ce60d541d9824a82fb1afc21f89fd16ca0a6c2828dd282371afc33f86731a0636f46dc8505087e2d9460a838506aa2c6206fc04d012a45ac36186bf076e09fc064804301be11f42a9856d09ee01a206fc05b036201bc06f8365039e1c143ef8721023641ac0be41cf8366373c6be8e13018645fa0d9c4670136031c0628d728237032486340df8d8615a435f8daf1ae236f46dc83ab0a0a15645eb4095a2d606c4037800319a633a466a8cd900b6031c2338365040a026c38287090fbe1ee4390873d0eb20a1c14d8cc5012a064c663809781b205e204ac3650362000c36186bf199a141c1d5847d0aa60e3c2b6834109963322026c04d014a02ac0d280951aba35846aa807300b60b4404b909d1ad60a9c7eb828f08de354c67d82950072037c02f80bb1ac5037e21f8d62812f3554168805b1ac201cc0d280ad0156029431b8d630b3a119c06f8fd7052633ec0ff809681bf35846b18467015602b431b859d1aaa000c66581a5013e046c05d80c519f6354402180de82370b4402d915e812b02546ed40df83c201a204bc0bb0e6102566ef804d0156029406f829300520a3c14a8fd7054e19cc04b806f034a02b433d809504de170c1fd40df809a037c33f8673055a0d7404b8533023505de2f89174823706cc33d86730d8209bc32885c302ee0d9408d867b0ce6170c36086511b5a353c715834115f2173c57e41779b863664179859f1b81037e33f8673055a0d7404b804d034a02ac05280df04fa0a9c7eb828f052a01bc33d8673012a09bc2e182f881bf037c1b2830502ed037e6e18d991a7a0d0406f41778d7e2bec57985f102ed025e02681a5015a02ac05281e90c6e18cc2ce80971b46382c0e78d4706f61edc6db437b8682036c168805b040a0e4a0e7ce050812133c7034097809a02b40558633014a1edc33f8673012e0d7402680ab015a18dc2ce806f034a00440e781c104fe0bcc1b2837b1a7636946b7805901b6119c062907886f707041bd820500b602ac05686370b3a07a40d2809f0d8619ac35f867b0d8210e457d8af3049e116420f8739077e013c3c8870b0136024c03482691fe616541f842f3838201bc0d28db91ae2366469e8467018a016c1a0893284ff1b0c0cf41cf8cfe19cc04b835d009a000c33e81cf04fe078c1258fb100863eec26b427f8d861b0413f845f05e60d9421c853b8682367a179c6bf1b7236646819183087e0d0458c4097809a02b40558633014a1edc02681cb037a01bc00882f30a7614fc6d48205012d14fe0de8505076a092a04bc05b039606f405580ad0c6e16740d291871afe025c709453b8d8615a435f8db91ae2460c6de8559165631a41c28b828a0f1b0c2b480030d7e3ec46778ce9199a15645c144398d7e2bec579841d15dd0bce09b804c855b19cc026867f037a072c1aa83b5000e092a0d9c00319aa0d94156404d9ab60bcc026807905ae000c360843919be37cc8ca826f036646146fb86511bfa18ec483443980de0bcc026807905ae0a3c14a8fd7054e09f433f86730d8206c48ca853b08720d740d9826f0ca20be47058da31c1a3814378863b0b3e1b3465b42f98d821944361845f04fe14fc28382f90682241c6d2863b1b55141e28390530c3a183c5a5453f9b5a0d0429f41b38cf619cc0d9453f8d7e386c68c8177087e2c6229dc003012a339221cc04d00f2) (ReplayFast.packedGroup 6 0x1d5e22180808e870efc1f6473d80520fba39cc6890d951cde31290728e6b0404112802a8e6713447e842b5856a1b2a398c52b0d951cbe23d8fac8e5b427c090472b8392417a390c1af01b604822d1c2c30b460a2238dcfd302411c6617483a08d6b1ad42844717a1aa0182389c3bf07dd1c462c8870b877e0fc2384d0b102411c1e82b806087870f141e186868e0b0464381c52d033d0b1616286f9817200e415186de8deb02e4162803904020a8c1238733206e01fa378c7371fa6049a1adc6a706a90d4e1a9867906b5024e0638092800f016c00346df80da42ca02fc06d00bd1b6e02d87308db3011403442f7858a0bda36bcfcb09ad04960d481248dab06a488b46bb80063ec2030c05700c105e60378178848f016c123408380da020a144c071051105ee037817a80ff01b403f442580e61092127c05b049d049e02c812682430164090442380e6108a213c073084d020603680808d6f1214222428b80e20a2a214c073085119ae3ea87608ccf1f543d0464d8fc21dba00ac7cd002918ee3e687108c4b1f7482245f38fba1d9a2f0c79b0f3116ce3cd878a8b371e6c3c045998f361dca2cbc79b0ec916563e287b28b271f143d545438f8a1dc22a0c7c50ec514fe3e287a2898b1f94262453b8fca1eb2299c7e50f4d146e3ad87928a331d6c3bb45178f221eea28ac7910e5d141e3dc872c89871f7c26144c58f92199a00ac6db0029130e36b801482a702f402b815284271a7c10944c180f23f9a25fc6051f8d12f63448fbe886701ec219409180ea0242232c68b0b290cee347833a886b01ec21a429380f20a4a146c07905190a3e03c828e852301e414844398d1a12fa21bc6bf0a2d108635f8518883f1afc28d43938d7e14521c8c68b0b250e3e345859a86ff1a2c2cb437b8d1616621b3c68d09890d8634684c0867b1a3425e43398d1a130a182c68f06710be6347833c85e71a2435b42cb8d121aea153c00321a5092e34e85e0849301247dd4205800633b20f4c00319d1077e0018ce4839f000c67141b3800633620d5c00319a906260018cc882ff000c665417d8006337a0bbc00319e1054e8ab8060823f06f40a9905e81bf423c39e409b808640a2049c0df08d2156438187dd0e4e1dd40ef82ed091d00f62a9849d0a3500463ad876a800b00146ef4007a07e0a0484540059bb60044003818b031a01cc0b9867f0ce6295c1ab8a43000a0ecc0e7824b083e107404991590722350c02c81b50136097c67f8d8b1a52342401e80b900bd026e0028dc68127001c0b9867f0ce6295c1ab8a43000a0ecc008818d0d861b041bf845f012500466ed8007000a0ab403981730cfe19cc52b835714860ecc125841f0022456412f839101360e446e38d77036a016406183ab214240e204dc07314ae34dc69f81ab075606ca008c00702e619fc3398a5706ae290c00283b30496107c156807300ee05dc1bf916b0022047c055809f034a05f46e3817f1aee41ec06183ab2072026c576870705021f346918717024905fe17c800682fb295c69b8d3f018644b208fca5702e6290c8b5837f02ee092c20f817f00ee1b0c35f818901aa038c0d180c900d204ec6a181b5023e428c0be409580da02e4151803900fd00461db8a5702ee19fc339835d00e605cc521916b0496107c210841d035606d410280ab012a35cc6b78d6d068244dc82d87390f221c2c36f809b017233f406b8010812b06d48b58a5702ee02540c781e8812b092404a82a7075633fc81c42a79a0a361c6d7829f0072017a102ca5702ee45ac0d580770d7e062406a80e3040a35bc6b68d1d0682080401e8247002a44bc39c42058d7e01dc0c480e3036a45ac52b817703d307a406183ab013640e438182950fba443c39381d9027a347c14b8d2283d305dc6cd8d251b0e45e4100905d024906ae52b8d371a7e34e40d580c3075640e414a8297221e34f20e7c0730316063452b800319b2332486d8cc5198e0b1c02c81b5006e073c03f86f90fbe1c140f48ce8839f000c14a829b221e33520d9d15911aa073c21b417d80e606cc04d8dcf018635f2092c0d7027a047a002c003000a098c66e4011807a0052002c00714ae01dc35f867f0ce60d7400281bb031200948a180111bb601dc35f81bb031200948a180d3031a05cc5218a5706fe0814092817c849b009c00c83f082fb1b0c360845f02f908160dd80770d7e0624156801901a640ea092c6bf00ee062406a81731486295c36186c105ba02c422f846508fa0d840498db71a8e381468680710595024e102824a800b376c003817314ae19fc339835d14860ed40028fd70d861b0422f82a6800b001c52b867f0ce60d74049800504d214cc06882f30276377c52b817702e6290c21b81b50a76367c09287190f721cdc81f824c85f319cc0bf8a570cfa038c81081c700d2058c26b42f380d205fe022817e82fb05f46ef417f8d8644aa0bec24b086e10740bf83411b3217c46d64005800e295c33f867306ba024c06882dd04de0014185910f076a001c52b867f0ce60d740088ddf0496295c0bb817314861b0c3608073083e10746d88d43036a14ec0bf845f031e010c6cf903f0e721e440be870b0e36026c08f80d71a3a031469742a78496377c20e8d430a7605fa102c41d02ff05fc581417780b2016c69d409382e6290c52b807700061afc6698ce5199a)) (q (ReplayFast.packedGroup 6 0x67c2918529115222ac24984dd2025226e00f80a50272056c7f988a500ea01dc0cd81ef03e2226c455807500ee06842978523114222a445b830506e2213245bc07b0cf21e0c45f88b709ba10747aa415b80ea01dc0ab815b0335345e34f84f90f05344e0278090842f04c424a901d0679085610a82170d0d344603882c32241342e21a91a90a4220d2154c0cd05520242684c6970da134160698d01837e02c267fc0d3038202c267ecf4d08023d6267dc1bf05b60ebc1cc47e38fc61f3a67ccfa10d5933de29484ef0fab12543ea45898ae6162267ac8810bed2556322873b8dca1f5a2f9ca6906e22c3a2d1c37112a911be2f283fa884f17c42d14425805e10fc040428b80a204620bac5bf04b5004e23785f1059e02ec21f80810dee1cec2f98425084e002400987c902ea0a2a40fc81f06e2204238bc7170df533c68a9807e99df01e417080b099db03b480f470980b241a20bcc1af0e121c8c0bc4ce98afa1a9434340df85860bc406f914a99cb426417a4cd188e63342671c1c505c20e6266fc5b30fda1e242ca86110bea196c3674cdd89de0fb266cc0cd0121335614086111e59334e1da81950d953316297808f03452c1e16d83a292630dc4542492f950a0dd4507492d94f224ae1ba8a02923707e4292856c922315c42c349078b4e14cc3ce49058abe240e2f087ec91ef0c1c1dc48eb845e0cda449c1070609043e0878304911b149436548898a4a0cf241ac49d086d1f7e30886d083eb241c3ef890303ea24bc41a8911111213c447b4889926214d426c807300de142c3c287950aba1e1c3be81f5125e124c255869f090e0f64496890d123520d60fa84f5125d1f7e0fa892f0d121afc29186cb0fbe24b4498807300e22234304892b11d617e43da8599160d1f7e41a85230d7e1f7a41ac5230d7e07d44978689106a241449648358a461afc0fa892f0d121b2c6628835122223d444988ea906b33140fa892f00e601b466988f7112623ac444844b106a0f6c303891a99a713ec4044cc5926201cc038876d0a7633123efc1f5125e1a24039806d0fbe1b2a668c3c707f5333619e86770f05332e2c28c158cce1ec21f9c6bf0d950fae1f5801d07e5294e027845307820fb251ac68306f5241e0fa892f112f1a7c3c148098a3e125c21c41f583ea1f4448341f583ea246c3d78896888f1dec3cf85850cc212aa0fac809120e1f443c281f51222294c51a88eb088e1ebc60a89338d161b2a223c06f00e61afc223890307c624ca654c497067128d648387d10f5e28d460ac93100e601c42ff8cc5125928d648387d10f0a07d44888a530c9a1a2c404807300da112c1e886cb088f01bc039867d0d7e0ce451a41f5920e1f443c2864d101207d447b8447182a0f4c4754c15888e0f4403989070fa21e1403788090c9a07d447b87cd120632a429088890f1a20d2223c073120e1f443c288090c9a07d447b84dd0f5e1dec0388c15095507d6498806f00e601b40fa850b1206147c19c83d107c623ac2408446920f24c434889071222139c3574cc78d4e0d5a654c93100e601c430285ff11d624b449588f5195217e21b0c49506c1319611b82f8920f24c434886af1012136427088f70a4a238624a843891670c8419d486f87c60dea404c90710de240c0798115020e23dc40484e518d121be039806d10de238449687df8bfe1f7c300860312361ed447588350b32331a437cc65122222cc28e86bf06da21bc664c68f0d95238663289110a3a24c4348807300e224ac30885f90f6216543e987eb0d9e14c466485d311c1332635584d90ac9331e225837507b621bc08a88f6998b24ac2fcc6110bf132de0fb83b4995314ec3b64c7f8f2a157263ec6a7026213cc26b4c6598ca23dc08a890698eb15ec015450b8a6a142a0fac06f00e6124424b81f498d301bc03987cd09263fec3c34c6581e613744988691170601cc038877b0f5e12b460ac6610bf624aa5c3c31507712e0e3e886ae9697075c2b04b3182260ce2597c57b0af200aa596c4dd09560f442314b2b892e0e4a58fc07300e217e2188c2ff062107d6286890283cb07d40f280b0920b24143654b1b822a0cea58cc10908712c0e3da859916052c1e039806d1607120c2244a5789de1592529c06f00e614742928a35920624ce3e688f6921b179c179490790de0db445949058c06223247ac07300da1f82470c91b0c0e223244bc92b0fbb01cc03887dc91271824446c83511130dbc45948818fa61ec23f2c30707651f8624284488fbf01cc03885ff123624ac3eec5730bf51f5608a843886d30c7c1c283688f9b124c28647cb85c244423e4c07308de18923e2c075019602c23ddc52f1fd202c403a819e8f73148420f472983b21ca403f47b79b0646a41e08fb8824b00dc02c80b700fe049484f86f68f6714a40d147ad8a9e12741c947ab8c1211823d4c07f0e52076a3d3c49d0a3a15141c947a38272132c0b845a3852e080c2d145bd8b7216f434347a18b021a1a3cdc52d0d951e6616d831a8f270f2c3c8c3c90d0d0b3603882cd22c51e3e1e183ec8f17065c3654781892a0cf23bbc321066d1dd623486248ee707240584771a13e41ca3b7c0b5005e01823b5c6010d951da61b281b102f11d9e30182bc8eb707343ad476581a201a23b1c05507d91ca681b87288ec30f0c1f8475b85d23f123acd0d703b5) (ReplayFast.packedGroup 6 0x3ca62e285c70ba607d469c88789e3f179469c4f1b81c2006401383f11b820fba780c8810d5d3b76323873b0d613b4682a80609d5b07342a94e9186da0dac4ac4e8d9eae3da42f88f228b130f6c2c44ca18baa173c2ec8ca099e300bc678451381de144a123c20105a2091a739c497086d017e05d846b00bd38de34383c31c6315fc0154e2b95aa0db45d14dd38d2240943674423877a10f421144c18b6235ba107c20f098133c605a8cf100c118be2948dd2840f081c12d462d8c5a02bc31749078ae2244430b89069c4b01240344d5f8d2615c46af86ac9c4714bc0d14e1d8a560ce270dc4930955344633986ca8dd71bac3674741a2961d046884729816e1ca270bc06d00e639ca709c24104e138460d4812181ae0482706c2a300fd382e2968dc882a706a40a946d581ae052405e80310da91d660d480bd0eb1382605b80808ed7149c3b54e078722381634083389bfb14c42b44dfb8e76190a3acc1430eb20182041c2a3010537e62bb83908a7b1f5c358451b8a7a146c38e46e38dc6123a386c70d0a3614f26fbc6170b4937d630b83811a1137ce15686ca9bd743a40d94ddf8e76449a10bc6a7042d375e3f191269ba7180c3654dd18d16373e3028fa49b9714ac6e4c4950671371e2bb84649b871a3c7d24dc18a5623823e4ceb102863b5a169c2d30f911c5e38b80809b7b115c3654dbb9abe1ac26dcc0d70dab1c1c36a4db78d221b3a3c6c6090f1936d628f86ca9b67180421a4db18ae216126d7c30f077136b6200813f1d6136ae07a84b09b53394c0a28e349b4f04f471a4da59b4a050c0a48e8a9b4b3a4409f8ea49b471bc41274da19c6e04f47184d9b82863b726ccc69f05e5364e35082f29b23050c0a48e8c8e6318043984d8d8a461b2a6c3c607047628d651a83369b0b3acc72881431db131fe6a88c7e9b031a9c3c94d7f8d021a1410c4d7d81da03940ce4d7b8a46068a6bcc20105a6046a6bbc1191ae714b419e4d719f9e0fea6b7c47b07f51cfe17291ae8867028c050863685130f04219401580720b3c101829f002a1cfc14445138a26407a6b6c49f079e1a1a6b5c05307dd359e0da81269acb148421687ac9ac7067c3d980e3203d35860f28cee9abf1f443cf85849abb1a4c3554d5b892a356635386868cc7198c1994d5787b235562b9858499df14a42b4474f87aa175c2c2465f8ba6197c29f85870cb6198c35690090665197e3a787d70666197c3564cdf837e33ba284c5350a12198432e85f520921b3a284c53519be14226a9c6910d55354626d85d51a9f0f642234d4d8d92352e0cf819d009602426a4c5cb0ae2161422285990f49351e3088ccb8ae6332c2fa4d45864a041419d4d4380563e4408184388a1314d42844d378c1e15d42fa4d338c12023c15d490981e60be2480c3b311bf0bac32248c58cce1f02441c8230ff520be03a80790c0e08ec15e482380ea01e4183822f056d204e11782f88ff7204c41788bf1106029c05283a30ff6233445547fb918a0ed40e881ef0ff63ea427587d90bc2157c2988535104522a67918e8505363ce2417c8131a621a7c17985ed103222ec455848700ea01e47408f1f05360a7c79a826b1de1208e69d88a89027208c6988813111d208e4098823111d20ae1518e74904734cc03c8d370a5e34f46a188231056240448488df0502121478f482380f60dbc41788411046121420e8f529a870dbc41e4d3d8d3e400269bc69f05e61a2446d807500ee06843658d3d1a6d34fe24186429a7b029c052864f07460eca69bc8db0d121b2c03d80750f0617ac3058d370972116a69dc07b00ee148c2104d398d3a0bca69bc07b00ea008c00b8d3507e2116a69ac07b00ea181422f4d338a460e62698c4f5112d204e1b788129a4b149c69241f983f20ee2697cf950da134b61c28cd49a57166c2554d238bfe1b2a413c52f08bd204e4098d2d104e1a54466882f1a46124c69585231055348e26e807b00ea01dc35787d10fb21dec2f08d23095a12ac0e880f30ac206842978823088610f473f4d2d8a5a01d403b81a1022a0db44084d2b80f601dc2488493083e20aa692c6011a35348e03a8077033e066c29180f3113620aa690c07500f20c3c4304d1f8d920aea466c07500ee2332313c52509de238228bc6270a2e448268ec3851f35346e03d807508bd34662b9858691b7029c052807b07460012466c52903ee067a45bc6830675228626f889b892612b2445c281083a222c794488f86de2112445cead06823c02382c075003e005c03b87050335219e364819e90c3180c15d47db8d9201e403a830705751ae611782bc868b1a541a286af0d721f6a42ec26907711eee2cd84ac873301ec03b8363893a107a0adc89b003e029409c815b1142222c450801f014a04e40ad8ff3113602a4053807500ee0e640f787bb111e066c0cf81070a460db442e885710ce218426e887500f601e403b841d1e5e0d8c768488b911607bc1da488b916e3fcc03c8077111e222c78d83631d8d223e03a80770a5207c40cf488b911e137446583791115223e4668379111d22de03c80771d9e3c841b28f429143007c052813902b6226c45081ef112e22961b588da9143007c052813902b601d403b819b020e225c1b6887a9137007c052813902b6226c44b88be9137007c05281391136047c0798ff3114a220c03a80770d2a))) (q (q (ReplayFast.packedGroup 6 0x45f64df917b89b626d28bcc6910d2a1a4c5a251778af6089c1bd51758aea183c2fb517386e6275a8b8c5d90b9e2b728b7c52d226537ee2418dfaa2d727ac1b98a94a2d306fc0ce51638bb22b828b0c6111ba5457e04e80a503fa1c128aec07700ea06828adc57b0431455e0fe819ea2ab06740d080cb03f9454e16b828c9a471a2c6915151878210d28a5c6111b6d451620e8508a2871764358513d9bf6354a882c109220944ee3528259227315dc2ef85c28923124419e513792aa449a899c49509e20cf2898c6170b9a190a897c4870bb237ec893450d82e61432896c5e5097944ae1e08fb2a25317642eb8ca4a1830dc486046538c1a194a87ad0f5152d15fe352857f0d0d4496240855ca247098c32b51218212381a3c0c4d90f01447e7d086aaa23b15ec11384648bb717fc2bb85db0721445e3518686a227147c24b90c780aa014419c50498c3a431c8248d08a223180486a510f8bc6195a886cfe11aa533e667c8d54a2170dcc4ef5101a18e412488050dba1b627a2884c3d91aae34ae69587a4a01f14bc807510583de068a87cc37121f1440e1e09030a203187434b86ce97070c748c08b82a1ff0f6c22350f986ea287a87ac37313d943ce879837106ea2882879c9ef06e62a622b2c5270ac942f685e87a4a1e314cc3e750ef8ae21a4c88550ed863a1a6c2624c75871e11941f38c74a1d30c541d950e7a2c21962872c5e90cb1438e3528358a1bf13e435e50dd86ea285a86dc373152543661b989e4a1af1a9c09884d6a1ab0c5432a4123862e048a869c5d71aad433e3509000a14f429c4f750b98d2642e2866c60d0ca943262f48650a18f15d430e85f4a1870dc41ba8a12a1830dd450d50bf8bda194285ec59b09613ca62238f28879f0f3c2c050bb8aee176c23250b98b921ab285bc30b0cb142ce1e38473086942be11982b891bb0eac36688dca157450481250a9860e09ca851c4e709da26ea7efc55f1fbe1aaa850c52b07ca2cc23d8c7b10cce355284ec025004e0a4c05791a88f4707dc3d1509b86da2e52780c0ab015a3c0284bc1c5073d40be1b6902ea123009c00e8118a11f0dac53b508d8926023c26e8b2d0d61422e1b58a7ca02729e41b58a8ca01340241b69012a1131a2c7d2508786e2420a635c61d18d5420e1b68b52971f0db45c7507d86e22fd283dc31d066541e610d8fe2a0e7127c015507186e22f2a836c0f5225141ae18582bea0d31a641c086d0a0cf1a54356506583c202c2596c52f0fa21dec596506387a21e3282ec59b0f49416e1e783c107213c061498029235134de3498f011a6d1fa62e6904b0fa71f4c3f44d5d8b9a357282cc5d90d55409e30b85cd204d415e8998ac88ccb199425650558fa21ab2829c7d10d6137e62ee8df8a09f1ebc826c7bf0c85357e1838d5ea0971a5c30b86ce98b3316430b8c50a08b184430e8c8ca07f184430e8c52a07b184430e8adaa0771284343477989261f343bc84aaa06b0ddc6eb503387b2111c3e8503180aa0fc267eccfd1ca511de23b86548dcf1b9c258502f86e22d7a814c4dd096140968a38a92a03b03d44c2501386e22d42804ca7506d62a227fdc0ab03f93fe62b08fdf0d613fa63078c569fcf1f8c35745fd8aea18742fe4fe3860e0afa7e5c5df08c93f1e30890269f8b0f9c751c23d06f53a8674c8ea30d9a3a823e9c7d3224d3efe30b8d089f6306ec0584f8f87ce118a7aac5e908c93ca63e88d529c1b30542c34e098d223e8a6fbd171057d358e3e886aa9abf08cc15f4d5b84620afa6a4c6111a391ea6348869514dd1e8e2948d62802b01b400a4735816e1ea20e5c1cb0f450b3611a8734836306c416646df81721b7a483c5c7120d34162e48d5e9607030c70649358d2e37da17bc3d51a91085e2798216817f02fc17b40838072020a284c6110a1124763468d5a8eaf02ec3ab48ef85b634120bcc0db02f1108e233842291cb00dc704478d8a5e1e3239fc1c90e7d20fe2e3891082eb0b9c0ba483b87023fe238cc1cd0e3120c603786bf00e642ea289c1c70a2516ce08390068b33178c1fd453b8b6611241ba883b0a7601cc03688e5107e17fc2cc883091cb14ec039806d0c0e180c2cc891e907724d4301883a90870ddc88d482d890a1572414c37106da22622d9c4490b660db445a482586da0dd440b4821860e0eda3dac83b0c0e24722d9c36d06ea16cc30388168b670db429d807300da01c42d98b030bf51db60fb8cee8b6715cc457453b8a76181c302876c8a7714ec472860906ea20c229dc53b0b661ed4300881d86ea20fa3dac5b30edb0dd441045b38c061824477453b86ea1754364853b0c1220ec3ee85730f621ed43d787d30cce16cc2f087bf1aae16141b8882507a220743b688431052136427d882d090e33362b0864703a20bac1dc48298d9233323b6c06f00e61ab4358865d09b2143419e849d105114ee1b6889e88933ca47d888771f1e203c22488550c0a21ac43985d51f7d1126039806d1f6221dc24184490eda14ec7aa88729f1f01cc03686070c123e3a7dfc7dd0ae61ec415086670b0d3d567d8887700e601c47aa4fb180e601b47d84f2980e601b479488771f6318042ff8f8f90e6215443585998fba1ed42cc83d508953ca6039807110e63ca47aac5f910fd3ca679488730f5e1efc322861110fd3ca6794886b0c0e203c797c36f1095) (ReplayFast.packedGroup 6 0x40c6b850e58122465c0d181bb03f9344e7f9805e87330c0c18b805f0bd217fc1c7846507d2344c340857b04b60e64864c06904ed0e6629681090872068c124827680bf17fc87285ff2192462c2f48315072215e433d91770d1647ec940805f0a460e6287ac1f70f6525b61be896c9e2f17fc87247ada416107c3d681c70161017e87990f500be0dcc78b50c9a19208e43a150c98bfe17a485d84650af235bc2ff90c8a50345fc1b88bd2a44b0fa4912527f8a5a4574084915ea44f1a0c33a9226a4fb02847fd527b8376407a93cc1a3033e038c1454c0380a604621ccc399248a00aa5a6cb4d1805482609580f0951b33c4725405f951a0db45aa8b530a6a482201dc03b00bd1e463538790a4ef10cc32a42ff857a0afc17f82929f5708fc7d55275864233a2939c4eb180942561b589d89b4f151441a4da59b4a38f46d38e2ea093107482441b3a12a06ca938c47700093c5e7ff87cf1f2a3c5c1be836d2016278c29a89e09e2f0dc44ec4ee7837e48f40fe482b9e2e20ac7735157813a02948ab525b80f6496a937c38106fa27c2936c1b3212a0012900c185240149ae16b828e9ab312746ac526986ee3e6a933c36b141d1d5e01d8756a4cb08241485263838603a409c5261876a497e0e2901ea4bb067c0d1807720c2038c8758053000a496e1e0802a9d53139c2708b749d2b3ecc2bc83c106f53a3e1ba836d140538e61b7836d13dd38ce71c8e951c66050c7474e41861e0afa71cce411c7205247544e41827a04fc720525985c20a4a830c029004a1afc80f9061015a495e8d58004a4ab04dc1ac525385d218da928c47907f5493e0c0819d037a03c291dd23b14b12d365dc8379169949360e68553015e0e7a925d01f0339492605783faa48f35bc32b52458a4649127b0cf610d9a3d92922c4a5030a49148d0d1a1083d4916291920b086e10d40c28fcea487060c21b447788ee360a5b0c36f06e62d827d5cfab2466490a589c6a5245a1a1a57fcaff1625490e0808304a4830efc919523f96c20a045ff41cb8396059a91ec0a1013e0e7a91dccbf05022ee281dc6a7207548e62328683066d48de23286830af215ec19d9235820200aa919c323064a00aa912c3e1244948b6193922c86cb28f426d8a3082f30d940bc5231893a482a917c54d0ad148b6194802a9f331a447cc46eb8d221baa912c115244948ae0eb917c96272d7c1c28b12a2fb12042b050f9a1f245f42748c42a44f0d549138358a4532d841b68a98a44f07241cf52259a8a0cec191802aa447045417c52218d4e128419486869a8714b46a14c6198c246262709188a43f023c413521d82620d4a90dc10705f12fae26e8af097a746145e984db17d54616270918498c3318426d8c9aa43307c42b5521786f2262a90acb51070a2c1257fc38106fa2bfa61ac4811869484e2948738a42303940738686a41f028c05681fca0cb07b4832520d837e0e7a3d5c52f0f55482e2918392a4132d4c5a791b516a1481e0fe819aa40b0df47df4a8d951a2a2c5438a89240714d48da5201894a10da8c1c6ad224e460a8ffc481154d47f611982bc8fa71f4c6db51fb8a521b2a7f2c6111fc947e622f87b708563f228fbc4ed12b947d627084ed128d26c627084ed136144d600f9134a3e71a8c2e151f18ae61d3a77bc27d1ded47be31f86e29def106c2fd4eef9dce3bdc2f88eeea3db175457351eb8ae617d28f4c27921fa09ca8f3c5cb196947960fb8b86a39345e4355516ba2d647228f1d1d7066d478630889551aa544d600b811922b9123e89a848ea09b1e7c82642a18b8e183c15051df8a5a10e230ac61520a147760f78b86a3b7184424385d51fc938c635186870afb15f4718449187a21242697c6111a5d3f9e3488fe68a7b14f42c351d9858e031c81c51d7844a08d401551d58d4e40428e9c60108c516261ed90bd0b1147461b88a64a08b031c06f4d2f8ba60a8229ec53f0a790a8615087bf0f3e1ebc68c829d23951ec63d891ca93eb27d4358474185861d025c1c6951705326635589f59f4234623cec37313e91ad635a879c8f7b34bc3de408b8116388a648d0451922326263fc4db18fd199e3338796920b13c447046d3920a1b4a8e7c5a11a3134e62e28d389c1b045418242a18ae6191414c82a11c1a472a8b5c37122d547268e48a94a39b0dc456b51cb8ae617da8e4c375143931fe2438c7ea1bb121c2ea8d512099092e278824aa1b343741b890d8a1bb437454750dba182436a8e3c0f3096147165088375150d470e26b84790aa547060ce819f0097012c08c4f999f321aba8dfc4751b0546f611b837ea377184489b51b988360f4422c51b7822208fc19d51b587a6120426d91b39fee386a8d8c5e10f8d30e662f8535187146be02781a0a35b184483451a78cf20bca176c2ed0c8946962f582f29923183c64851a38c221a6436751a188ea10d2450c0f51141467e2bb837ea33b17fc85d519b8926107426d83d3090212ac22285430efd46661e98e1a9fc33f843575197833a06840658090a32b12148c8c6110c85463e00d802907d946360248274a31717a411c838ea2170f7c1bd50f989c645f267accf50d5943d687c90f4a187430c8858a889f1f14bc302808b1f1d44c62439130a313139c62251878c223e6a8c2c4e71791460e3498adea2ff45fc56684db156945fe27384e11559)) (q (ReplayFast.packedGroup 6 0x1944873827ea59f136496752cd89c24b3296ac409081e100c345868d1c02339c969c0490e154b46345868d0e154b3e36381f10ad94b3627685d7135d4b2e344868f09c625a2181c30304aa09e223ec47d0ca14b26352835ca39f473c3ef4cf58aea183c2e68cf4a58f0bac29f479b8d1a1e6a962d21100554b0e18981f307714b062238d629eff10747d98f7e8e7b006c39e52bf89063d2a95ec36d12fd4aee30382bea57308cc30384649ec314ac1f1833c8fc73d84015447d88fa1f8a794c3d30bae3ca20eec55903b90eae1d582c70df136d634686bf1b6936de29a8db6a32f13f41b350778a5a465a021c04320ed4ade92b83c1000931f624a8c7c8d6b124c2b983db0b0a107435a52b5a1a6138488f52b38c4e149427792b180a60cf2957c6110bed4ab6302838ea55714b419c52a99f7e2752586cbfb16b20e1458642e385c60a4a953c25904e54a961ea8584a54717b435e4f559eaa191a28ac5150dfd0b4e16987269d6b0ba431947498a0e1d226d4cda9029e050c75a447580460fba0bdc0db02f50a2623a8288a5430a6c16182f0a53f27ac94ec36d1415037e101829701bd4a6e06781bd03f94a660228118a52f033c0fe529588e211ac2ae52938b9a16aa7e5c5771f950d1e02c805b068d4a4604d8270a51f180c15c528d8c3214dc367416f826205ba945c3f7245a4752944c36d13f94a1e02a8240a50b18a42e152838b8a36628d3c237234e0cda93ad233005603f41825269822a401a926c6bf0a461ce2924c6850cf2135a51ed249129613744a34951946228f426f8950a49313ac2728a2ca44f1a3c93a52098c2e173468e52078c22413468c520189060f54462c643118a16128eccb91070a2cca8e1c61119f247ac21e86429203185c48051979f220cf28c5c469037247628abc1e7072e0ec28aac37704860d523f5c5930fd5448611b87769203171c41f8fbf0f3e0ddc3df89009f7f3efc2d0883ea23b3c7c2f58d9321cb3e3413950c983de0ec274fc0c708d240e229fc5730a7e165474f8586a177184493483b705d644da827d04f0be9422602a925aa0770dc48bf501b8f3e1dec2c58331095d3f160db81209ce7147c7394eb79f8a0d72122c2450b4d366e75b8d9b1ca92c662968b189f8b0ddc7f348df8dca237a7aac73b0d593b3e341867506b13a7e8e5821b04fa0ae2702c6071c0a0dea719c2150525241e34b8906960700dc5814e11827a38426d3c69f1c651ee62f187b88f57023c3d5486f8c123f1222ec60510dd020e05c808288b714746d342838a464802049c1ad0125001e1418006861b1174364845a85fb0c3417e80b09c6713d41654de795f60db45344d67864a0c1267fc5ff1ea91f8e16e8cfe8ed313842738c3e8e473a7c729813f1d69176e3f18d5288c302ac0568632873b3cdc7798e83058a3c3202fc5ff0bd2017c11b923881d701dc03a915680bf17fc02f80eb011e08cc83540eb8bfe17a402f852f01d6349432c831721ce194423d81e5245e02c2075c05f217614bc2ff85e9223a03ac1f18d1307221a0419c8103005603c603a807b08c103ae02f852f0bfe03ac2ed80f082f301dc03d841e81e3334422c40eb81e2017c3a990bb0bfe17a488e83df01d615dc2c786750d024224280924902f2060609a839c82f3096c864831704e503ae07880eb00be14bc2ff85e9223a42ec3a983df211248043459251030a480435f86a30aa248448aa412b826a0d62075c753250217fc2f4911d05220604232805f21761d4c07883df21121404345812b09421a8c0bc80eb1bcd05e62508fd909ae470c926809f0382001487e92111c663b3c7908eb502f23d0a095c5ff0bd244740c0805f21761d4c07883df2112140434584a10e46038409a80eb02560e6c00284d50d0d1c8e2ff85e908ca035400f868b0e4648b480d903a8e4717fc2f4911d05220e6c7678f211d6a3d0c3b487232162359c1a08f0d04ba491a7b0d22d207506063a992810bfe17a488e805f21761d4c07883df030242226f3cde70d0d060607780e9030214048e186a70d460e6c7a190f324a235bc7b050898056300c69dc07700ea0274052920681e3017c29785e90bfe03c41f1912081e3017c85d852f0bfe17a488e80f107221a0433d86830af24394844802b1f9e00f603b807b014a00f469d50e581e2017c29785ff1fb21162844c0fb030a4822094c12906b103c602f80f10cf617fc844412b8a5e04aa078c05f0bfe14bc68d80f08f730c0c315865681e3017c85d85ff0bd244741ef802b01f614bc07884a5030a1ee4095ca53034103c602f90bb0bfe17a488e83df005603ec3a9868b094204ac7ec90e5245a331c81d80f1220e425a872c52f0736001436550bb8bfe0f9c8c547538bd217fc3a9405f8bfe17a485b805ea0ef03240484d138af20f841c847ad8a461eb2402c38f08ca15e41f6405f8bfe17a402f86588433139c276880480bf17fc10c90bb04d20ab402f852d12650e6683b8004843317fc2f4831506060e6410c838f072209749134219873249ac02f83e107f60fa41f08303062a02a4056922d073e08641f083e9015248b47e78135198d08662bd822704a208621ccc5ff0d160e6413482ad23f60e641138239062a017c29685e90bfe344c1c886810af20ce4081810922be00aa689c399062a089c11c831700be0f84689852d21ca) (q (ReplayFast.packedGroup 6 0x190a993c617118911f623e8658a64b14ac19e51cb8972472a96fc05325bd07f606981fca6474b543c953218bd6364a98fc5ff08c94c767698eab0286391298dc27105ca096a98cc3370cf21e0a98bc21b21dd28361b68a0ca6270c7c8c04b798bca2de20a8c05900ae0542605c3d907aa302a87dd0fb26264c5618983b8976b2b9c1b68bb4a6270ba40e6839ea62306a40ed50fb839a0ba43ad8077073e067c466852321f5054e0a181528c97192c36551cb80a642441f84c75804a00a48c78c7507e116862d08d54a0e718448e540e781ce41ca987c54b0ad54c363018db4a6172cbc11d92f6a3cf2fb41b88acea0231a3c91992570d0d05b635182592022487409886850cfe19c434184d7247a11e40e683f701622c4c16d806502da09c2650cca123ce175c2e88c9ea3cf32848f38caa8a93152492151e78b0632848f353098ba63e6a636c4850c85198e3cf874d0cc6161a635cc7118d631b2835c603046241aa983c603061e1962982d233067522de45b837ea6070f6c2c243e587ca3872774c77700a2401a0b6c051008e05b2256c65d09592e3e5c78ac29cf308bc3bb4e778c120afa737cee91cf239bc14b8e76a6033acc74e813f1ca13a2e5db836d15d11c8e39193011d16053471a5301828e050471752ff9342268c26e89a88df30b2437c52fd861e0eca815c06d05860a6c81548c58b8e15c44624da995b217345704b4d9b522d327b0c4951ec14bee27988e0a5f3441c1cf52f78c0e0dea97ac36f14594bce5c8836f146d34463348d10a43f0dbc53c50c586da2e6a78cc609243d3bb630382331f9534061748d0092eb114c8954921924225d41c0838512ed3ba67748f19053e3bb2774c2a305363ba23bac0c50ee9368e058802307f51b763e583b08c6316c4318424f877e1302076c0ed01de091e2dd85c10d0d003e1a08246801b1e4c1fd400b836a01641a0800b218a1b74870800f049d002e005800d1b4548a631f82f4a1f343e44d6c4e109da139c4d64931a4520dac49852f186da2d42977c4e509d630ea50fca1f06d62832683c6030616341a5d6d2e706de0dcc5384b0d961a2eb41bc8b44a4df2d045fa83791749485e90b8b0b070a2d5a90bc38106fa2bda76dcb0d07020df457c4ea5899a131c343499f933e27cc4fd83851441267e93789f906f2283a4bac921242e267a490c92112e92d3676d8e3d028e3a9257fcaff16994bb67c98b4096132c241c28b54a1a302f486852eb86d627fa4a8ca3d12a1331e9168cc6a5d304dc35384d6a487148c92152e786e20dd41b689faa3fb14bc22c4e919d2225dc1b88956a22f1f247264fa590a20af238dc1af0e3525b602792d0924325b44b748d386fa0e0457a403d8aa600f4058484196522e041bc8bd48a1f1a7c7d24289889e143c1444823803600a41f846b98d72210441188b18d52017a436c495222d1ae641185d70d7120ce08a92e68d731ae4436883306e2234a419c6b910da2104690837510651ae645888410d720dbc41948a5814e027413b88a504f1210642089209177096413c4841a5d247f445d8840a5d3176441152e78a5a457296ec10722b9218600b80210482214443049219046175c2ec8920a1bf12142b04d5f8d221f7a40fc605103d1ae603a80790c061ae2426c07500f21ae2381c07500ee1c0a40fc52b07c603c240cc6071abd204640c881106de213240cc36d06ea20623b3c81f00ea01e43b34851802e008486f481f903e0dd41b9885081bf031c06f48bb86de22ea69cc0a7014a4b72411cd391045437e1858240807b1afc054803c9a73005c0118021003e34e46b84fa589e20b2a452c22f0635223e3048fa49047437c45f888f10462292447c88f117d437e86f887b06da22fa430c07500f22182972ced502863aba74cc13f1d31437e2e290df0e0a171497280a5013a369c0fe52e5814e02946c992dd87464b728fec60700ea01e48fe52e3860e1fea970c09d002e01a296fc4b907e14b763f287fa98eb181463a52db99a2117a96ac029004e0caa965c6050721480612c830b0bc609ca8c9c22f243545ee3018738a23f447c6aa50e78bae4ad2768c08f0c120c3c7d2907f0765351e231845f07a2106c6a34d6983de04246624183811e18240c2818300563b446b48d329da3182417e842d08bd24ce30389329d47181c1f48ea29a0f08bc15c4c438baa48024dfc3db1aa926d606790fc933b10048734947a326170a37ac79f0b1500fe01f86f5128e03d427086890d1a45ec34484d9137e251c34486c70ada07dc1b8899c928f138496546f5807e1a24346868f0dea25742768ab48deb1bd401f86890d1a251c27389b4928f13a437ac6f50d1a00fc3448c4309da26b237ac03f01e61bd43468375128e341c87a8371131d341e346868b135e026c04789a107d60f547688ce08deb00fc96a80f30282053468386c703421bd419f92da9a0f026c66d46f59bda336c683826f04da099c6e28d890dea367296dd2631a814b660fb8566a59f07bc1dc50e79c060154968403f807e01949688ddd07fa3782768c4050816380201fccdb21ce00fc09d92d5259e1a2c3448ded1bba17bc2ce92d10b6216dc02780551be236746838d891af202d476852cf880a336a01fc68b0d1a00b4018803f0e163382873d2cf21cd4b5e334866f09ad439e34686890d1e4774940427f8d8a) (ReplayFast.packedGroup 6 0x104e1df802b07f64b4425583ef0826371a255d1a90056117c209c6c101da0ee41cd8ec686af01241ab80690092094496883bf04b235c4194801f198e098c39782ef0f2215bc2508267248e0fec92886a707a2097c121805d21ae31f426c816309f213dc3c788b31aca14cc85684130ebe15043bd87d70956450c62a44ab9c3631dc255865d20b116ae6318e1b1879104e20a84130bb2121c64745a986da2ea2299c5a9176a174434984150b5614cc3ae45a98fc6173c20a875f0eba1dec29985a90b56183c32e84ab18b51f8e3498d5d21e24a4a1abc3bf0d4e012404e922d205a0d5a3c8c7910fc512966438caf1956329c2848c6e89471afc34384a5094600aa1e6c3cd244d12b63bd84aca1971ab43e887af12aa0a5c2fb4cf58d2633d284cc5ef04f53a6674c8e4aa0d3324464945f5887a17d27cbcf931f2e41a2440cd5d110245d27e0d2511f81421602292c49dd732842f78f629af720ac14c829d1dd532e60cd8d7b038532c66588cb8a0ff1a1424c849b23ae2c6a82bc3db217a4c0a820c6790d06170a813c60908c5409611992f6a02b172c2b892a4a01b403427484e3155940364af84db12b93ff624286469ff3020c84c90ca821b125497d84f3021a0efc19e4ff5842a0ada7f8c4dd113511d600b84749f6f0c2c78b454d8a9a4ba27c3c075056d3b462eb8bd89c83029c09884f714fe22241df922d1c811c4602a87109d0f088c118802a9c831a9c8428cc69c4f029c1cf4889892a22226d4c5d723d9356e5b184dd16cd356627292729aa32fcc1b58ba099cb456415b4cbf97e60dc45694c11a42e49ba5d6c6790ce219fc3428e3296571a0c33c867f0d0a08548ac82e30b852b061b68ac08e631a343984ae5890e120c608410d81fe0434015486d8d1a21b2571c0b925412b860d490d092cb00944b24ad9906649fa568c1630db12b2614a8bac957b0c3c9474ab182b24a6a552c6031c812a4e28f8b2a94ff125495941c383864102534c5eb234d246e23d86bf1fb23ad400247ad893a1eb217fc60305fd13f627e891a92cb006492248758d7e35622bfc3270afd21ce1df83c90671146e28d812090e301447fe47ed8a4e15b23f5c04f0782114c1f7407f8172339403f451783721b3428b474f8226040c2be46b787b6137496043ad875a3fe22eec6bf1b1910be306913a8307060c81243d78c061e6a165c52d1fe9060e4b28e8705962b8c3f58a7f15c20f5c57285dd157a12749219231085e14bc21b8d6510ea182404782fd1ab6060a2eec6910e9e415a1f9c385204d0b2e768868907ae14bc53f8ae10e9e2b241098ab107e60f445498ad10c0a1b2c6fc86bf15b218b45728abd0d2e185c29a82cb1c4d0fce3a78ac914fe2b8424386890a5e0fcc3af841900061fb21f9c74f15921dec6a88e1b15a22af430283f287af2a941eb8ae31da21d3c5648a7f15c2121457286b70a6217742ae865b0d2e1a643ca8ad914d21e7c65f92a515a11ade5728aa507ae2b8c3a78ac914fe2b8424286b7157a14d48da8f8709e22ac235bd0b324610f5e3a78ac914fe2b84242887110e63edc3e887d70fb2193437285e10aba158429881ad15ca3a1c29a8537052a36a455e8c6d0c8e48c430d80c30836459435b87e1206e0f5c03f4fb794fe3a1c6d486b09da329fc8fc8ae095270f441ec916f156129fe3a78e870c060c3c5648a9315624c3453f8477154a12047f9879b000a41fc04d81e895272a4c69e8ae2952725944588ad10bae353c8294a7f9d0e1a3476849658e9e2b2427384e912ca2b8a3f6cfb71d0d1fae2988ae50d22177235ec6011b6917762ee82cb0d7a4c1c74346bda1b617741658603216d177616585e30bba17b457145dd95b217143a78ac915ca139c8068dd30bb61f6430685e1224a2a948888a9306fa29fa165c7eb15a20b2c5718ae10e9e1ba456442cb95c22b9416585eb15b2412c3f685e10d7a1d3c56484d920290b2e34f85dd09920b2a4b2cd1712c91fae57087eb15b21d3c56484870dd22b8c89684d909e215745588d510f291fae57285c70fd51d3e3a78d3115c51d3e3a78ae493d318243cd495592aa1ab23a7c74f22c627a279dc5291fe127a68a3853110ea375c1bb8a7f06fa2a4c0fb83b706de27a479d854d05f93cee2a591469b532b846d485d31e75451e8a3876d15254b6693c82bea3f3173c78f8ad8a33314a496c505d8c2e1a5c3de500b89c2466252bc52514ad3cee7768ad08e9f40943a7876c9e5341742c247d38a4e15a23a7c74f09b242bc57184e120162ac23a7cf290fa619442e290af15c63cec3e8879f0bd2178c5688ad90ae21d3c552858507b247e455847d3a15e2b8c298860d0a521f4c26c86eb15c91f4e30690af15c63ca429888750ada11f42e287d315c9402e43a8f290a4a15b423e85c50d1a42bc571854b092a2b9419e912715c614c43e78f9520160ddc95b86caa3f33ca429285450c4e13bc8fc81930ad942be2f68da68b4b15c42e585a49e5342bc57285ff15a2180455286c926562b8c2b684d909de3ca4558532b8d9213d42b650af8c0607dc86d4f3b9aa62b92743c9e906de29fa660c607060e42ba65fc5dd1b2532d67928e8705363cea658ccb1196a187465d4cb18c22185c6584cb9997233043078cbea5cb4b9472553298aa2490a3f5c57120961fac49a504d8c2241346aa47bd8f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147c3dc812882471a9412c91a70b8a018c8208eb707f247cc34086b925d2048c32b51578d2214d47f050858bae2652031d245234e019c7ff87cf1f2a1a441fb86a90c1a1b443758db706ee14c4768849d00c61404842915680c7127431485c507ee495c35c92e90246493c031922c826b13bc09a527394fe13bc937c3ef11113ade29884d31d6d04d612c85c507f247cc34086a50d72135c9748135024615f4889811306c1493e24e85bd0cb31b1432c518d90e20ce28abc4950d1a1afc2de511380aa4632031c62b0c52096435c85c506a604dc058812300c622ea842c6b9245a171412c83270d0619fc34686a51526444c28f90b307ca4214325827480cf096435c85c502624754945921d00ce4104032862b04ee48340288166a29f175c54744378bae29ea096c2590d4a17148a74129a12e10da033c5c5062a22ec953804704b21a9435c8129025a455c033857d072a4a14058514f8642453a923c5d715ad49162eb8be2a487175c5fa514f86aa0d6491e81c9229e47a2096c2590d4a1ae42e2835506a6410423d812d0c5602c409180671175469e2eb91a6a44f489c91cc37106d62a0291ac36d172d489e5ae836d15290416082802aa42f2b5c8fcc36d174947b634085c282530ca40945071a0e22aba2a3c5470ed9469e2ec91a7174239e41b78a44a34f17648d38ad2a3af040c01551b586e20dac53d51b194f60dbc4f251a9a3522d5a50bc36f142d46be5f887df17e946a61b68a8ea34f0db45d0510391663c64881878c893f127c71841fb83f64c528bac08907dd45a606f8642a2cb07dc85d41cb864a072a8b1c3150cad451e3008658a25b13bc44447d58a5a1f5241ac523106a12748969230839714a40f887b30c5e1dac02181cb0ad144b628092630daf1b5c1fb8cd0a253023c297819ea24718046e150ff822a204a24dc30725223f8a1b3c367011e126a322c6110c8943c60f885450ad51436297850c8eb314a40f8819d038605aa019c0330eb1436e10a8290a1af125471842e781420b9c034827490130d24138449b8a5a202421c849b198d1106220902da05a10fc21e8e7ca05b3d242218e7e88833a047a984411e95331e66381a086cf14b4404843906ce126c24c83ef205a013c66350d1a4be0eda0e9c2c903a642b60ea9038a0cb13c4801502d8c260fba7d8c2770eca09ca7bbc27704e601243b24f57814a35860558d609e6707148b440dd86260372795c26b0ca93bbe8318d549d8f086c68c4d61815a3582762c27d05d634ca75fc21b1c0d36a683184468ba7174c6d44ebd820e3312746c661260539de30487389a570f6c35b865b0cba34ac2c248df8fae237c1db4e6fa1fe358a736c4e51b51143604787ab0342106c2864e07860e22ca6fdc609011e0af2322c6e5258e1912665c41d1995371e117830705f209ec6e0c15f077136a687f90529afb14c43b64d5da36231b2663d27b034532ee1ee9324996b044491a4caf804a49ea655d0590bb237ea654c23b0c0e48e258dc11516361a149554c8f806e1ca263bce3d1caa1564728411d823a06e41a24c558c0233223d8c2810f61295628f8ca892ab17344aa49ff8c0e1e6a4aac6930c1e2552459c08f1ced20e608a92ab0d0a0c123f1c60319911e3e30786428ebb15c42e385848c27014c8d7410f89e6043c3428b188beb0b845d645bb8902121c5b744ab8c0a0f8c2958e06877b184c23f864286af19d41bf41878bea190a06acf7d1eee17c4795401581aa0052076cc8305022e4206ac5bf04ce448a00ac06504a6005403a802b04ae098c03385bf01da0fe425084ab0162035407d8187048e01d483283570d9235f21abc25f23fa456415c8042852f456415c4187894219c4363924e81ab019412983f9002a01d40338257016200ac7ec84a126510056129825704c6019c03285bf04ce097c1fc85bb005602c400a8fd9030e15446854015a2b2019412f82670b7e098c1ab85bb04a603b48cf801501aa0ef42eb82b70bb229147778cb510560a5c3ae43bd84be03b4133919f06ae16fc032826304a616ec00a80d5056e0ef46558a47196a20ac31e875d8be23cca1dec25f01da099c8cf83570b7e019413182530b76005406a802b0eba36a42ea82b714aa087c77740d5a252329c2ea8cba802b0adc01580d51cde3d447428f231d1a3d5c77a8f6910720ef400a475d81fa170691983048b7701e403d85ba89ab01dc7d844bd818e109a255c74b24ad0d5e27c84bc83370db44ff40ff992e138462040ed81da066c12c826301da066c1df804904ce097c1fc84cf01fe14cc034809f20bd066e02492d1077e099c12f83fb09aa134405480af014601a40aa813104b631d410886c325f503b602483bf04ce097c1ab80ed03360fec05480af04b63fcc63a419b81da098c024826704be0fe407fc3bf095617042df92d1092a13cc29980ff03360844015925b00f201d42ddc6b9056e39bc746883c83371d2c95b40ed86ae098c02492d1077e099c12f80690136027405180cf1faa0fec2df85bb04a6066c8428533099203b2299c4ab11c237043648dc707dd066e17792b681db0efc1fd84ab005612847ea92d109ae12dc0cd86bf01da10da255c3f107da104e3028dc683370efc01584a11faa135c25c84b7082605cc0cd4413877e00ac1fd92d108260ddc95b80ed1cda3b1475e83ab1d7d) (ReplayFast.packedGroup 6 0x45458d92ab047e08b2652cca5193e32b4845c61d1f2d33661578cd8a0d70c1c0fc4f1b9d5e051c7254edba1162a4271cd29314f52d661b6837116b13546044906a852f0a5c13a4b0d9db62c3250ccf1b143132fe4c0836f1299273662b84e51399285e9778a16840f0c5413d8279040e0b941d94cb586de2d52497ce39125d275e65f836f06da275a510d23f144117066548235044a170233bd0b30ced32a619b82f9022248ca2e0ccb50b812d465b09267144119de1c9867723d9292e50291b08633028404f80a303e60e8c18c49f194960dcc1b589f094972bb41b789f294274b9c564909513b517462e88a128a2f11c428b45d186de2d422d4c36f169d0dfe1ed8bc6821f043c6a886a919420dfc2e28ca91aa2043c2ec85d114960dbc2d44d5186fe1ae42e28d510bfe08dc91b931f0d0646da6a8c5d7021e17441bf8d51148329041b78b9c9aa3018c2e28c659a0e08bc18590e494af151452b439187c60e421bfc10f0bb217441bf8adb06da16a21bfd0b7021e174411cc8b7123508b61168f9083cf15dc11c410f83ce3bb40874343846e486a087c1e70686043c35c837f18ca408c1f083230209043e2ec810f05cd18ae535836d15f9079e08785d90bae079c6a8810f0bb2175c5d0810f0bb2175c2e2862a821f043c85bc6030b8a42da7cccf99057d435e34690d69f33026c13d410f9162043c958443796160dac57b410f886e0d0c08780630b8a458a1a1c3431dda3e62937ca2f06de2df25aecb5d06d60dcc5054b5d943a0dbc5ae4f999f320d0c11b8f99068617148cf86b924330cdc17c81112481485e23083a2882708dc209514787021f7a820c53124313e667cc85d905cd3e664588342997f296c1ba89f08c57371c1b68ad283971a3c44981070cfe072a1a1c1e70c560d0c2eb85c50bb2138465f8c4a868718ac0f385c5242e0d0c11785d70bb232b4301926e8687175c31581e700c617648a38b3d045e3e4c3e7875100c62cf434885c517420c7c1c28f99068618341219041066d49be1858d07057e026c923d15904e9485e0f391930c55451e0f3862b0b8a32fe347822f1a0e2cac19b462b8c56175c90b462b997e4b343488cbf03ce175c7ff87d10ef618ac2ec89c515a6312c07a837106662fcc10d8307116636ac83ec3d3184518ae83e830b0c06171493791470c562a3a8a3c371228d41f60318a6506da2bda65fc1e7197e491c2eb85d9195a49bc83e4cbf83ce32fc2eb92a50bb2138462552a58bae49bc8a784e106e22aba8a7c4e1179532fe0f385d70ca6453c2ec8cbea29f175c0f38653254a1714301830b0c56079c2eb8653228e453a952c0632535194e18392ce8c57194c7cb41e783ce175c03185c50c5640148b1d0e9170e0c540df83a3210b028412b91e8a00b4214802462b8bb229120f3c0630bb2175c2e292a5148a0e6c5c381e7074618ac8b152a5a54a4ac62eb90050bae42161b99084a54b17642eb90e9148b2914950c36f17414a762eb90d893cb13b427089ae886f175c50289e506de10da502c36d06ea281294dd1d116154a4e1b58a8ea51f097c1ac527f87c2350a2d4c5d1175112ae16e827884730f8c9654063895649fc031912104721764947437f846e0dfa255c5d90b510e4629685c50c0a12ac9568103072116a62e8927f0b5249fc11c8062a51f174456d528b860e24a28c6d0b30f4d246e4f3836f14f922de1ba836d140d0b9e173866593d60dbc54042e786ea4a7211cc68b0d7217142bb825922760fdc48d83f92442199411382e70c65089e11c822700550b9e16e919f22260b9a332c25907f244ec75a921c86671abc3e8877b0e9a1994199437f8d7217141bf88b70af215ec0824d138902455a07fc4e701fd0e462e28d130d161ae41c886810cf619d48c65285892a13bc2a6527f9162018a0c0c6a703010e3e35c85c5071e11941f48b2ea4df1714983524f89e63d827e0c5791f814916668830c9fd73fac9085243a36a46a28f9ca9106da2d6250cca1906de2d628a6d14d1939469e7f59220a28f0db45ab508586de2d5a824c36b1749285e4dd84dd135d018e2eb806306e20dac53d8e7906e62812031c06316ae0db45478e79142d3f9e10a82b89e370dac1b98a069da30dc456f451d8a3a1b2a6d9c019012126e64e189b9139241244d240639b663b44031839521ed3b468d385c522c53ade24e93289b6743a48d347b983c60ed221cc68d0d0e1b0c21c46298d1a1afc24b86868acb019c015447d808a0ce222dc36b14e90d761b98a02820b045c08241358a5a1a043a78438825b3acc0a18e50825329fc9374067a56210e2031d1a70b8a09640338063062a09cc45d8123936a0ee2031d1a70246018c8a7836b086d048e033812c80c7469c03385c507ee1ae403184d906e2421427584e5248a04a453f888907de18042b2847d0fd9018e8d380670b8a09641fb86a506e2490c348908500c6048c82083f91d6e0d743d38ed120da04d4094435d9b661942091c37100c6469c033908524863ffc3e78f950d2217141fb86a50d72183431486d10dd60ddc298925702463b4483681290d1a125453f84ef111248b47188f1b09ad04a62eb8bca824718ac314851d08b61e9c21a8569228e0c5c26a4063a486469c03385c50d4a0964354924500c647cc82086811d6e048c28084cf06ba0ddc7f385351da2)) (q (ReplayFast.packedGroup 6 0x180c15f809b0d1e3e4c3ec85e10fa21e7c253810f11660fac60f83d3039e47ec4444c1f984e422c60f4e39a0fe2fbc1b88e389a1314046f24befa0fe490c08b8bef021e1a5435587cf1f2a2fd430e8c111a11439634a90e6a0ff052434a810f0d56104e3e8879f21a5052683f85d1029241fc087841321ca0dac5bb50e59f261f443d78695223e3eac1b58a10882708bc34a8bcb0ae61aac3e8879f0f5e35541e88412a0ff0524087869521fe1aac3e8879f10720f446aa9004a0e3183c636502b85de00120a4ca13021e052481586950d561f443d7879f179615cc6aa8d1907a2086c209c4130b4f47c45dd41498292043c2d391b49933121c60b45a78d2a1aac3ec85e10fa21ebc3cf8d551a323eac1e88371043644b42d38f9923e22a9c54f848712b62d2c54f45a79a32086c35490630bde47c47ae8aa7090e2a7a0a4c10f0d2a1aac3e8879f0b4e05244ca91f11319169e08785a70d2a1aac3e8879f20e2043c35587d10f5e22cc7cc82eb1f562fcc8f08bf48293043c34a86ab0fa21e7c64c821b1a3205245df4c99821e169c34a86ab1f3232645438b4f86da2d3a64cc7d70dca1f443cf91f117e634fc3088bf48b4f1a5435587d10f3e32642d38995131a40544cb4c998d2a1aac3e8879f20fe32646a48eef17dd41fe8319071843634648d44c999dde2fca2d3c6950d561f443cf85a70d2a1aac3eb85930fa21e7c64c8bbf1a32086c12190631789326634a86ab0fae164c3e8879f20e2086c0a4c4950d2a1aac3ec85e10fae15043e8874d19322a3c83d80f32556189c1e88be3090245f40a48418a0e3090c831901517e5418e1858603178141262f48c648dcf0be46c380f307a21b9a798c6831e6140ae7c987d10f5e1e7c34a87bba0e20dc43dd4fc186e245ca7d5cc990ae6447c7d4c21b1f1b0f442094f7f85b2096a798d1b7246d3bf634791fa8c3f0f4441c42458aea187c1224ef78f5e1e7c5328d191aaa47c410d83d10826297a762c607046614b497b8e0522ee15e408991d6845b08dc1164d4999ea3b144aa4bc185720afc7c692908b4f2fbc8f88bc0848715d467a860f12aa09f42d382eb056e090c94841058d0a0412695c5771f81072e2d981ca98eb13746954b2b8ce22caa3bac0210ee9077606281dc845b4894419822c92cb009c4b24b198d864972585c6c1246526762818f7e817302e4815463188f618c238dc0db0e351dd600d8c7485a306b43ba400b85a2002a1b2c40d133907760d681dc853b0a741b249f3905e4c2a468cfab19511eee2b98d551a3247c487383d10436104c54d465d86ea27ca209cdfb1dee1eaa14ec4e109ce28b208bc117053a13648c988930d0a2c6427085d0853b045c087829d14360d0c2d9921b200a27c410d869519310a768c981178d52045c468829d09b21f544a885d106e60dbc26e8b54853b234408b810f14362c2c2e8829d22421ddc8039005043603cc68c8c990f4a19743dd429d822e27c434a811711a2043c50d8b0b0ba21aa428092b5200a177c2bb8237082646748de8efd231e2d741488f891e62121c241829d14492c2e9348ad9022a41fc4f892ab0d2a0f4488f9005046e4892468c11711a233dc4fa4b0586e60dac4a149f5a3ea0dcc484c4e109da263a468c117021e286c468821b046e27d480248d1822e33dc2e8810f0eee27c434a86ab0fa21dec6a790050bbe15dc8de88cf87a2242425845d18ba218561b992ea877b177c8cf41178d52045c87f90f9022e39e41178eed160a35245f18eed161626547d487d90bc21f5c372869517e2233c4688295021e3e645f98487077a1ba432186470ac206b430a4d49960a43fc0879053021e1e7c6a7929323e23bbc5dd4b05822e08bc776810f06d61ac43ec85e1160a2e444c081d70ac23bb47cc8d45890e2e82582c10f06d61ac43e8879f21fe045c831810f1aaa3bbc508488986d622246aa8b91130248ac5b4488986d62e544c2922b2549045e73c822f1f32045c4448d4509c20dac087929324ea2c146a48bd49a8b1384276897a9113045c1178f991cf23bb46a2888916162fcc34a8f930f9e3e548724889821e39e444487d10d56354c34a8b149a8b045c1178f991cf23bb4087836b0d621f443e78f951a8a2e7c57b8ba10d2a41226a2ce79021e22266a7810f2526458c93a41179cf208bc7768627092a351408b84ef073622241fb83f907de4adc304884d235d418e1b5810f172a4a4c695844720c62db2912c8332449286e9588a1b06de2d6a958c37306d62822209c5df08254a965e1836b16d94a4e5bd836b179d49d65be836b17a1458e93a8bd522c62c1293ac36b17023e5c57852678d561f443cf911f1a9e47c4508836b1775412660890e50fbe41227ccc5e31f3148ce15f9233057948fe6fd88b324670bec1495215a24e19143eb51ed87b20f544d04f998c060c2c7cc51e389c213b44db4a1187b20f545b145a98b522842420c841242a0e041b58af084e749ac13940ff8d5203fa763cec7243546be34792411c6145a611a805305f10416191810507ca48ca8b1c6950d561f5c37287d10f5e32642b98fc70c224784957838522d1439660891ae847f48cc11f50b795660db45be49df86de0dd4540419b8336277c1b78a7483370dd40cd509586e229aa286c3d10a19253e4a7836f130d3e5e3088f96847f49d401291e2845b) (ReplayFast.packedGroup 6 0x14a408387b3033a010c0b481c30b4713dc87845678292116c35b856709ee1a5408790f322d61ca4356456788b61adc0a484f70d2a043c0f885290ace14c42d186ad0f9e3e5441d90f28b471aa402f8695238a168c86c46b782921eec1a186b712121a5408786ad0f9e3e5449891ad244d24267db87bb8292464c3dd488589c2226a3ddc6b7021e116c0a4896f0f752016301807900ea20123ddc6950d5a1f3c7ca87d10f5e1e7c27b81f10a52159c298883b0f7622148698c26910b1a5435687d10f3e26fc8e648059f4a0aea35bc45b12de1a540a4810f0d521adc02f86ad09ee1f443bd918d100a1ca45e38bd520162f82402cbd1178a402c5ef47298f9e3e5482091a2898b2f4454a8bdf098a2fe235bc96f0d2a1adc5df90e717751ade22d814912de13dc34a810f07d6168c5e5914f07a63d322d1c3d519f1116e2d1845b02923fcc2d3c5d109ba0d76442836b06b9168e0a4919308b605247f985a30d5240ea2d1c45b02923fcc8c2445b88b605242d383430b45169e509845b8292464c22d44c58aea124c876445b88b613141b88695021e242222dc45b02923fcc402445b898a0dc40a48ff31f261f443d7879f0d2a043c2d3845b0d2a39bc8da445b88b62a822d3cff30f7513160a485a70686284c2d38695029204ec0878ff3098a08ec083833b0d061aac97b87d10fae1f641e885410bc21ca43bd864d052a043c35b8e1b177a25c45eb47298476041c19d867f0c0e1a2c6c646b797922eec892848122fa106422681ad005e1ca2262c695021e1aac3e785a702921adc18f89b113ea124c26285751dda47ca4fad083151526c630389ad8d1617724cccb2f20491ade7f986b68b4f05244cc85a70b45266650985a78292043c4b7813b0d2a1aac3ec85e10fa21dec326879f052a169c8738be3177e25c6240917d224a0f4c22681ad191e40a24b7cff3029125560f88ebc8b47043c2d190048c3f07c43f643ad955a187c1d649459dda233c5634805846617fc2f48d51100924261b5923914f216ec1d6445b8d2a439c22d48cf890e0eb61d68f5491970274053831a9193184469f44918ae6161424884c4918f089c7e545a78b4e2f2a443c3851f8d221665a8a148f1f0d0c509465d868605222d1c6950d561f443cf8ec6820b04141824437892e46847394149886e05244d884370cba26640a484d90faa452221bc65d086e05242d184e112e1168e32e8437029225bc26c87d50b4510de21b878f13ea05223c7c65d086e05243c784d90faa0dcc1b889408f1f10dc32e8945029213641ba87d512b110de443865d110a1a5408786ad0f9e3e540a484d90f1e1f5421b84e1136e451c4d94887829213643c787d5135922160a484d90f1e1f54484488192ba13744af479d89ce257a3c7c65d1d211ade9788a888cbb13b40a4431f863a0c7a30fc487155918560898103165d17ce3c6925b1e3109162ba931284873bb41198607178105260a482430be6043c35887cf1f2a091408b8b43168e2c3c5a4920515f517ce0a48243161e17cc538879c8be705241218b0f16761e7418581490486043c1228117045e10dc5a188b3166a1a4c58e86b71a0a187c5924245829217cc121c14913e2091412181170292043c14a917923921f5c3e786e51f2a18541b58af915fa183c6a48cab15dd18564428887162214f458a44378d1e08bc317830b0c061afc459839b24e109160a489f1048a05241218117021e08bc824830b116645e49338436848b05240878243022e20e41e8822d086e45e488f42438292090c7e0865d14b9090e0a4810f0c2a1ac43eb8593048a1e3c11986071dda2f04175909522f2090c8f08b448f1f043c0a4861525361ac43e8857306e23bda122ca71048a474230ac14907e70fcc52e453d8c2247847e3914b2316190a1f9c36d15d909162b9853d04363e64831414987e60524122810f0d2a1aac3e78f950c2a045c1b58bb3175e37d45d343f3848a05245fe8615022e2fdc5ff83f316b518560a4818302924502122c149048a286a14ccc51202a3022122c2450616043c34a814914e20a6408b822f11660dac30a86e796f62e7c7378b6c8c2b20e41e88b9f1a0a2e9a14cc24502924522122c149048a045c8554245829229c45f88bf7262e418a0a4c149021e18541228299022e1b9c08b8bee8dcf1a5435587d70dca08dc11686950f1e3e5c3738c571a92183c69f8c0e8f1f08dc11686950dce317c8458c528533284c122810f0c2a052434a836b1dda08cc35587d70b260dc491c824314f9091608786150292232c08b824516ba2864440895514420a6490489fa848b08b411b86950d561f3c7ca87d70dca164c3e8877b052a181c12288cf1469091634a8bd517a2231c4648bcd23c23f1c8a5838d048a3a7c3c74c1f890e1e3a465ca13021e1a5430a86ab0fae164c0a482331dda1a54913824323e518560a485e90bfe18547c987d10ef6307c11b8faf19fe0f4434191c7067518560a48a711196307c1168614919705242ff85e9183e08dc1168cff11963cc260fc149142629c61198eed20c505260a4907f20090c7e18f8a7097df0dac1b98a192116283a2d4c5a906d60dcc4fe4149821e2fbc7c987d70dca41fc71c8117029232947cb8ca30c1e34dc6a4841b183e31b420e8c890f4e31c2444c5011dd5052671c822f022e41fc5f781490616))) (q (q (ReplayFast.packedGroup 6 0x222478f83b903c626f44f8889707660ddc26c8685078e13249058597082a29142439301197d10562d18d4f07b21d7c2c58411082a1e94243859b0961168e93784870b464c0490389b68b2f4bcc34d87b10b16187c3d285970b36104420a85ab1b5a3efc4e0469b8f8e0f645908c3f187a311434d91ce91130fdc2f7432591b209c42db85ee820b1fec4f88838806b0c543fd8035020a0c9418281110202224c34785c104d6127c6cc90f911110c963fd8035020a0c923e0ce991d5d12c693784b11b5a253a3ddcb331722320c51b8d2d191116b683e8c4a897f30ec1e98c16864b0cd419286790b820c04189826b046a0bcc46a81ef02ce04bc65c80b119b23594297924a820b14b408a8839060a45a408283ef07820c04189832519b21eb46634035862a00d20ccc3d507b2288a076cc4907a6308201ac3370cf21fec911921b19520be446a82f3112e1364191915302220bac78f8301062627c41fa83c70992133c6d186350f5a078c2e280f3074a1f040cc80910e7203b401a84bf090e3d2a25fc4bf254216b43dd875d0f9226ca2d6c9cf197a31ec29a8d9a806b00d42d68d9b097e4a841ec8c3881db28e430f8a3701da3c7251cca39146e03b46418c911e4928e61ec92f516e91f1e64283d918811f062e2830d14721f0476b8f4b128a15646cd47c1947600d624386470f821f1c33585e1082e158401a81531d6528ee6058a4494730c3451a8a2f0c3d28d61868441182d28be1ea83d91809187e30f8a3906de2e5230fcc910eba187a25fca51145e1d7425f47b1990a41a45cb8a3b0f62324a46ad0f90a0227c41fb85ef11a904a689683bf025121be36186bf0d82001495b886e93f727ec1dc4a2d87b23cfa510c493221128566588f6893f72c1c1da49f3866e09dc191825a93e345a492049bd823e359c09c42058faa43e410249a79072140420149a3899242cc54945ad938a0f644d944058b5a3a92201c40511aa103c20184091cbd0f7634c83dc880b23544d1840507fa39a24d1ce6308163e0a46bc9b511ad25c698a80688a2b07347ab410590660454082422180720a8c04a85150441235646a897107fe100473549719cce101c7c4496f8a5a14bc1f54955a1260eca4a2c945137a120c4d14431886202c24a2c481090e269a0a3cf0d028e3aaa484c3eb19f924067ae8f5108863a1246ccf1f0f65235e0af82f891ab3e147c0840d1cc1233e02983f0910b26d45c3486f88c6360a41dc60507be28d23dec2e9242d1eee7248e650be239723d9d31b07651e3e0d983b28b9f173c2ea8a408acf159c3c7840d07fe39323c7ce5708023d421eec6110f7904161ee81048ebb0f6485e8d568e530a0451846b7890230ca32ec0af2149187e5168c3b0f622dd22d1cc511892240462e45679eba39442038f4a8a1b42f43ae445b965e48b448e43f387d2044c52a43ad8f3e1ebc6aa91b923d50c7e24b84370782107a11fc8b31a661e3478c820921120a0c84e414986da060a07ec23f01fa05248c989f0847f03f41f9836b06e2296a085caf115ea2bdc63a8aee81fb03f450d81492326042c07e9148821703f40a4823f02162554855410b81fa08fc0a484f717fe042c5fe8695021e0c7c35687cf1f2a3bb45fb904120950c7e07e81491fe62f3c5e18bf123260f6c07e8695021e060c35687d10f3e0c46746901a847f03f4087810b17fa05247f98bcf17ce137434a86ab0fa21f5c372813b11aa235c3ec85e102d22f0c304808f165a36a45f8849309522f720b4c48518da437c4168647252a0b240d6906e821703f434a8149021e1aa47f98bcf0216159c02f8bc317e21384737410b81fa05247f98bcf0c06236434a810f0d522f9c26e86ab0fa21e7c0858bc3011e017c5968bf10cc2124c5ee8eb71aca0c44459821b0b0d042e34a80fd0d52043c0a48ff3179e2f9c26e8e6f00be2fc207ec149063e1e3c11f8169029203f40858169021e052411f924f08b60eb42d1869506e20dac53a8a8114f2137446743ad8d2a043c35687d106e21f3c7ca877b075a07c466280f30a1a2adc8d68ab28a1b14348d68885158514364428abe875b1a5435687d106e21e143bd86a9075a187c55c849322fe226c70d80f30a19187e34a83710c3e352426e89448c3f1824565908d157d0eb63548ab322fe0eb222dc8b1063d0cee03c807505790c7e11f831f21ca401218fc1491fe6174411fc169021e052434a845b2326490a085c10b0cba0c7a085c61f02920c7c34a810f0d5a1f443cf8ec7200903f6417833b021603f44f983df047d0cee11d860906761adc341910a8d6f08ec417833b260a1a0c437461f8292464c18f445b8d5a1f443d7879f09890c7e509814908b6043c18f84f70d2a187c35644a98a5e1ada18fc1690a5e0c7c25486b78d7e24ca254c10f029205a422d831f0d6e493c77684a88d6f493c5e88d491dda2f3230fd2270e5224c218fc14902d2043c34a831f0c3d13162b98cf91f523462254c6950d5a1f3c30484c51a922f6c8468be4863f1a5435687d10f5e0c7c921857319f23eac25491808c3f1ab43e8879f1fe63bbc5e5445b94263edc087814902d21a547f9856708b6180435687d10c3e2f8c5ec908d1795187e3d786a917a63eaa2b3c4f70c3d116e75b88051aca0c44459821b0d2a1ab43e8879f1a32490a0b4c14908b61adc2b384f703e2) (ReplayFast.packedGroup 6 0x3f457f817c8123005c342815b01da005c342815b020e0c8c698803507ee170404e8335114a05d407e809082b714a40bc88d90f4d041e00b80ed006a005c69885df0b8a33dc29483f70b82457407980fd126e23e4405892309c61d72076c10709ee1d6206acc0b0b59024635c807b00f20e6c49b8aff01a9007e03c839b126e211445f893f12762bfc66a4017806a02442e08017003e0a6c36480fd109a14bc2918ad900f600841f6819914d20a840ad8f1f05c603b2150c0910b8200d456c829b0a4614bc07e8199015211ba0ccc937121623cc48c919b11f102460cc8091054223ac6838b2b18c90a8601a80910542017c00f819901fa2bfc1cd83f7093e0d747be85cb08050a86800815b0cf238320add2a32002056c2d14199877e02440cc8601078e47f2116cf751e5a0f641504199805202441168035003e0a440cc85e90bda178c1df834286bb286450d861d16c229621a1c0fd073620e424f87b11eea3c9c91d8a190c3a286a116c5e312e1066601a85ed1111024600f8091005208b41fb8199006a0e6c2198f468543316c3948b7e845f217481f8c58833300d404880fd15fe29a4014822d07ee0662116c22f247d06666088b0d133e2d741508a1a82b719e4449409187ee0f2c1df8199237a20e401a839b121200141e48029003e024407688eb045e464c0ad40ed87360a44076822d0b9e2912116c5d50b9630ac6058c8d09023db2076cf731efa035407683d918b22172048c0350b2e0d74409919301e602420ccc01f077e20e41fb85c5006a0e6c1e4822d14d20664409919301e602441a18909000a464c11788eb0cf21a6c4098a6910724c6426c84c92416133c079883b18d612ac44d877f0dca14244dc92e50326110451a8c23183e3082284d14d193a328c64f8509190112ae6238c4f0c2e312a1a1c03507920efc41c85c5003e24241fb822d14d206648c9881301e60e6c002822f11d619e434d8091073620ec516929310ba184493a4091908224842718090833324241df83f7079200a41488343006a0e6c00f822d14d220e41ae84ab073620e490d900503323dd47b68f6f1ed63c9c4a284e90be2138c61f435d85c6148c4208c1105c60e4c5ae835d0a6231fa1a1c01f12120efc1fb8035045a29a43058029052217141cd80050d1e136426486cb0bba0b8c1a184ab84da20ec219cb5d1436183c50c4343873620e417c80f3032a0d0c3dd8a44868706647b68f710c3e1564770419994220dbc0cc42e3933e2d841b7837316ba0d7450d85a9228a2d4a116c03501fa0e6c57f85ef196208b41a1850121f23dea0adc6790d361f8a048cc1110822c341ec90bd0ebd007e01a839b1212001400f852f05361704891894e803f242401a839b012217040108079002e007c0ad817505361b24291884d01fa235c78f8937121623cc42288bf1116225214dd2dd01d50246484847b00520efc0ba8839129e024495190010bda19e434e8305086618dc56884aa812300a41718d07006a03f457f802905c60efc00e847b0736017c3e38f6b1e4e0fdc219863701220b747b68e891e7a10fc14d8a2892e308bc8c99062929f0fdc316490980f623661e385c091af17047e780a70c6d0de65cd8bed06f22cda46ac0a1014618d2444c0fd15fd162680285d1143616242d448839e3e18b242ecc5f1fd2317241dce5b1eea10047bc47c78f621f1c626482f81fa127a3f1c27b1efe09da3ddcf41090e1eea3e3c3d307b230923d8c3d507b230323b0c7611461194679586508f5b274c4e592a9138d1e3e78d8f428ec30dbc5bf451d8d7e14723afc5710b0a40541ec8a11162e0de45dd473995fe32c47a347338142096a34dc68f066a026c06885ab814208ea2d1cd3d0a01165e58685cb1821152e055809f0635145687789cc88633adc21887ac8963395c76f81431d71100e5d5836f14990cd687e8069008a0be211dce33056d00d601a83350eee08ec8034335806a0cd40f7885d24350cd644185c1003a00d446b8970864b3d741fe8f50847709a46e04035806a08ec0fdccb7072a0e5c0fd423b806a49a42d98777064a081411d8d92864b00d4890803524d216cc1908ee90eee1a3c19280230152100c19a8d92880702a4011850108060cd635382610e660d62192c03506421a9c34787930b8100d601a8cb70a2a00d44948cb705b607ee46681fb059b02c42a5876c806b00d433f8893060a04541028d99066e08ee135878e840b14041024035806a0c94166823b1b0e20bc90c43258fc60c3c6d792fd032e347c0f182e107450b3644180350b8208bc1838dc700520c92082c5e71b3100d601a8a690ff600d44688029020a0fdc16682370f650b3601a822d0ff607bc28081e3137a07cc1809023016211e4924410587721fec01a88d1020a0fdc180823713e504163fd803511a215e40138301062609ac811883b13e242cc1bd87ad24c2353201ac2cd1a7a00d416683b903de1fec19a8305020a43e428089f119f904160828304893f291c1b78ba2866b0ee40f78115032a43e42808c5512110b3619a83050222045444982cd1b321404201c70b08050b3619a8305022204540808337006a1fec34784150d3e0ee43b0819503261ce41668d6d061a182a20ac68f0bde127c2e04335806a4b3c3fd83351b3227c44d343358b8a041419180350ff61704192821b066a)) (q (ReplayFast.packedGroup 6 0x60a225d13b06020fe431943c582f20f142ef92a687e70fdc01543c587e60f1430382b9057e45641388ff30135100e128915a87e705e41e2860705720afc1e790c90136456413843cf872a112a1e2c6a912520b2e02f8017021e0a9635887d70dca16cc17342a1a2b2091692c835482df136487c81ef02dd08d66608307048607bc36e82ca83ff3fcc3ce4179802e043c35481ff02f203f402f82350542379c315824506da2bbc57a8b011bbe4652122c24505490a8602f83c4848b139c531417983fe005c0878245116208d44d8862b1dda0a841b6817915f10a9652f840314c5094e13e8cf4848b03f434585291162091411a86070b2d09160ff80171362275a11ac1ff0443005c4eb41ff802e043c35486950a1207fc30380fd044208d402f86ad0fa219347768cc11fc634e413e807d097a0f44122825319ea0f3c551836d16d5094e0c183cf06da2db2122c6950d5a1f3c7ca824504a60db4574903d1a39094e5d48b8b172e2edc30e8db6848b060c1b68bae846b088407e83a503fe181c14a85090d2a005c0878eed19821d4c7f1827d00fa1ab43e887af048a08d497b856f04a633d495785fb054a107463c425383061da41b68b8316f6124c5c442359dda0a5408783d10fa21dec32683f30469091608786950d5a1f44776801701fe094c1b682450305112e149918f22ed0fce67a82a50896113420e848518c50a960fa87cf1f2a1f5c37288e9185a306460384dd0a7908d63b483cf046a3022129cbb716de2e2c6898b96844326c40ffc50903fe03f434a8017021e1ab43eb86e50ea60884173836d06ea3a3c2198a0113fa4514497422181fa1d4c00b810f0cca16a449741ff8a1203f43fd83a50d2a005c08785830d7e148c4b28d23054a0fcc17386ad0fa21f5c32686e50b66177c1de83d107c200ac0ff825304420db41ba8e8f0b7627f42738edd089a3bec1628f14844310542158487079e3ff41108efa854b148c35f8d230a121a5400b810f054a0ef417386ad0fae1b942d9c5b306da0dd474788b7141241c44fe45b3830610542159071123516a60c18415232a10aa152c10f002e142429180fd0d7e348c1d283d10d2a1ab43e887d70c9a1504372892f05ce16a41b683751d520a9494445a98306232421545a7802e284a2a4cea324fd142628484d91e7603f2284c8b10a521a2c28486070a9203f42cbce950d9600143de8589860e0bba2a4c9b10a1114de1ba84328a370dbc53b4515802e0b9a284c0fd03ee0e9408786950d561f3c3a88f950fae1b94458801705ce142418e834706da0dd4412892f0a7a2822284c183217624ba25ec52d25ee185470244ab890e455a24fc36d140110ce1b68a08848b2acc55f8a8115b6124c122442b93ba0dbc5394419956642ec55b4415a43e278a201c7a914de1aac39d9194879f120c22642a194c629ac52f8a6703060a8453043c981a20afa1e2c3071dda181c345888d0a3a3a54316902a86f301241f642a59956120c226864708320a9401782c90dbd0d763218cab15ca121c70d8c048687138470d433789ca39ba19ac1b70a350c8e7e187c50fd90c5e6128c6f083a329a182cfcd0f4108de4008169134105e65798aef02f208dc57d42a18aea0a8217ccc1d181a137c4d442e3972e2dbc5d08c7516f90a86307841d090a413a14dc10f0dcd08de20e8d36846b386c60942059aba437a048c04f2465005e04880172006024400b8d9301221a7c00b83210eee0984102419984be06640344225a12e48340cf4091802e39e40484205899e0d620bec4831931007e00f8ca6822f36446d041118e7a0f0c2c04091806a024401a81111cf203f2073c02b01ce038426b4111822244840be4111806a045c0be92690221066691e8354822300d40cc817d00c6089408885a7040904463538601064200d42d99007066e3bf408882350ca201a480c817704c20d52102c17d03320894300806306421aa42d983370b46370c102826d1c4108d618b9276844b05f49348224845b4be4002422582fa018c19080350d1e08b410d82250b66401c0798589200a2d442e885a71432286c2d484e5046a18741ed8b051996264211ac875079e1e9a116c77702f906660be9269006a045c0be8035033208b43538321066e086c4f2851516ba28647df9155120d08b62d9817c83970f142c04199806a045c0be8321066e086c031803520a61e7c5ae9005107e28620bec03501f905e65f58af482eb1a54737415ba52a14dc375410786f2234c58440ed8a9202c2048c091143d007e5d18281148d005e01a80170d1e007c07e8d3115fe0e6c0e580ed0c021dac692851d000a05f42e0842b01361eda076c035002e34c4076823701fa2bfc67b839b07d61f1c79f40ed802e14a400f83370cfe348c9118679200200d434780fd15fe1dac8fd862f0d0a0e6c0e5815b1fb220bc3b083370d0a1a3c33f867921b6400419182f90222488c01a80fd0c720fac1ec8ef91e4e3dac08380ed0c92193c7b6822d097a3cf2083c5e31ee60fdc35c85c082033d8c76f81451d71007e00b8d31003e18b401a80fd07361ce2076c7e31f621ccc19a409186de0dcc5af401f802e34c401a809111d60cdc449822501da0fdc2e0809d014e0c6c8f48175003d03b6048830502020cdc11a902311d6005c698803504da03b42d8801f81fa007a076c39b082a) (q (ReplayFast.packedGroup 6 0xa66076822d224e1f3c7ca87d70dca071c14a83a51596218c43282378a7a060a0bcd1270fae1b943e887af0d22470a085c179038e0c1c11680ed259e042a0adc7d90bc21f5c37287d10c9a23d40b4410b82160b2c27584dd06da25ea085c3a5052a0b2c89387d90bc21f3c3a88f950fae1b943e8864d0d22160c0ad836d05c6042c18e8347046e227c29e829a846f174c7fe88f518da20b486f8299046d0b2e25f853682f3071c14a822d01da0e940bc8653038d05e63488179059613ac44042cb873e1a440bc91270fa20b2c6a78a9a8597449c3e78f950d224a343ec85e10fae1b943e8864d0ba63ff416588f5089620b486f885905330b2429c90ac838f24bc07681c683f313b44af41c7a24e1f5c2a08415050e071c1ba9288838f449c3eb85410a8a0dbc4ee4179866e2a7a076c0ed02eb13bc79d40ed81da0c1c88d906b06ee1db42988dd723c6170435887d11a9e0db45c040ed845a160c30580ed0f3636d43b691bf000a07343e1817881db23343b6853102ea0c4c180844d038e144c076829882eb07e488d903502e9071e0e38d60853311341e2901e82eb05d42e0422d845a0c5414c930d0c060f5c23b80050cba441c17786150c6d0a664978299062a15ec4eb8d1d0c1a443c68e836d03060dbc853457ba24e1f5c2a087d10f3e15141ba8a0923e227f22a2ca79050e29ca14cd1dd062a08b488d829907ae354417787c30cba01a492982e98bc605da14cc22d062a446c4668319089a071452b8178845b47948ee86a90a0243e42c183eb045a3544402831900d233f2116d1dd062a0ba411686a921f2449c4eb87d10a8a3474306910f0531151634885830536284467c42998f3e353c11c861d05310ba68ee83150a52233488d86470632197422681c502f202c417482e50af6178c2a286768af745e42bd4647862a446c1bb8d7d1bad08b611685fa8af715ec8f18d628c5f139c59b44178c1a0eb21a2c61b09ce121c89387cf1f2a1a4494687d90bc21f5c2a086e90ac214e436680c30c4a0d143938ae1082d087689387d10f3e34642b987d70dca1ebc50589d90c2246ec957821d208a190a315d1270fa21e7c1ba81830ae6346433286910c22432a314c60d21a90d0e1ec83428c3f1cf494346158bc64c1a257c3db095d183e16490508bf72b3c55b8c75155517c627091f68ba326941e989ae8b9f0c542f192a68b8325ac55b8e6d155505d61ba81748b670c4c18092e30161105674784148863008c218431f8a3e0c7a21bc51f086d126624c8cba87331afc7ec8399000a11e488a8eac85bf4be4056839b04b2494c16f874a8b53005c332451785aa145a2c5c43b133915ee3cf858b06ea15ea2c5caab202a2b7a2bdca4f202a28aa2bccd551b6232ca2a3c6c90566067c0d180e324bd0e7e1cf8aa681db23342a380ec8a6f0db45b344bfa24e1f4411284bd86da2dd2112c79f0449116e3e588668897449c3eb86e518da3e6c53c838514c5100e8668db6866f2ab419b895e873f2b2c63a8ab2830f18440c3435d8a6220d2188d195173d08b61ba822c85971fd43f9896702d2257a143c4e709020f54208422f98ea39bc34a8b36845b28fc5158c75146508961ed831082eb254c4fc8a2b146613940ba421987b6162a0f8c2c923dd0646354917f06ea0a720c0ca2f097d05e6225844c81ff008477685a8804303fc0bc86a900be0604296862d0042181c4ff89b10676064474a867b0cfe001425e84b90a920bbc88382251fae100a010c1f10d5205e407f80210302017c316852d045a13643c082190a6e334400282ef247a1e62116c6a900420b2a0f8c0ff0302005c0848a13032314b430389ff13623a5400291071e660e7a0c0c0ff0d52008402f8179002e043c0c890f90a021ac43e887d70ef61b9450986071362457c9138931045a0f441bd85b30d0215e40c0419181fe1aa4010805f02f2005c0878a130c0e26c40f886b10fa21f5c19d877b0dca489c498822d07a20dec2d986810cf61a0c2bd80fb032108b6348835d045e185c3088e1b18e506461438933032248ca0f8c6a9250100860bc81f101fe44b4942862714fe46341f0912b020608b40108d70845b0f84116845a8b67181c2d941f18a5203fc00b8a1303e24bdc33d893283e326c42948fdd03e2300c66380890e8507c60f884f7261e3eb22d9d2f70af62cbc04492328b5303fc2d3459786d62a1a1e7c27705b23ed2152c4e1045d0a06057901682e31a0430a92aa81ff0a0418382a509b20a04354805f1e7605e4087926b01fe14b40b882190f0223841f483e1020648b46a183cf165e456c360826508c903fe35480ff0ed243e463081ef2175124e27384928a6f12541f08181079d124e27689c0879f0fa41f0845a85030a9426c82810a5a0f3c30382bf11c2064c1dc43cf8a5a0a9426c817902e224a410c87810d4e23841f483e1020648b4597845b0c521b0474a926d258601a20b8c10903de124c021817085030a0430382b902f20f3c3f24281854a05e408786a90a6e1da487c829d1d5205bc86482810086410c415453789b2446c8cc81f906ee14c46eb91e28a1314b400c8113198d124e29691048897497c1e2cdb30f450a961e283070d52017c1e2817908960a92166c53703050a96354805f078a05e400b810f06260c0415288cd196e0e5c166444d83ee14a46a544198832) (ReplayFast.packedGroup 6 0x3b9c437462f9e024082315c6990a6a3f92309cbab06da005c56e460f817a1cda1bdc68b06f61b0434345fb95fe05a460845ed87d63d2a2e9c4b9180517264b0896b264e259a2e0cacb0b8e2b122d0c017102115ee0898f908af3043c7cd43c5860e08cc1e242e38b921fa430b864326120b8c89b45758bda4c1a2aec10f1c11151e08791ba8a8b17fc82d85451f6508f611e822b005515162ff89ac8a6f068c0cf80e3253104d62eb81690d4a04d2048c055012104d60b481350a8e151424a92ab02260fdc2f1868d16261b0429b454582d209642f18545026a170c2f1816904b214b434685830e26012488981770c95151e0b480170b0621842e78766826b005c0b48583026a21842e7858310c21d9a09ac6810a5a1d3c19c83d1026a13642b78dba8a8b18042f185379bde1e6a28ece4f1caa141471d42418412005c120421f843e147225fc68b097d147600b8a6c8a37043c356451388f249447ea913889cb483c46a8ffb0c69105e0d18417034112fe3028f9e894b3a4c71f813f1d4d124e1948fee84e749941394021804211f61f192ac806700cc6a0447780c63e6a231c0691c4a11f218bc317094911362ba904e889714d47fb889a88531afc2908e76883308cc7034417837607f21f3ce87056d04ae353812a878b22cc07f4319863240bc541439f8a5204241f19196866f13bc7b040dda276096423d839f066e03721cfd13b08f63ad41d943978aba240c82540978c2e025a0b8c58d02e1089e1df8226870f0f7c1f3922c86cf15cc3088c42868b1efc6664337872e04dc1a9431986d60db454b42ef89064172095c32902550ba629681130c264aaa171c38707123a7a166c3970f710b2e1ec8a9a8563138c6d5429b8c221b442ea85a085330ca4070822c846f08dc4f6836f150508de1ba8a0c845f3e2c35b8c96845b0964871421d80a209020ffd03d030507e603c80750575074e09891d5249249441fa8da2838f19fc338888e83670224284400d8a5224a465b81f7001a151c66482af21d6067a0b6c25909ee04c490e8f9d0a9a389c0b6419184c2456455e417380f23e1a0b4c08701f9042e047852f198a067c0718c030f19022e5ac8eda810f005c000400d83ee1a3c28e82b1077100062eb8001010e1a340068d69011e182408581f7111a022c58c81688217071c3e8810b07a21e7c6aa80010a5e021c346800d0c12023c0c881a102e6290c365419181e61824047818320f2198a085c0010f1a003600681f7038e1f443cf810b07a23554166410b8002021c6e5800d032600042978463010e0004297800d092a0cf40c9818b0226040c3fd868d0d82042c71892d507f21324685830c821700340008087092a3344085400d810e05d40064169a3f60ab48078068801b021c000800d02d23fcc045870306321cc403482e882d3071c0c88377125e18ac7cd82cd0c224a7a006c08700023fcc0458703001a0f440b483190e6201a4156416982d23e840e3400d810e00047f9808b0e06003418c873100d20c540d983b6801b021c24a80010a5e0cf42c18ff301161a3435485ef03a619743e1800d00d205dc75292d507f5074e8bc80010a5e021c3c081910d55003633a86830cf61974006408b8226022a0c8c2cd125e18ac94f861111bd05a66d88d550af218ac524410b861a064c70e40878002021c085816903de18240478fe30436071c0c887d0838f449c35886ad0d2a18ba0c8c79f1a32060c331836d203a2dea0b4c0010216023c297819f02d21f2c1838d3282d32084085411d9806118a085c11d010e0e940f782cd021605a449782e70c56087444389d682d3021c0f7810b0002180404382cd0a5e05a48bc86ab0fa2105c888411d823a0b34173819106ee461c4974191810e064408e82e7059a1ac446f8611125d04760008087023a05a6300852f0d5247742f181910a02388470f86ca823b00043008315076e197492990d482171aa44a88375110213942758aac81db146c4f04087800214bc043808f0c1207dc83592791fc5021e04383a501da0dd41b68a09043a283a076c08703ee1ea40c190e70831021e00081f70fa61804466831521aa446c3ad808721f500263548d5925fd00060768001001246247f9849280130004004810b1555002611680ed038e0004004811d02d21ac43ec85e10fae1b943e8864d052a0e940e9882d21be3ff447a8c6d06da11c40d682c90186230481c41d3845a03b40e380010012431408e416986da2eda08ec6b10fb217843eb86e5052a0e9443f887d159e2ba47f9882d21be3ff4636896b08e2074a004c22d01da00040e38295074a17ec004810b86da2dca004c6b10fb217843eb86e5045e317c47d88fd188a2ca441690df1ffa31b40b4831d08e2047430740018216139c0e38009074a0a5489387d10c9a1f5c37287d90bc2042c0fc87cf1f2a1a4494680010ea2121c3218f5503fe0c741b68347113e0d120ffc36d15dd00261d281c7052a449c3e8864d0fae1b943ec85e1021607e43e78f950d224a34000885310aa08da000c82d21be3ff447a919518da14d429c80c305920bc481c8745000200246ff86df08521f820fcc22d03f22a9c1b68b6e83f3449c08581798fae1504143410b8216071c076817903f2160c26c836709da042495e41f983f204ec0ff417981da0a6429b822d01da0a6491a81792135))))) (q (q (q (ReplayFast.packedGroup 6 0x3140ed8507081a102c7888f0d09721c440de402f812600bc294856d099233ba017c07d01663c1c029809303163b040178eab013b3c2c722840b013900be06d81af00261cb47858e45005e02d437b842501023c2421d840b07823374786407d8172024c0598f07009a01f429481d1033e014c084814c816702cc05a80b71c8a02e60af8ed281670f4404980b31d56051c722912d008902ce05c86fd016502e6049855500263f4c2838721262202e4760404581c201140aa80cc828f10047854093828e024c0a0cf0702823c2a0a3cf0b1e1a024c1fe8f0681f7058c7124093828e014c1df83ed0e1614bc69a8147009a024c07d86d91c8a055c3888f11081a3c2a0abc04d01f61b640a380530e16055c2c6827682af014c38583bf07da18146ce8d9f242211942da824f1e26133434f8f0d00be0a946584093828e014c38583bf11a20fb401381b11d8201bc21d801300562cbc08c81571e1a089c3ba824f1e260aac0af815504de3b4c2f585131d563c0c14e8f0f00b20b240498f0a85573c34722816188163c2a0abc1b11d82004c0268d9d1b3e2b440ab81611c8a3aac769871b037a082c75241bd8de602f400983831dc906c60a3814d80a61c2c03b80e3077e0fb4302852f031e231c96d41479e16051c0a68f0c82130424034414d809a0ff42058f071c8a12d425d810908c5051e78584b91e0e0506026840115a23912009c0131e15041e70585008027004c09d809b0026041c769814103263a5a0a0ce45027e053404e8eaa810711546de4013820e3b4c09d8d9d1b3e020c78380131d56050405280ad037e06c47228147027e3a5c02984b9077e233c7ea83fb098e15dc80892110ba506c60418f0702760134712414180263aac0838ed30282020c78382d1002606f475580591ce202ec0838ed3027601346ce8d9f1c4a391409f8e9719f63c1415581fd031606542b18ec10d963c3c06d81b085570b440838ed300263aac6ce804d0276020c78381bd1c4a391409f8e9719f63c1402c8e710176367c0c58cd31d82036c2648f0f036311a40d88eff05ae0aac14741bd837a0d4a0a0cf0d028e0504722815f1d2d06f608390751da5004e0838ed3037a04ec02680130272417c00c8e97099e3c340a680691c890b562048f0c8027020c78380131d2e04ec0268e251c8a053404e4013820e3b4c16880831e0e39c409d804d05be38941df82d500ee01e403d8ec11dfe3c24722802f0026093c78942df81063c1c16881071da63c4435c83bf05ab014c0de907505bd0b460418f07027601348f48e251c8a09c420587111e1a12e474b813f0195020e73880bb02760134221840107fe3914788826d00d209bc772801d1e060a8c04184c10dfe3c4c37082c92451041e09d804d020e391416a8eab027a0b4216ac1071c8a04ec02684cf1e1a052c168c6d91d2d041e0e8805d029e027498e40cd802e0462065c4cf1d5502e60c58ed281671d5c785409d899e3c32026cf0b014636746cf804d1e1a102c1fe84091c8a3c1c78880d10192033c1df824f1e0639c47698f130c7e156c16480b31e1e02740d68fd1019a134402c8eaa81673c2c0268f0d081639140688f0308123c441fe8f07049e3c4c164846b019e3b4c2ad80c91ce201b405984d31d5601640a281a90e6d0276785804d1e1a0ff4783840b1c8a01241df809d245a033c769855b01a215ac06583b1020e3c12026cf0b014636746cf804d1e2210341ff8e451e0e034406480cf077e13247818e711da60fec26784c71e1e19042ac81ad1d56016406682c91e2602e42de40cd9e1611a403680b30dc61c3421d843f0a063f6c78440b985862cac77f404d9e16028c05c824f0b62133c264863519a23aac78780d10192033c8168e1700b23c0c7388ed30c8e1bdc16882c3009a3bfa05ccf0b0166028c6ce8d9f1e2611ac2648f0f091e3c1c7d683bf0b3a10142678eab00b206dc2c88e4501723c0c06680d31ce23b4c98e806d0ab2145c74b805301963c1416a860e8a2f1dc470840cb813e028404e922d074502e602c8f0f1e263c2c059809f01420274175863f017239c402780cb245a3b4c1d183b11e0a237428b40b99e163c4c31f8f0f036e016423580b300da145c78285f501723bfa2c8cf0b08d602cc06880c9019e3c0c7388ed3059201b48b38590891f13247878f0b08d602cc2008e4501a203240678f031ce23b4c31f84430c8e156424746498c723ef22c8c0490c8e10ec21f8f09078216441f684b91d2d191e041826d1dc916463238b030b223b92323c3ef25be10ec4728e968c6b391478584011f5a3c1a2f9c08f1a8d106678f85750fca18b42c443df802e2aba1bdc23301fd0d6e0318dd685bf48b41ad41ed897e0786303867d0ce619ec33f86bf1dda3edc11992b90c5a0dec08e800512ea071e15f826f0559047633f86730b124be41cd82df2231009e303868b0a5e023c013888f1f4e071c688867b163208cc1bd40278c0e009c0f081ed023a08cc297808f0342209c6fd88b31b2e10b46579232823b009c0f6808f0c0e209c3c683df0a5e346c07d823d1bf6078445984731b2d00a61199232804f04740148027003a17ca08ec01704660474012808f0d162c2c6e7411d811e181c41384191f1e14bc31a842d0f1a0f8c7e7811d195e068231ac6070d1617743db44198832483c047868b111e) (ReplayFast.packedGroup 6 0x3de34886ab0f9e3e5494687d10f5e1e7c68c809d20e6452c8f087df1a5e1234101835f0a721d02049c0630d621f3c7ca87d70dca1f443d7879f074a15cc6aa8d190fba086c3bb805706ea03dc0c38093138103de3ff853d1355024e3eb86e50fa21ebc0c3880d02b5020e04d815f033d015e02b82130125015e4b4808312ce015c4b080f701f1024e07d896112ba024c4ad83db0106259c1f592be81f703ec084c5eb1b3103ee4b4809301f3020c07c8966812704244ae809312c203ec041896712d6437430881828127009c049410992d2015c4b0808301ee259a041c121010604cc4b040838212020a099c0a901050486090896100be03a42874083810604cc4b0408381063edc4a0413380ae25a42c1895d12be0f6478f89631a7a259c24385c88243015c10989688213015c857896880af3a44354816900ae258c0c185730212259c4b5855d0436173a084c083128225ac0c18573021e1a44893921519f21f443eb86090f5e1b940c3895a81f734c44af4057830625a40b480fb12b225ac30e805681f725ac4b490b90fae1b943e887af030615cc08786931f46086c1d287f50fe6024c30e82950bee09f455e896705c6255a07cc0fb0fae1b9407c40fb8bb2449c4b540f992b617640c188c912d503de07b91430fae1b9407c81830c2225aa07cc02712821764176864312b2121c4af896b03ee42ec0c140f789b23d842f840e98bce017a054c0e900bd029e05380a90c6d03a62f38da681b3087c59f40cd89321592065c52f0c1217ca05bc09b0a6d02ce013837a800302cc00080ff04661992000cad3016e000455984e10d621f443cf90d3030502de2eb8ad2800302dc8b5800115a602cc1bd40b780022b4c1e282e68003032c0008063016e2b2c0598aa71fe6259c27581790d61032e0598aa7016e2b2c54a8ff312ce13ac2eb86b10fb2178491540bb8306043c67c40b7a44e277c0fb88f713d502ce574810f224e1f443d7879f0d22060c0598ad3098a16a2059c02705cd0276308913c81272504041c36f12ad015e02b895680fb07bc297808f033e0c1c36e8d3280af0df423b404d802e12f4556403795fe3b52017c0a105ba251a009c0371c8a3c2c009840b1e19004e01b8e451e1603040178e970062004c2648f0f0e0e01f201bcf0b00ae3c340598083006e3b4c026804900d20564755802f1d2e035c0498f091e16119c0398013049e09b41378f131dca3c0c16480c70c7e1c2421381b7036a3bfc7878f0508f2337a041cf071e16015c1fe8f0c80af00dc05d8ed2806f00dc73880b71e0e027478585590a620744026808300b2015c7558e4501360efc0ae8f0d0ad61024788826f049e3c0c789863f1226166495185e30bd202bc056891503a605a44874083813a3c2c2ac80c501263c2423681ad00e6004c39b80371ce202dc783804f00ea0274298802f009a36746cf82c101963aac0668f130592020c78140cd877e1cbc127847b0d4616e40588773099e1344808868725d204cc299820b0655032e04e8f0b0ab203140d680130ee200bc7088e96810700dc73880b71e0e013c6ce8d9f059e3bfc04182a8816f00dc738809d1e16156406280931e1211b40d68073005e3a5c009843d0802391404d83fd07fe3c34788815d04de3aac781805901ae07c4789807d0e121c7416085190c9218c204ec09d01963c3478781d102c2391401780b70135032e2648f0e813b00dc7384093813a13240498ed31e1603140098f0f035a15640ed80cb0e4d024e78580931e0e02742008e450177059405d40cb813a427c264807d1e1d02ee01b809b1ce102e600b819a813b3c2c78683fd01263c1a04cc0b50e2d018615182c90c7a01fa01bc061006e00bc74b809d01ae3aac785826d1e22013404c90fc806f00dc7888061005e3a5c04e80d71d5602e47858f770133057416a403780c23b940178e97013a0364760807701ae3aac05c8f0b017600dc009804d04de3894781815d02b20a8c04a8f0d1da61bfc2ad873507561b8404c81ad1e0a0bd4787875b01950186722802f1d2e02e478580bb006e004c03086ef206e10940498f08813b02e4049809d1e1a02e478580bb005e3a5c01b80131e1210fc04086fb0e0218ec28c80f90816391420484db1e223ef4137824f1e06032e31f8f1281733c2c0178e97006e004c78384010eae391437d863b07fa0ffc7868f11017209b407b83311dc902e60178e9701ae032a05bc4d302d50276785809d017600bc74b8037002613242678f0f1d5601f406b8715206e1c3c3ab808101f23c1c21d84a700921d0a04ecf0b1c8a100478380bb012613247848f0f084a1bec858807d805e3a5c00984cf00f9024e1e0802f19a20274264828901263c344708e4500920fc478585df01671024788409d9e1e02cc1e0847301723f6c28185111e1600bc74b801308d2027475583350912156424080b71da60634738409d805e133c04e88e106f102e66688473078201ec017843b08a2113c2298f0b1ce202ec23480b71d56133c04e80e911c2012446383f0816f01b40178e970026013406b81b70e120484160871509aa40dc4728ed281670f042398d0a812713240b08f0c80fb3f14755402f805e39c40c980930a5215b40a0802f1ce2064c0498529009a01f472280fb0ad901f60178e7103263b4c0c78ec1034e024c2aa80131e16)) (q (ReplayFast.packedGroup 6 0xc840e0920d0c6609dc65085ef1e8a3da47b386cd126109de193832907e507060f9832702e6008c364810d241e0704194802b0aa609dc0c583c706c509de193832910e600aa0f9c67f0f3505ce1838023064e07cc0f1832900560ecc1ca83f50161008e03c827715b2330433f89e904ee2b648328023064212543ed83ef067203cc03dcd2100f601d418381730882086c47888f311ce197c42b4277804619fc4f48627225a14944998d6a84a7026c1e4806884972a741b68b6480871a2c1c3858f0f210026021844100120e7211fc3611ae635fc2bd42279a4e34a4365421f832e0ee2102c3d3056107c69818661095d076e1b6809683a70afc22d82b6837b491c15b41418b96291a099c37102c104860c1810f1a3103ee6488c8a812f03a434f80fb130605044bc81bd012e261c300898b0d2e04cc08481210a5e074c4be85350d9e1f9c0ed8981075a26120edc983012e261c48680e883a705044bc8983012e261c300924d01d106f60748983012e261c306814112f2180485f41419306262c0a0861d130905060998109090204cc084898b13061a5c0a084d9037a14c43678903224906f6074843b1306025c4c381bd08360bdc4c085e70a8906f60a080e909e225ec09981091316480c918897c812f050426c81330212262c0908617090e025c4bc820520ba07441d48377076a25da04bc1330212262c04b84870a6a25f424e85310c2e04842908393130a106c2264097931604cc0848697090e025a0a0c0e90f061a7c07441339a6203a2090c0e90d3e04848d28980824303ec2e5898281f73c7c074c989021e03ec4bc898b02421f5c37280e9130e23244c240e981d2017c4c041219316449c4c440fb930a03a44c089891316024c08480a9130e149c08780fb12f618143fc87f709c2354c04e91611f8e47843e8848b08fe06e4163877b0e1a386c1e88fb908b2026c20d82a7097d03ee07489811312262c19b810901262612074c0171312175c4c58057224e1f443cf87cf0d2203ec4bc822512f614b44c2814101d20cbc08484ef092103ee4c485d71316015c1ba8943224e1f443d7879f0d2213144c240f780c61ab2074c0931312015c0748987232a45143df897d0f3e03ec4d889810ae6161411283d122de25ea074c0931312015c07b898101d217fc287897b240649344be40f7812626241ba89430c0649344be8535083a1ad4880897b0496260a049c09303b61e7c08780f702d2449c68c87d7043604cc30181bd061e1ddc29f80570b9e187409041bd83b61ebc07b879f0d22043c09984c51a32086c2b9858507a23a4458d81bd18ea25ec1b5898e837b25e41b5898c8267076c3cf810f01ee346410d81690266250c1b6877700ad03de0498133021e03dc4a6868b0bfe17740de81d281ef03dc1bd801700ae0db44c040f7802e015c1b680271301024e08781f1002e015c89387d70f9e1b947ca821f0a8e46548a582eb06da14c407d8093047e2692049c1f1043e005c08791270fae1b943e78f950a8e1a4430886d1074e452c321855701ee015c1b6855501f605a432286090125087e00b821f00ad03de08789950ffa03da0f8c01700ae07c410fc36d130d07c602b810f224e1f5c372919506da03ec013897883b71a44087905483a7250c3f787f10aaa076c0e98a3c83b71a446e9910d0bb63f7c3118621018a0df41c486250e4e411a0e9c4d906da1f5402b41bd8a6a25241b7897c836b00d402b41af8d7e18ba0bdc1af02f506c60008ae6833307146764047808e06620d3c0272205002600482f8830f1e0487c417980c6449a0b1c36d021105860b58acd2026058c56584151f6e2b1430a816082d7404c0b18acb0aea10520b1c183159e18440b58ac50ae6058c6218a9e82c710540b18acd159e05ac56281790195058e0b58ac5082a1aa408781630c124854567416b882a3bb4563816b20261054660932104fa33d4566416ba02610540b58ac5030e2b347768cc104a62b1a0c3c41502d62b148098307198208cc88e41798b0618e42e08f1f158d05ae8098087159a298c2ea816b153e120c1ea904d159d05ae2ea8d17082a10a455c816b0a5644cc567810907a20e1434c829a82d701348068a2082c32b1c354816107a2058c3c6841482c72a7c5668acf0d220f5405d41619a0a2b320aec6b12066066a0acc10f0002060c435853c821304245cc8159002e05845aa83c50829042608481588043084c5cc81591156005c53c816302ba05340b8802082c73bb400b892c82bb08cc7474159802e2e4453c816302ba2e642eb816b12fe05e4079815903de3314495417986e22d545cd912706ea1f445018ebf0cc505ae00b8a7902b205ac00b8a7912562e440ae8b9902c618042eb87e517360ddc3148f9a82d705745cc84ed002e2e442eb816314f22e5c35883750fae280c3048b9b0c8a2e520aec163002e29e45c8815d172e3a3c2ea8b9501962e6a0aecb91219e05720b1c01714f22e445b3816317320f5478f8b930426405402687a50b360ac468b897e82c72e442eb8b6707aa2e6c3488cf91729057669e815c82c3005c1b88a7882bb05a45cc415986e22d520abc6170b9a44da0aac4970a3e107c228831e81b303644fb414d88ba03fa0a3c37100ad03e61b680f8828334641b6898482670dd407c412186da260a07dc05706ea250a07cc01700ad) (q (ReplayFast.packedGroup 6 0x3f418c4037804601240c58037077203f41cd803b15fe376a01dc0770092044c081857d0d4604540c78023092a1a34436832b04163fd201bc0370092062c0c781131fe6008c9318077052a18b403d80a1019a1d941218ca11ed23ae47428f391dbe3d444808f5d00b206a4164803a819b01dc01b807b0ace028676285ee80f70124089807b19a20efc78c83ee80f701ec02484b9006e062c08181131fe6008c93180770c0e3d841f0823d04a60e3c07f8b4d0c26274c4ea89a9060e2484177407b809212e401b818b031e3fcc011926300ee01ec69592bb0456152203dc62d24c617bc650810100f60ec407e8a1480f70ddc0e9821b077203f43d640378616012408180370c06063c01182bb19c61e6c0d78004806f4c3418780368093125495583bf0091014e12480690192068a024c053092a4aac29689050c4e3fcc01180a1060e01241f7805f0466181c01a9263257603fc129818d045e01ec055c05706da03a203dc11709490126011805301420c1c01a849525560f448ef84d90a5a2414313801b0112431c1f480490366068c17f82b703a20a4c05781bd22a217141c9853102e605a435887d90bc201ec6eb855f23b102860298307092a4284047860900ee008c699804f0f9600ac0c289e9213a001203dcc2722fa3222029cff30046498c029802301fa14b44828ff30c4e0e6c57f8ddb13fe01ec304808f198a105c93e8df71a6501ee011839b092a4aac14a83ef0122012473d87c11519014e24a83bf255501461ea858a809f45b415f4037a4f64342014c39b006d008e028804f0052008c35384950d1a014c03d80a10f260c12050c8f7136a0ab203dc05300a2013c01480230d4e12543468047123a0f2c1824047808e0ab2029c04f0462014c4f4849500461a340298ce90d4e013c028802920ca49cc1f7852d067203cc14c8871106601ec0754067a1fa0ab2029c6c3009e008c353849507ee0fe402980a10679014e028805325c20ab2029c495009e1b0c863802907de495c35f8fd900461a9c0298ead00ce0286267928f0559019e24a804f0d86431c33d80230d4e10e411180e680a7125436084ef0a9a0c8c16d82e11a650146014802309e631f423c805107ee014c36086bf24ae3ab48d581cd24e639041914053892a1a3412391d480a331f423c868d042e0fec3618d80809f3fcc24a805100a6013c03383390d92096424d406780ce014c12c8f76809f019c02980290046014431384950d1a028436086c90c1233a419c83ef009e096420b91128143125402892ab0a5a1a34050809b1be50286014868d0d961afc585873d1fb2117a033c05300a200a424a80670d821b0c19c81c7011a1fac00292f9023a4804230408d8d820c1c15f809b0559019e02980510052008c35384950d1a33a403386c90c120ce41f7804f011a0c1c3f283950475023602884950672008c029868d19d200a41f7804f0c4e1a9c0d181a124fa06ec0fe823a80cf014c01184950d1a33a402880290676019c15e808d012345d4955408d804624742d786a7092a1a346e583e5025638da033c053004624742d784950d1a15fc01186a70489014e01180510052419402985ef0c060c2c15c82bf01360ab435384950d1a247410a858107864aaa029c06713d2014424a806707ca00a483280530119019e02884952556019c301805100524194011873d013e02340488052813f1a9c34681111239019e028802920ca008c35384950d1a3284033808d892a1b043618177067201241294067923a044495540518d1a1254353802300520144360891d00ce02163c98211048e1602033c4950d4e008c01480510d82182448e86c90d1a1e4c6b5833d099e3b3a029c08d194101460898253055a1e6a014c52d03c224ca011c683005240948328ff300a601440118329064e0c84382852d022600ac03380ab010a028412a806904f10216011852d00a6044c193832906421c140158067015600a483b8bad1a66033404f8085033e268c80f40cd80a6044c014805100d2159a055c25d055e0bec184819f086206640e1835280cf014c089832706520c8401187050056014435384950d1a0234055830705f60c242188066815719fc13d809b0b5601a2046c6030616094c14b40678d1a19fc24a852d00a6044c19383290642008c382802b00a2019c04d879b056609ea033c6a70cfe0c84194819f203e0fdc0558ca1063208ec17592271262055c89b8b5903fd014e0148e0a80a300a424a92ab1fe6044c1908327065200a402885c5225a008c24a8d770e0a13641f985ef0c060c2c6d7805280a314ac30480f100a200ac1e387aa80a70c6435887d70b26490c498869100a62d648a0861d0b49014e2a0816103060a1c29f861d154500a60298327065200a403a80668053014c19383290052019e1df802a805300a4193832900ce023423a4029864e181c014408d892a14ac3048d1b0199019e01184b9096e068a029c023064e014c02780910d92068a011c3270046019c028c4950c1202341f280512465019e0118067021a013c4d1850882e708bc0b985610f2e19ac7158bb5045e17542084173992a326c60e8c9706ce321a086c023092a14b45984067892a14b4033402386520c9c011802b021a0efc896410d864e008c0b981f30d92043493e821302e607cc301832700461b24086920f0c0e) (ReplayFast.packedGroup 6 0x163e8864d06da001404140778f5e01cc03885f9002e21fc1b688c280db01b400b880f06da205a036c375002e3cba015c025006e01dc015806b83f60062015c07700f61f443cf8077005601463d787dd00a100ae002802500c601ac037807300da3ba43bb90070452086c488858703ea15bc0158ecb031e39fa015c6a50d1e48441e6802a80f7160c037806d00e2205c1b6880f1dd21ddc80382411cea063c7614077802e1f4403b807b00a1020e345802723f6227c47a810880f71ebc012807119ea2c7c21781f480ef005c01d404f9a3230543ee4025804a013a029c0f5009901460a488b4809f005c414884f00930dac425403b915e0db4435403791320db400b884e800b01cc03680710d7e20c40028d0300923432002c83120c21afc04790b524b20a4c00280af1b0500960128037112e13fc27d803503ee14a405b807300e200ec35f88310356077c024d09d035d00ee29d9212804b0094024804f117a0094024804f06da00ea027c0171a2e013c0288053112e0db427888a280a7225c278885a80a314ec44b84d900de01cc03887cd0ef21e241e8859500a2060c3ee887f10d617f46fc81f480a301cc03787cd0f0e1df4450836d0ff1013e42f836d114d0126012891711fe225c26c803509e2345c0b5804d100603d46344025804a00de00b803710f100ee00b8878806f0db445e40258d12005c29d85dc803f005c54d401b802e402200cc01700320dd41b78a848033006c00c8087052a49a420a801f02f21f5c2a0837500c60a54143842a803f006404381790f9e3e541ba801b052a49a420a801f06de29dc6db81831a5e187454081350471007e00c808706ea006c93486bd000234bc0c1401b802e006c14a8063082a066c26e815c80371aa4043829506e62f4c00b90f321861a442eb90330d55006600b8ac880130c541d28639027634f400f85e90bc600245c3801b00320cfc8f290e9004a05bc28087231e6e394c1a5834d06a2004c13880bf1e4208241504025a1d20ab418a852d07ae1cc46e4861f1012027a00cc13b1a7a007c0048b8700360ab42f185e9062a479400c87230a02041c39883d70e7a187c3d94019a1d2178c2f483150032180c0c8849b0cba494c328401b803647940ca802500531a3428090f91bc900962f490e9037e0ab418a86cb0c02180c012827105ca0e8a012c2ad043a187c106820b030e3a9467e401b804a006c87440258d1a47940b78d0880370ab42f4801b032a1b2c301821d004a0834105891d0515006e0c98195062a09c41a4834f055a178c2f483a51fda006c8f2816f0a023a0c7798f370df23d9200dc251055a006c24a868703960cf200dc2ad096602143434019839204e401280190e7e384a004cb870276026c0678e25001214bc8e94009803e09b409d809b154a033c034801b0522007471280291a7a099c21a815f01362a949708315074a4794083823f001100a609d8d3d003e09b404d8aa525c2099c18a83a5015e028c1478e250db24794083823f21f20e7200fc13b003e00a418a80370246173a01bc01f062a04ec84289548053007c18a82791176095c4aa401f862a195c00f8207060643da00fd307005234f418a83a50276026c01d88850276026c98380291a7a0c541d28f17006e043c0a0882b0b96007a01bcf391d0a3c8c5718745206e00da01dc613021e3ce47428f2311520b0c5718a0714921d1c3a2828521c240dc08d801304be00de04a8ef48053083c139402182c60582008c49500224aac01b852d0342023c7f991df05d2014c15689ff10e60242008c049004214b47f98037092a0ba401d82130046004407e839b15fe392c7a1802913a2274c4ea8973081e102c1ee402987362bfc7a18e4b0f1e053c08f8028802312540108d73077e125401b82e90206008c0108d39005635cc008811f009d004624a803705d2040c01180211a7200ac6b9801103c6013e89482350e79004624a803705d2040c01180211a7200ac6b98011086e35940aa808f05fa013a008c495006e0ba40818023004234e40158d73002201dc36b805080ef125401b82e90206008c0108d39005635cc0088fc900a33c644ff873c809300441eb4021897213bc26c852d1fe600dc24a82e90076004408a81030426008c14a868d00920ddc1cd865d074a0f5c03b86090c0e0c1c69c80830d4601ec86b82b506564b54108843704ea171402880870d621f5c3e786e51f2a02841b6802117422e941888b68814321a40ac8ad680a308bc18b8bb500a20db4536818307ba2baa028cb71176201445c64083899a4c8c1fd4049897214b47f98037092a0ba401d8011022a040c10980230d1a01241eb8307076e064c69c807b014206f4266932310e101ee01184950d1a1a8c86b832b25aa08541f34077802200dc24a82e9022a040c011807b01060c1c03b40839a7215f203dc0231a7200441eb84b9006e125417481150206084c011868d01421334991802b10e2084485440778046125434686a310da0cac1058fe6809312e42968ff3006e1254174803b0426008c07e8aff1e7e392c2008f408077057c03480c9033d004601b8ff30a5a008c24a803b097200ec04181cf02fe1afc26784c91fb20a9c0c486bb02f61c940f48011084500ee46d86bf0ce63f6400287c30e561b6426b83990eb637aa01bc213009204540118037060e)))) (q (q (ReplayFast.packedGroup 6 0x2843eb854100c622cc1b68109050e2d92022d1270f9e3e543eb86e50d221f7c2a3919123460e341c5809e80671a4489387cf1f2a4a343ec85e109ce121c89786e91eaa158430d853901860212017c051078a005c027402b93c2006455d4029802e2b5a00ac0c703aa1582005cde100160ff40228ddc8017002c2678de48017379426480290056002c34586890d8a195496b80150bde099c136859d0052002c6c48df11a8237a46f08dc500260b2423881b7018e024200ac02900561b1c33686690d121a3401783f70b860fe400a92e10a0215a412b81e4805f0114014800b0d8a1954363868b0d121a346508cd11c52375470a8e0308b218fc06a4029806600ac363868b0d121a34362802900ca37b46f0824f0b6200bc6ee8cd11bca132422c81651bd206042ac8d7480cb029c022c02b0d161a34969403380561a2c3468de100660ffc9698ddc806700cc34586891bda16c42f740338056002c363865900661304264801d1f7615a2019cde1001619646f2802f849e0ff46ee402b8056336c2008de08057002c01586c50caa19641278ddc8057336c6f0840100560d946ee868d0e2100ae015800b04e100ae017800b00561a2c3449098805f00ac13080751bd900ae01585b71bd900ae005802b19ae10346e6402b805618f432085bf1c3100ae019868b0d1a00ac2068e010e1616fc1f5896d00aa386421d8d0f005e363a019c68b0d1a339c320802b19c20fac4b6870b0b7e10ec661805519e6333c017c2c91ff100ae20383ff19cd002e3348671005e041c1aa8033001600ac66d400b805e002c1d78033026201146ba86891bca053c0124045899e00ce083802f0cd219c41ac402f80ca040c02283f9001616cc0228065006604ec6f0802f020100ce052806500160c4c18080ad00f215540f58ded04d6362466d83b51aea1dcc01940ad80ca1a2434680ad21f21404707840d19d502b600586c703d648ba032c00b06261a241378ded00ca1b64014809b21e90196345868d00ca1c2c053cde107fe3772005c68f00160c2c509402f84d6167466d80131b1203041c186ed0b6242046bc8df080170114017826f04ca02b4053859d1bc2336c00980c10816034c6f28dd90b62133c6f88d4108d6002a017c0ad008a232c2a5802f06360344080402f8cda19a4057802e81a7152c16d83a0815b011405680a701a60fdc07c86c70d161a343628ded021a378411383ff01b1043636380f31e6503e60568045014e034c0e481bf04de03e43478d4119b635d40a18e9081f31a2c346812f02ce37841fb8cdb080203664678ddc81a70bec1d040ad814e1a2c34480f8814f029c09b80ad014a011436386690ce21a24346866f04b2475496488ef039a135c2b48500814f19a433880a705b60b641aa40a7808a1b1c338868d0d1e029c069825923aa44d41fc80b0814f19c4022825923aa1b1c344868d014e14042b484cb0459029e363856d00f31a2401440458d161a2402285ef1bda011403ac68b0d123282022c68b0d1e0c2c06c804500f201d435c88511b2a36fc68a829f014e20f442388370c3a38a2022c04501b20434068827e81b309bc0864045821a09bc185868b0d1e0c54022929d1bd90116083810d022209a418a80ad0d12184c18586c70d161a246c480131bda167c6f88de101b200ac6a083411bb21c644778de91aea15a42ac85cb190d00ae3468045099e00aa088c6690ce24952086c6c70d161a343628cdb1bc210046ee83eb19a225b422f410784c6040e132810199b637b42068de081f317ec6ec408380f60db40414007818e001a03dc07b02c103de00b92428193005c06440bf89c202fa078c0212486018c8048c75019303241b88b4e81db2bdc53d8b8516ee260434a906c81d7021c074c0171495039e29192788123080404840cd8b8e15c405087d70b2624d2064c59714e502860508063224e005c011892e817f139c02640a1817e03dc3498063224e02845fd83710191028605f80630d62449c050816d23c503260318017230502fe05080630d62136479d40a180c61ac48939188808f19fc0238d8a800b001429e409f800a3a7a04ac0050985024600286da810b001481c402b80563792041c5bb021101ee24391fe80ef026c1878daf043e0ab43c5917b005101ce68b81b480e32fd41bf8bd480df0f54165406d802e423a028cb8d002e2b02027c03b01d9012655d836d170900fe00b89f480770dd424f4037802e2e3a015c03f1a4d009607c80e8800b009400b8049000900961b88005804a0014028810f005600ec833889080570094087802b000a00dc043804f02f224e2015c051004a00dc015808711221a54002851a805700ac01dc025000a05e402889268057086c01b8025000a00ec2e7802a807700ec0128005006e014448f808702f224f2028c0170076014443b802501662072028c753006d00ee012800500761764356403b804a1a4401d801710fd00ee1b680250d22230a015d0b903e90016002802b0fa2005c028803a80571a2c3e8878500de01cc015801706da1a2c01286a9036202a43e8836d02c211243c2806f00e621fc28585dd10bd00ae45c88c30bfe02a4084850b0bba229a002c03700561f4401280870eaa00144488927115e01bc0388368800b0094043806d052a1f4403b87b50eaa001400b806f00e2212443f83691095) (ReplayFast.packedGroup 6 0x1f443bd879f00c601bc0f883db26060864079865b0662401c05d406f801a01ac00c8007074a02843e78f950fae1b9403182952516356c5b68b6f113a00145b9400d803e01ac05087cf1f2a1f443d78019001a01bc3488071010e0dac5e287df06be41ca043c36b178501c605087d100c60f6c1128017017501be006806f06d62ffa037c00d0032018c05087d10f3e160c6aa836b00e1003600c801f001a02843e8879f00c601bc68c89bf04361ddc1b68aaa80df02843e8879f00c6021c618821b0431003600c806b003e02843e8879f00c601bc043821b06da048410c900701e6001c1148ee90642018c05087d10f3e086c2c3856f0ef630bc47680cd18521a94056802b1fe2003460d40878eee0522037c01f0826028200fc06f00322d8c1b6801e80ef0b1c0dc809e80df005c03580a10fae1b940318007201242dc945804d00de2adc8ca818280df02843eb86e500c601ac00b90b7000e4024945804d06da2e048ca8b7a80d701ac05087d10ef601bc0158343003501be060800680d7001c05087d100c6006400b806b04361bd4037836d142101ae1878603057e47749458076803301ac0b480a10fa2018c003801906da00440438b7b07b21bd200cc16901421f443d78573000e018c3cf8d1904360062043c21b11660c1c89f406b802e05a405087d10f3e048410d87af0306001c2b9806300333e346aa4007800e01ac00b84330305001e2d3808701421f443cf80631a32086c3bb800701be006407589ee800f169c043806301421f443cf8d1904361ddc003800901be00648ee80931295037e00391e50b4d001e0358007002e4a7a003c06b000e03e450440078b4e01ac043806301421f5c37280df0c86001c30880ea81bf001c1b680de81f30db400340f1872600aa06fc5a7010e01ac05087d10f5e1e7c03183a5141e282468c907301be151a075c36d141d001e2d38087002e01ac4f780cd13ce096400989d90306021c05087d70dca1f443d78063067e0e948c89073000e151a035c5a700d6021a073c0e7002e3fcc07840e780c61aa427b812909ee05b477585ef07d60c92046c307259e023436082ad04d207e41dc83b32586162423d8d0081b3180403640d597460db406a40c18c06030206ac01715a9034e7a78f490a0a3b22068c0c10055032e2ea80ca802b20b46368ffd08e20b2400a40c789be03d4225400b80163faa061c00b0925030600585dc817f002c8d340ad8016128a053c00b1d490296005888e8123002c3c540858016488203ec00b242101e60058fd080eb002c7e6406d80161b2a033c00b23f5013e07a84ad066500fe01780b31fe600fc00b810f01fa013c033818300ae13b449786b10fae1b9401b801723c246447e382eb108601ea033c04f002e043c01f82210d2a0db435683750fae1b9449789fd11922822027c0370a2900fe005802f07c6181401f821b006e005c027839f23f6403c033404f87c6009c1c8892f13ae1054173912709ce12ac24387d1005602743a68a55030603cc83d403f805e03fc01f814d08fa207c0b8403f805e03fc013810f006e005c01f80bf0d621f5c372804f07a20ef4032c92f082a0b9c8988238809f02fc35887d70a8210541738487082100fe07e803b8eda132479d4037805e1d4c07e402f81fa00d4043802f149500ce7ff92ec805f00dc01f8087060e00cc03e88b3214600ec1b681091ffe1f3c7ca808f006a00bc6a28fff0fb217848ab85610056074400880e6806700dc01f8087074a00cc5a08c89124a309c34a84e70d5e1f443bd804f0276477465685d902b5013e61389c9040a00446274033801600dc01f80870d2200cc30191dd0bba428c01586af0f9e3e5401789bb20da004402640338d220c1c01f80870d5200cc2ec8c851846139c2408fe122ae14c40158011259e20d2019c03f010e00cc6428c23090200441f585ad1e9500ce01b803f224e0c1c0438295074a05f402790a300a2019460b88e3052a00ca032d1270fb217843eb86e50d220a5469f8f550c32186c0b1801506da22b200ac82d21be00540d6808480a3201c4d2815b1375013e1d2813b03de0ec476c8f3506ee030c6eb8f9b035a186c0ec874905e100fe087803f0a5207dc183911b06ee37f46eb403f806e00ee04391f8806f021c01a83a510d2299456b8695006e2b4c2ec803b20b21f5c3e786e51f2a03ac14a8005030500ee27684e709c2015c0b084fd155d00de01a8087236200d4043831514ca00dc00881a7154100de0058603062a4b3c2ee8057005613b47c987d10ef600448058aae805f002c187860308061774015c02b005e00fa015c03b087600ac44b84f1009e120401b858307aa17b201bc02b112e13c434f803b006e0f4c8d28c36806f00dc015889709e21a7c01d843b00a1013e0278035004101468d283eb009e00ec7a584810906319a027cd31005500ee01d802b0a5e013c20c8e76809f00d402740499ba219cc8d2403b806a092a01bcd3d005500be1b8806c805700bc0158017211e2a2a017d0870057005c017804900a200dc043802b196e0ddc6be835a80570144017801700ca00ec015406580a2021c05087d70a82018c00b830700ca058403c821b116601d203cc01700a2021c05087d10f3e048203ac28715390196028808701421f443cf806300ca086c1b68d19171101961838051010e)) (q (ReplayFast.packedGroup 6 0x11c08c80e31a9600dc2648cd1008900e6000803d006600ec78f83b5077200bc44b83a5003a00b401f8d990bd609941f5804700721cac02491171b0a13240098401098233446cd805b1c7a396472781ad03ba03141694049805e0fac01d83a5128a01bc72f8ee302a63aea01cc001005e00cc2f583eb007a3c7c44b82cd055a1324668860b0072011406840478002225c02384cf1b49011e017894500de3d2a01cc0010d42182c068805101de030a019c52f002e00bc01f80b7055a000402492c31e3e00fc017803b0d3e005c2979135076a0ee416d8047038a013c01980510071011e2978017005e067400591c080670ed41dc82db038a02c402780510066011c078404f876a071405f89fa807f345c000403da3ba000401788970076168a01ac08d014900960008487112e13641ec84470f2a0d1200fc001002e225c27a8161003e121c01280350c02182417340358002005c44b84f5003e1a7c800807a804b000400b889709ea058400f8487005e1a7c8d282f320023c7c56985c515662b6c1ec85711e52000444b84d91c36034200fc001112e133c00080730d3e0bcc00f83b904de361200fc0010d3e0bcc68b83a5003e026c136826704de004c74080219de20b1479a401f80023c7c03988972602062c0ca84c70992334403080f0803314d40194015890e0e5a006c5310a6a00dc66880f08013014c0b040079e3e0002002d283000300bc00b803f001a002401a807725160db408480150042006400080271dda206400f8071009e022426d803d072e00dc019853101e20014032400180ee00d41838001259e0092000c00100ee0db400c8007003e0f6c0048035251601c40108109018e137c6d580370efe1dec2a18795088a20b420d853100d9001e000807706da008400480cb000d01de196803e80e30424242801e808b018406984010a39003600b800c805f005c109802e807b14d41e991b2807300e4022803c80c301847a9406fa3da1742036c03301e101ae4b781a280cf3a0479a82a31de1018e759813d1db101867ad85051d99017e00b8ed08013005c00440518a06407a015c4210055011e216802a808b153c01540398aa200aa01bc523005500ce24e802a805319cc023402396f20062008c03900c100260048050801b003400481b0801b0034008802b008a4a2c0b08023000d004600880330d7e1484304806c8023004402f80008023018c019800d0052002402281b125163bb4027801122fe4a2c0b08485002200dc1cb853124620a0c40c808900cb294c4cc40298056181c006802902c20114046806680c707b40068161005212a4015402f802200fa014c0270066480c0088028804745140198027004600a429a8c7f0001008e8a280330a6a121c011802f0d3218ac8ed85c522e2079c000405f8baa120c00683d5209a001a004c009008900d600b8044801300d48ee80090049000600080d480a300045da404f8002184a022c001063100fe0008236806f000443d403380022aa2017c00114d900a60008ab4804300045dc401f80022dc200cc00116fd005600088be801b0004575400780022ec400b8148800b0a0c0154001800a02cc00085a6800b01c4000c007000200140744001801a000400a80a10fae1b9400286a900be037400b8064802b00142d0400182ea0002006c03f00010016000803f0046000600680b300e2007c00682950002005c00383a5060e00a450b808d002a1824297808f1166036496c821b03a2043c35887d10fae1f3c3ec86e51f2a1c7c00c804f02a2313c62580051891006600f8029000e27244dd809313850056003801f0052285c1d280190042018c050801500a2271200ac0210052006401b8007003e285c006829501421f642f087d70dca018c003810916d222b400a8ba0804300a400c8007003e285c01980370fb2178400b86a9004200bc5b48ba106ba20b201bc36d000100be00f8001002e001c1b680ec8033007c00b8009003100a6945800c803f0034059800106e20db40038b5700020db40068007060e47740f783b106ee00bc05087cf174a2e845cf8f951abd003600686a900520a7400f402986ea000200fc029067e000418e8695002e0dd41b683710d5e1f3c3a88347021e24bc00f8045006e0b9a014c0170052018c4eb402984420284000836d001a005c00f837106ea01ac05c87cf1f2a1f5c37280290042205445884dd000a0b9a006c06b0d2200a40548001002e043c89387d70f9e1b947ca837506e201bc8b590c110360032037c36d06ea043c0548a0b22ca2822035c017125d00a600080071409000600b8001005202cc4974001805202cc00b819b00de00a403580170002060c2708fff0f9e3e5434880b3002e151c3ef82eb06ee446c509406f802e01ac000816109ba043c0c18487013900a600b806b0002001c1ef802910d201bc0b084dd00e20e9453d8fff0f9e3e543eb86e5002e043c0c1836f000901c600380f680df01ac0038029002e000400381830c22151c2bc82eb06ee446c1d38a8e80d701ac8ee80170012015a035c017000e01ac4588a7a80d7005c003836b151e02cc1b789da803f060c1ba8a0880331aa40554015890a2d2c00a400da2961f7c2a380772321001e0068011000d00360b480190b06018c035801f001a01bc0388e6d01ce025a038c06f00320322037c01f0142) (q (ReplayFast.packedGroup 6 0x393419f8e2f099e38d406b84c91caa06dc0938715206e37fc6688e4f001a002c21187570a3a38b4316818d001d004e01783bf00aa1d8c0219030802301bc03680050012086c00f802f002e0a2c008808480130014035806f099e004c004867f00320ab2009c06f099e00147678015002301bc1e583fb00da01c46b784c9001a000c007400980de000c00280a7064e004400480131c850046006806f0992133c036802f000a02bc051847b00e2021c1a9801b01362b44131826719ca0a346bd8e25248a00dc008401b8006395463b8e591c961b34012401380de001426484cf000601b419f80171f5a00ac1fd83bb0012393471a8e551c5e010402c81b701ae049c38a80950402080c00991591c8d002603783fb003a005c036802b1f5a3344264800d005e026c034830d11aa01cc0058945004e01ec75080f50035000e03784cf00da005c005840100063ac4004800d128a1f2409f807100563a6a004c0170f1a01da001c06f00161034267806d000a01ac00b8fad00e2000c02b807906e20022001c00300ba01bc03680171b4a0084258400184da000200cc359002b099c000401187d60044005802901150046002833f1d623a6c73e81251dad003e63b80891cb1003603380788013013c2438050800b0014022803a800b01bc036802f0036001403380790022001c0198009007a013c0298051090e003a004c017028e00160198017000a04cc00480050022019c03c802f000e01bc26c801703ae00342af87950ef6008c00a8b2316720064533402380de136400b8b2714d62cf400cc3d91b5500260028011000e01bc26c8699070200240eb800d0da500260028017006604ca002c06700f200cc017800700de136400b801b000a019402d8009004600c2002c02f003600440338079000e01bc26c802d01ea003401f8005007201841ba8571006a415c00c8062807f01bc26c8017002a01fa016c0170096011c02483d903fe121c4624019805e0062013c025004e002a00cc007006601bc00b86090a5e042c0478083204e209c411824d23960924844825b010209c2008c01106e20064008803300de005c56b802d00da015a016c5cb0ae2009403784d9002e04ec01785a3156e2ba41ec84870b0a199c5a540198022001c02f4011800e00cc0338079002201340054011805e006c037806d09b2005c00c803f002200b407a80228033013c02884870015003600c800c811728942438a268113009407d861720d1013601c848700c900a61e984810099007e00f8028810f007c1404083803e49f2040c01f082d01fe00f808a8003364c000407d803e34ea03cd001000101de00f8a1280e7007c91e4071803e483a037c897000101b627c800080d71a8400040678d3e0002032c01f17c9018e00f8bc480c3007c5f9405b803e2f8a029c01f1329014600f899a809f007c4c9404b803e2a42024c01f1529011e00f8a8e807f007c54c403d803e265a01cc01f17f100d600f8a1c8063007c5f4402d803e3002008c01f17e9003e1ec93268017000468b8001112e000401d85eb0002003c017800b1e9601bc01d802d0bca14bc66884c900220c32005c02d005e002c74e82491ca200c400082491ca2378c00780350bd60fac21d803901323a0201cc457012100d61248e51001e13241df80351d02294c0cb8011831a004201ac001003e02d43b78cf10dde0a5481b808108760fac3b18105079e09ea019cd31000100b6000800b005a00cc04d8d990bd601aa019ced91ca202f40058e9d0062003c2678db91d6500b60178ed900163a747a5802d1ca2133c36a8eb2805b0004007809b1c4636642f5806e801700046cc8001002e378c0108f4b0d66003c2f585e519a200bc037830d0016012a015c3fb005e4242010c5d323960004359858d00f90046030802a801f007c000801700223b64010800f260204ec0178d312122483c237803a804300040178d31099e3d6427184e9009900460078e51029e04b42678f58801f00046cc80170276003c00880631d3a1b64051802f2532039425090911bc601e2008c001005a005c0078ed90276004474e802f0d3e13d4004809b03ae3a04179826704da09bc0108012805b005c0078ed902763d640a2814b1d663a74008c0e1005e4a62007c0011a6204ec04d813b019e003c0168068801f007c740813b252e06fc7a0800f0026099c12f82631eba3bc479a806700220b1c03f8f5f0c7216fc272400f803e2ac4759813b252e06fc7a0920f019e49f426a8ecd01b6069400790fd1de1003e1a086f1001d009e2438c34804b005c00f91e68037007c00d402387b2143200fc001003e00f4441401f806607bc00f81db004e008c01d85c5005e00cc0fb803d003e005c1b68e8b021200945c04027804600bc01981f7007a007c00b836d125e2e045d28027011a24cc07a8083032a3a72011c001007600cc0fb803d003e011478f802306da04245ce8ba10c2e121c7af402380023c7c01d803f003e17141ba803d00460db4000801f112e13640178ba916fa282c2b880f520ae00d45b740238b8a00bc01981f70072042424380251ebe185c01140458bd6000201fc03303de00e404b403b9b32000201cc36d003d00ce1dc830700020ee4019826f1b3100de000835705e500ce0008d17000200e401e803300764b0c78f8017005e225c6cc85eb07d6) (ReplayFast.packedGroup 1 0x33000e0014004800100060014037800900da086c00f801100fa01ac26380750026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34059 : (runProg 6 (evenMask 217) (s34059,get4 s34059 0) p34059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h84 h92 h93 h99 h100 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4011,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z5227 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1831 36),(R Z5651 u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2812 126),(R Z6610 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4313 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1032,(R Z5337 u93 93),Z1032,Z1032⟩,⟨(R u36 Z2041 36),Z5838,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2961 121),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4624,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1213 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2294 u100 100),Z6052,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3380,Z7572,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z626 78),(R Z4820 u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1560,(R (R Z5550 u93 93) u127 127),Z1560,Z1560⟩,⟨(R Z2556 u117 117),Z6344,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,(R Z7808 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4211,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z889,(R Z5246 u127 127),Z889,Z889⟩,⟨Z1888,(R Z5739 u117 117),Z1888,Z1888⟩,⟨Z2839,Z6696,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),(R Z4380 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1087 30),Z5367,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5855,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),(R (R Z7134 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4684,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1265 121),Z5466,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2382 126),Z6120,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,(R (R Z7648 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4849,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1604 u127 127),(R Z5574 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2626,Z6416,Z2626,Z2626⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4244,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z5298,Z915,Z915⟩,⟨Z1931,Z5771,Z1931,Z1931⟩,⟨Z2897,Z6789,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4417 u93 93) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z5395,Z1129,Z1129⟩,⟨Z2186,(R Z5872 u127 127),Z2186,Z2186⟩,⟨(R u126 Z3197 126),(R (R Z7322 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z550,Z4768,Z550,Z550⟩,⟨Z1358,(R Z5498 u127 127),Z1358,Z1358⟩,⟨(R Z2426 u43 43),(R (R Z6194 u28 28) u92 92),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3524,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),(R Z4888 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5603,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2659 99),Z6488,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3828⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4284,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),Z5319,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1975,(R Z5788 u127 127),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z6859,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5412 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2256 36),Z5998,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3326,Z7453,Z3326,Z3326⟩⟩,⟨⟨Z585,Z4793,Z585,Z585⟩,⟨(R u30 Z1450 30),(R (R Z5520 u93 93) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6272,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3654,(R (R Z7763 u28 28) u92 92),Z3654,Z3654⟩⟩,⟨⟨(R u78 Z785 78),Z5200,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1746,(R Z5631 u127 127),Z1746,Z1746⟩,⟨Z2697,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2697,Z2697⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4031,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R Z5231 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1835 36),(R Z5713 u117 117),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 Z2818 126),Z6664,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4328,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1046,Z5342,Z1046,Z1046⟩,⟨(R u36 Z2048 36),(R Z5842 u127 127),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7001,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4640,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1220 84),Z5436,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6064 u28 28) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R (R Z7591 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R Z651 u93 93),(R Z4824 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1569,(R (R Z5562 u93 93) u117 117),Z1569,Z1569⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6362 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,(R Z7844 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4223,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z5266,Z895,Z895⟩,⟨Z1897,(R Z5743 u117 117),Z1897,Z1897⟩,⟨Z2857,Z6710,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z326 71),(R Z4392 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,Z5371,Z1105,Z1105⟩,⟨Z2138,(R (R Z5859 u117 117) u127 127),Z2138,Z2138⟩,⟨Z3071,Z7198,Z3071,Z3071⟩⟩,⟨⟨Z522,(R Z4693 u117 117),Z522,Z522⟩,⟨(R u121 Z1277 121),(R Z5472 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6132 u28 28) u92 92),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3470,Z7654,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),Z4857,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1609 30),(R Z5578 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2636 u35 35),Z6440,(R Z2636 u35 35),(R Z2636 u35 35)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4255,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5303 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5775 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2905,Z6821,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z361 71),Z4431,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5399 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5964,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u126 Z3207 126),(R (R Z7354 u28 28) u92 92),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z557,Z4776,Z557,Z557⟩,⟨Z1378,(R (R Z5505 u117 117) u127 127),Z1378,Z1378⟩,⟨Z2431,(R Z6216 u104 104),Z2431,Z2431⟩,⟨Z3548,(R (R Z7742 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R Z4893 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5610,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2668,Z6500,Z2668,Z2668⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4289,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u84 Z1008 84),(R Z5323 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1986 7),(R Z5822 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z6876 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4533,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5416 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2260 36),(R Z6012 u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3339,Z7510,Z3339,Z3339⟩⟩,⟨⟨Z594,Z4797,Z594,Z594⟩,⟨(R Z1473 u61 61),(R Z5536 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6288,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3663,(R (R Z7768 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z791,(R Z5204 u117 117),Z791,Z791⟩,⟨Z1758,Z5635,Z1758,Z1758⟩,⟨(R u84 Z2705 84),(R (R Z6558 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4192,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5236,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 (R Z1839 u35 35) 36),Z5725,(R u36 (R Z1839 u35 35) 36),(R u36 (R Z1839 u35 35) 36)⟩,⟨Z2827,(R Z6676 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z296,Z4347,Z296,Z296⟩,⟨(R (R Z1074 u93 93) u117 117),Z5347,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2083,(R Z5846 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R (R Z7072 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4655,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1224,Z5440,Z1224,Z1224⟩,⟨Z2330,(R Z6084 u104 104),Z2330,Z2330⟩,⟨Z3415,(R (R Z7595 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z687 78),Z4830,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1577,(R Z5566 u93 93),Z1577,Z1577⟩,⟨Z2602,(R Z6384 u104 104),Z2602,Z2602⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4231,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z5275,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,(R (R Z5749 u117 117) u127 127),Z1908,Z1908⟩,⟨(R Z2874 u117 117),(R Z6743 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4400 u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1115,(R Z5378 u117 117),Z1115,Z1115⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5864 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7249 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4707 u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u30 Z1305 30),(R Z5487 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨Z3498,Z7683,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z4864 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5582 u93 93) u117 117),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u99 Z2645 99),(R (R Z6456 u28 28) u92 92),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4264,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z5307 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1956,(R Z5779 u117 117),Z1956,Z1956⟩,⟨(R (R Z2925 u104 104) u128 128),(R (R (R Z6843 u28 28) u92 92) u104 104),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4447,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5404 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5976,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7384,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4782,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1386,(R Z5511 u93 93),Z1386,Z1386⟩,⟨(R u107 Z2440 107),Z6236,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3572,(R (R Z7746 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z4899 u117 117),Z758,Z758⟩,⟨Z1712,Z5614,Z1712,Z1712⟩,⟨(R u36 Z2674 36),Z6520,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4297 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5327 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1997 7),(R Z5827 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,Z4544,Z436,Z436⟩,⟨(R Z1203 u20 20),(R Z5421 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2271 107),Z6024,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3353,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z598 u92 92),Z4803,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5540 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2509 57),Z6304,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z7773,Z3675,Z3675⟩⟩,⟨⟨(R u78 Z797 78),(R Z5208 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1762 u100 100),(R Z5639 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2735,(R (R Z6566 u28 28) u92 92),Z2735,Z2735⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4200 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z5242,Z859,Z859⟩,⟨(R u36 Z1844 36),Z5733,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2833,(R Z6686 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z314 7),(R Z4371 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1078 30),(R Z5351 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2117 121),(R Z5851 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R (R Z7128 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z490,Z4668,Z490,Z490⟩,⟨Z1228,Z5456,Z1228,Z1228⟩,⟨Z2345,Z6100,Z2345,Z2345⟩,⟨Z3427,Z7641,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z696 78),(R Z4834 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1600 u93 93),(R Z5570 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2611,Z6404,Z2611,Z2611⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4237 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R Z5294 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1923 u117 117),Z5765,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2878,Z6760,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),(R Z4411 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),Z5390,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,(R Z5868 u127 127),Z2177,Z2177⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z7255 u28 28) u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4719 u117 117) u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5494,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2411,Z6180,Z2411,Z2411⟩,⟨Z3505,(R (R Z7695 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),Z4877,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5586 u93 93) u127 127),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u99 Z2651 99),(R Z6476 u104 104),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4273,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),(R Z5312 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1971 u104 104),(R Z5783 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2930 u104 104) u128 128),(R (R Z6847 u28 28) u92 92),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4456 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5408 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨Z3320,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z577,Z4786,Z577,Z577⟩,⟨(R Z1391 u92 92),(R Z5516 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2463,Z6252,Z2463,Z2463⟩,⟨Z3610,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R Z779 u14 14),(R Z5194 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u36 Z1726 36),Z5626,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2683 36),(R (R Z6534 u28 28) u92 92),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4307,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5333 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5831 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2957 121),Z6990,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4584,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1207 u20 20),(R Z5426 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2278 107),Z6036,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3373,Z7531,Z3373,Z3373⟩⟩,⟨⟨(R Z620 u14 14),(R Z4815 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1554,(R Z5546 u93 93),Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z6316,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R Z7790 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z803,(R Z5221 u127 127),Z803,Z803⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5644,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6588,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3995 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5228 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1832 36),(R Z5652 u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2813 126),Z6622,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,(R Z4316 u93 93),Z270,Z270⟩,⟨Z1038,(R Z5338 u93 93),Z1038,Z1038⟩,⟨(R u36 Z2042 36),(R Z5839 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2962 121),(R (R Z6997 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4631,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1215 84),Z5432,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨Z3382,(R (R Z7578 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z629 78),(R Z4821 u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1564,(R Z5559 u93 93),Z1564,Z1564⟩,⟨Z2560,Z6348,Z2560,Z2560⟩,⟨Z3733,(R Z7810 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4212,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z5258,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1893,Z5740,Z1893,Z1893⟩,⟨Z2840,Z6700,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z322 71),(R Z4383 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5368,Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5856 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7136 u28 28) u92 92),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4688,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1270 121),Z5468,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6124,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3445,(R (R Z7650 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4852,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5575 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2631,Z6428,Z2631,Z2631⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4247,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5299 u117 117),Z917,Z917⟩,⟨Z1937,Z5772,Z1937,Z1937⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6796 u28 28) u92 92),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4419 u93 93) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5396 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨(R u126 Z3198 126),(R (R Z7333 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z551,(R Z4770 u93 93),Z551,Z551⟩,⟨(R Z1363 u28 28),(R Z5499 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2427 u43 43),(R (R Z6196 u28 28) u92 92),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3545,(R (R Z7737 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z4890 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5604 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,Z6492,Z2661,Z2661⟩,Z3829⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4285,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1002 84),Z5320,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1976 u104 104),Z5818,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2946 57),Z6861,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4529,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5413 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2257 36),Z6000,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3328,(R Z7463 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z587,Z4794,Z587,Z587⟩,⟨(R u30 Z1455 30),(R Z5532 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2487,(R Z6276 u104 104),Z2487,Z2487⟩,⟨Z3656,(R (R Z7764 u28 28) u92 92),Z3656,Z3656⟩⟩,⟨⟨(R u78 Z787 78),Z5201,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1755,Z5632,Z1755,Z1755⟩,⟨(R u84 Z2699 84),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4044,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5232 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1836 36),Z5714,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2821 u117 117),Z6668,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u78 Z291 78),Z4332,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1049,Z5344,Z1049,Z1049⟩,⟨(R u36 Z2049 36),(R Z5843 u117 117),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7043 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z480,Z4644,Z480,Z480⟩,⟨(R u84 Z1221 84),Z5437,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6068,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4825 u93 93) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1571,(R Z5563 u93 93),Z1571,Z1571⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6364 u28 28) u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4224,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z897,(R Z5267 u127 127),Z897,Z897⟩,⟨Z1898,Z5744,Z1898,Z1898⟩,⟨Z2858,Z6712,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z330 71),(R Z4396 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1106,(R Z5372 u127 127),Z1106,Z1106⟩,⟨(R (R Z2157 u46 46) u58 58),Z5860,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7217 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4695 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1282 u93 93),Z5481,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2391 126),Z6136,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,Z7658,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z4858 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5579 u93 93),Z1614,Z1614⟩,⟨(R Z2637 u35 35),Z6444,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4259 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z5304,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5776,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2908,(R (R Z6839 u28 28) u92 92),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z362 71),Z4432,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5400,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2222 107),Z5968,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7356 u28 28) u92 92),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z559,Z4777,Z559,Z559⟩,⟨Z1379,(R Z5507 u127 127),Z1379,Z1379⟩,⟨(R u107 Z2432 107),Z6220,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3550,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),Z4896,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5611,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u36 Z2669 36),Z6512,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3835⟩⟩,⟨⟨⟨Z194,Z4291,Z194,Z194⟩,⟨(R u84 Z1009 84),Z5324,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1987 7),Z5823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z6879,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4535,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5417 u127 127),Z1182,Z1182⟩,⟨Z2261,Z6014,Z2261,Z2261⟩,⟨Z3341,(R (R Z7512 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R Z595 u92 92),(R Z4798 u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5537 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6292,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3670,Z7770,Z3670,Z3670⟩⟩,⟨⟨Z794,Z5205,Z794,Z794⟩,⟨(R Z1759 u100 100),Z5636,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u84 Z2707 84),(R (R Z6560 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5237,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 (R Z1840 u35 35) 36),(R Z5728 u117 117),(R u36 (R Z1840 u35 35) 36),(R u36 (R Z1840 u35 35) 36)⟩,⟨Z2828,(R Z6680 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z304 7),(R Z4356 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5348 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5847 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7077 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4661,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1225 84),Z5441,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2334,Z6092,Z2334,Z2334⟩,⟨Z3422,(R (R Z7596 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z689 78),Z4831,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1578,(R Z5567 u93 93),Z1578,Z1578⟩,⟨Z2607,Z6392,Z2607,Z2607⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4232,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R Z5276 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1919,Z5750,Z1919,Z1919⟩,⟨(R (R Z2875 u117 117) u127 127),Z6744,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z4403 u93 93),Z334,Z334⟩,⟨Z1118,Z5379,Z1118,Z1118⟩,⟨Z2166,(R (R Z5865 u117 117) u127 127),Z2166,Z2166⟩,⟨Z3105,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z532 107),(R Z4709 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5488,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2403,Z6168,Z2403,Z2403⟩,⟨Z3500,(R (R Z7691 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),Z4865,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2646,Z6460,Z2646,Z2646⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4269,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R (R Z5309 u117 117) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,Z5780,Z1957,Z1957⟩,⟨(R Z2926 u128 128),(R (R Z6844 u28 28) u92 92),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4448,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5405,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5980,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7413 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z573,(R Z4783 u127 127),Z573,Z573⟩,⟨(R Z1388 u92 92),(R Z5513 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2451 u127 127),Z6240,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3579,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z765,Z4901,Z765,Z765⟩,⟨(R u36 Z1723 36),Z5615,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2677,Z6524,Z2677,Z2677⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4299 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5329 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5828 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2954 121),Z6965,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨(R Z1204 u20 20),(R Z5423 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2272 107),Z6026,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3355,(R (R Z7527 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z599,Z4811,Z599,Z599⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5541 u93 93) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2512 57),Z6308,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z7774,Z3677,Z3677⟩⟩,⟨⟨(R u78 Z798 78),Z5209,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1764 u100 100),Z5640,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2738,(R (R Z6568 u28 28) u92 92),Z2738,Z2738⟩,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4201,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨Z1871,(R Z5734 u117 117),Z1871,Z1871⟩,⟨Z2834,(R Z6688 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z317 7),(R Z4372 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5363,Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z5852 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R (R Z7129 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z4675,Z493,Z493⟩,⟨Z1232,Z5459,Z1232,Z1232⟩,⟨Z2346,Z6104,Z2346,Z2346⟩,⟨Z3428,(R (R Z7643 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4835,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5571 u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2612,Z6408,Z2612,Z2612⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4239 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z5295,Z908,Z908⟩,⟨Z1924,Z5768,Z1924,Z1924⟩,⟨Z2884,(R (R Z6769 u28 28) u92 92),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),(R Z4412 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),Z5391,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,(R Z5869 u117 117),Z2180,Z2180⟩,⟨(R Z3121 u92 92),(R Z7267 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z546,Z4724,Z546,Z546⟩,⟨(R Z1339 u94 94),(R Z5495 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2415,Z6184,Z2415,Z2415⟩,⟨Z3517,(R (R Z7696 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),Z4883,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5598,Z1659,Z1659⟩,⟨(R u99 Z2655 99),Z6480,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4275,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u67 67),(R Z5313 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1972 u104 104),(R Z5784 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2939 57),Z6855,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5409,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2253 36),(R (R Z5990 u28 28) u92 92),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3321,(R (R Z7449 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z579,Z4788,Z579,Z579⟩,⟨(R Z1392 u92 92),(R (R Z5517 u93 93) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2472,(R (R Z6256 u28 28) u92 92),Z2472,Z2472⟩,⟨Z3613,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z780 u14 14),Z5195,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1729,Z5627,Z1729,Z1729⟩,⟨Z2693,(R (R Z6536 u28 28) u92 92),Z2693,Z2693⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4308,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5334 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5832 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2958 121),(R (R Z6992 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4585 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1209 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2280,Z6040,Z2280,Z2280⟩,⟨Z3375,(R Z7559 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z621 u14 14),(R Z4816 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1555,(R (R Z5547 u93 93) u117 117),Z1555,Z1555⟩,⟨(R u121 Z2542 121),Z6328,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z7793,Z3708,Z3708⟩⟩,⟨⟨Z804,(R Z5222 u93 93),Z804,Z804⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5646 u127 127),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6592,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3996 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5229 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1833 36),Z5710,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2815 126),(R Z6656 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u78 Z287 78),Z4317,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1041,(R (R Z5339 u93 93) u127 127),Z1041,Z1041⟩,⟨Z2044,Z5840,Z2044,Z2044⟩,⟨(R u121 Z2963 121),(R (R Z6999 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R Z4633 u117 117),Z476,Z476⟩,⟨Z1217,Z5433,Z1217,Z1217⟩,⟨Z2310,Z6060,Z2310,Z2310⟩,⟨Z3384,(R (R Z7588 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4822 u93 93) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1566,(R Z5560 u93 93),Z1566,Z1566⟩,⟨(R (R Z2581 u54 54) u58 58),Z6356,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3735,Z7813,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4215,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z5261,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨Z2848,Z6704,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),(R Z4384 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1090 30),(R Z5369 u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2128 121),(R Z5857 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R (R Z7192 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4689 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1271 121),(R Z5469 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),Z6128,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,(R (R Z7651 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨Z705,Z4853,Z705,Z705⟩,⟨Z1606,(R (R Z5576 u93 93) u127 127),Z1606,Z1606⟩,⟨(R Z2634 u35 35),(R Z6432 u104 104),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,Z5300,Z935,Z935⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5773 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z6808 u28 28) u92 92),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4420 u93 93) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5397,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z5956,Z2188,Z2188⟩,⟨(R u126 Z3204 126),(R (R Z7343 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z553,Z4771,Z553,Z553⟩,⟨(R Z1364 u28 28),(R Z5502 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2428 107),Z6200,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,(R (R Z7739 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z4891,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5605,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2666,(R (R Z6494 u28 28) u92 92),Z2666,Z2666⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4287,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1003 84),Z5321,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1977,(R Z5819 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6862,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4531,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z6008,Z2258,Z2258⟩,⟨Z3335,(R (R Z7491 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z590,(R Z4795 u117 117),Z590,Z590⟩,⟨Z1461,(R Z5534 u93 93),Z1461,Z1461⟩,⟨(R (R Z2501 u104 104) u128 128),Z6280,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3658,(R (R Z7765 u28 28) u92 92),Z3658,Z3658⟩⟩,⟨⟨(R u78 Z788 78),Z5202,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨(R u84 Z2701 84),(R (R Z6554 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4045 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z5233 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1837 36),Z5715,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2825,Z6672,Z2825,Z2825⟩⟩,⟨⟨Z292,Z4340,Z292,Z292⟩,⟨(R Z1072 u117 117),Z5345,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2050,Z5844,Z2050,Z2050⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7048 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z481,(R Z4648 u127 127),Z481,Z481⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z6080,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,(R (R Z7593 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z680 78),Z4827,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1572,(R Z5564 u93 93),Z1572,Z1572⟩,⟨Z2589,Z6368,Z2589,Z2589⟩,Z3753⟩⟩,⟨⟨⟨Z35,Z4227,Z35,Z35⟩,⟨Z899,Z5270,Z899,Z899⟩,⟨Z1899,(R Z5746 u127 127),Z1899,Z1899⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6721 u28 28) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4397 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,Z5375,Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5861 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7232,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z525,Z4699,Z525,Z525⟩,⟨Z1288,Z5483,Z1288,Z1288⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6148,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3472,Z7659,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),Z4861,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1620 30),(R (R Z5580 u93 93) u127 127),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u99 Z2642 99),Z6448,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4260 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z5305,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5777,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2911,(R (R Z6840 u28 28) u92 92),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z363 71),Z4444,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5401,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z5972,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3231,(R (R (R Z7357 u28 28) u92 92) u104 104),Z3231,Z3231⟩⟩,⟨⟨Z561,Z4778,Z561,Z561⟩,⟨Z1384,(R Z5508 u127 127),Z1384,Z1384⟩,⟨(R u107 Z2434 107),Z6224,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3564,(R (R Z7744 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R Z4897 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5612,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,(R Z6514 u104 104),Z2671,Z2671⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4292,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),Z5325,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1992 7),(R Z5824 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R (R Z6922 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4540 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z5418 u93 93),Z1197,Z1197⟩,⟨(R u36 Z2262 36),Z6016,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3351,Z7520,Z3351,Z3351⟩⟩,⟨⟨(R Z596 u92 92),(R Z4799 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5538 u93 93) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6296,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3671,(R Z7771 u104 104),Z3671,Z3671⟩⟩,⟨⟨(R u78 Z795 78),Z5206,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1760 u100 100),(R Z5637 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u84 Z2710 84),(R (R Z6562 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4197 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5240,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 (R Z1842 u35 35) 36),(R Z5731 u127 127),(R u36 (R Z1842 u35 35) 36),(R u36 (R Z1842 u35 35) 36)⟩,⟨Z2829,(R Z6682 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z306 7),Z4364,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z5349,Z1076,Z1076⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5848 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),Z7078,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4665,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1226 84),(R Z5442 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2342,Z6094,Z2342,Z2342⟩,⟨Z3424,(R Z7625 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z691 78),Z4832,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1584,(R (R Z5568 u93 93) u117 117),Z1584,Z1584⟩,⟨Z2608,Z6394,Z2608,Z2608⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4235,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R Z5288 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1920 u117 117),(R Z5751 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2876 u127 127),(R (R Z6754 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4407 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,Z5380,Z1121,Z1121⟩,⟨Z2171,Z5866,Z2171,Z2171⟩,⟨(R Z3118 u128 128),(R (R Z7253 u28 28) u92 92),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4711 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1322,(R Z5490 u117 117),Z1322,Z1322⟩,⟨Z2404,Z6172,Z2404,Z2404⟩,⟨Z3501,(R (R (R Z7692 u28 28) u92 92) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),Z4866,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5584 u93 93),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u99 Z2647 99),Z6464,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4271,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z5310,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1968,Z5781,Z1968,Z1968⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6845 u28 28) u92 92),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z387,(R Z4453 u117 117),Z387,Z387⟩,⟨(R u7 Z1149 7),Z5406,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z5984,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3318,(R (R Z7444 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z574,Z4784,Z574,Z574⟩,⟨(R Z1389 u92 92),(R Z5514 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2454,Z6244,Z2454,Z2454⟩,⟨Z3591,(R (R Z7755 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z776,(R Z4903 u127 127),Z776,Z776⟩,⟨(R u36 Z1724 36),(R Z5616 u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2678 36),Z6526,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4300 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5330 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2018 71),Z5829,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R (R Z6972 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,(R Z4552 u127 127),Z456,Z456⟩,⟨(R Z1205 u20 20),(R Z5424 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2274 107),Z6028,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3357,(R (R Z7529 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z615,(R Z4812 u127 127),Z615,Z615⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5544 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2518 57),(R (R Z6310 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z7775,Z3689,Z3689⟩⟩,⟨⟨(R u78 Z799 78),(R Z5218 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5642 u127 127),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6580,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4203,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z5244,Z873,Z873⟩,⟨Z1879,Z5736,Z1879,Z1879⟩,⟨Z2836,Z6692,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R Z4377 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1081 30),Z5365,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5853 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,(R Z4679 u117 117),Z499,Z499⟩,⟨(R u57 Z1239 57),(R Z5460 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z6112,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,(R (R Z7644 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4836,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5572 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2613,(R (R Z6410 u28 28) u92 92),Z2613,Z2613⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4240 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z5296,Z909,Z909⟩,⟨Z1925,Z5769,Z1925,Z1925⟩,⟨Z2885,(R (R Z6783 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R Z4415 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),(R Z5393 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,(R (R Z5870 u117 117) u127 127),Z2183,Z2183⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R Z7297 u28 28) u92 92),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z547,(R Z4727 u127 127),Z547,Z547⟩,⟨(R (R Z1340 u92 92) u94 94),Z5496,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2423 u43 43),Z6188,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3519,Z7697,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),Z4886,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5600,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2656 99),Z6484,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3826⟩⟩,⟨⟨⟨Z141,Z4276,Z141,Z141⟩,⟨(R u84 Z997 84),Z5314,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1973 u104 104),(R (R Z5785 u117 117) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2940 57),Z6857,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4467 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1165 71),Z5410,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,(R (R Z5992 u28 28) u92 92),Z2254,Z2254⟩,⟨Z3322,(R (R Z7450 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z581,Z4789,Z581,Z581⟩,⟨Z1393,(R Z5518 u93 93),Z1393,Z1393⟩,⟨(R (R Z2475 u46 46) u64 64),Z6260,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3652,(R (R (R Z7761 u28 28) u92 92) u104 104),Z3652,Z3652⟩⟩,⟨⟨(R Z782 u14 14),Z5197,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1743,(R Z5628 u117 117),Z1743,Z1743⟩,⟨Z2694,(R (R Z6538 u28 28) u92 92),Z2694,Z2694⟩,Z3866⟩⟩,⟨⟨⟨Z247,(R Z4309 u127 127),Z247,Z247⟩,⟨Z1023,(R Z5335 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R Z5834 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R (R Z6993 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z469,(R Z4587 u127 127),Z469,Z469⟩,⟨Z1210,(R Z5428 u93 93),Z1210,Z1210⟩,⟨Z2281,Z6044,Z2281,Z2281⟩,⟨Z3376,Z7562,Z3376,Z3376⟩⟩,⟨⟨(R Z623 u14 14),(R Z4818 u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1557,(R Z5548 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2547 121),(R Z6332 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z7796,Z3710,Z3710⟩⟩,⟨⟨Z809,(R Z5224 u93 93),Z809,Z809⟩,⟨(R u36 Z1829 36),(R Z5647 u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2745 u61 61),Z6596,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4025,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R Z5230 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1834 36),Z5712,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2816 126),Z6660,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4319,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1044,Z5341,Z1044,Z1044⟩,⟨(R u36 Z2047 36),Z5841,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2964 121),(R (R Z7000 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4636 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1219 84),Z5435,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2313,(R (R Z6062 u28 28) u92 92),Z2313,Z2313⟩,⟨Z3385,(R (R Z7589 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z638,(R Z4823 u93 93),Z638,Z638⟩,⟨Z1568,(R Z5561 u93 93),Z1568,Z1568⟩,⟨(R (R Z2582 u54 54) u58 58),Z6360,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3737,(R Z7843 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z5265,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1895,(R Z5742 u127 127),Z1895,Z1895⟩,⟨Z2850,Z6708,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z325 71),(R Z4391 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5370,Z1103,Z1103⟩,⟨Z2136,(R Z5858 u117 117),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7197 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4691 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1276 121),Z5470,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2388 126),(R (R Z6130 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z7652,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4856,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1608 30),(R (R Z5577 u93 93) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2635,Z6436,Z2635,Z2635⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4252 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z5301,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1946 u46 46),Z5774,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6819 u28 28) u92 92),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4429,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5398,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5960,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u126 Z3205 126),(R (R Z7353 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,Z4774,Z555,Z555⟩,⟨(R Z1365 u28 28),(R Z5503 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2429,Z6212,Z2429,Z2429⟩,⟨Z3547,(R (R Z7740 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),Z4892,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5607 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2667,(R (R Z6496 u28 28) u92 92),Z2667,Z2667⟩,Z3831⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4288,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1006 84),Z5322,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1981 7),Z5820,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6874 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4532,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5415,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2259 36),(R Z6010 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3337,(R (R Z7502 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z593 u92 92),Z4796,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1464,(R Z5535 u93 93),Z1464,Z1464⟩,⟨(R Z2503 u128 128),Z6284,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3661,(R (R Z7766 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z790,Z5203,Z790,Z790⟩,⟨Z1757,(R Z5634 u117 117),Z1757,Z1757⟩,⟨Z2703,(R (R Z6556 u28 28) u92 92),Z2703,Z2703⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4191,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z5234 u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1838 36),(R Z5716 u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2826,(R Z6674 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u78 Z293 78),Z4344,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5346,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2054,Z5845,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7049,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z482,Z4649,Z482,Z482⟩,⟨Z1223,(R Z5439 u117 117),Z1223,Z1223⟩,⟨Z2323,(R Z6082 u104 104),Z2323,Z2323⟩,⟨Z3413,(R (R Z7594 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z683 78),Z4828,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1574,(R (R Z5565 u93 93) u127 127),Z1574,Z1574⟩,⟨Z2596,(R Z6382 u104 104),Z2596,Z2596⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z5274,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1902,(R Z5747 u117 117),Z1902,Z1902⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6738 u28 28) u92 92),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4399 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5376,Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7248 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4703,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u30 Z1293 30),(R Z5484 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6152 u104 104),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3495,Z7674,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z716 7),Z4862,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R (R Z5581 u93 93) u117 117),Z1640,Z1640⟩,⟨Z2643,Z6452,Z2643,Z2643⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4263,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5306 u127 127),Z943,Z943⟩,⟨Z1955,(R Z5778 u127 127),Z1955,Z1955⟩,⟨Z2917,(R (R Z6842 u28 28) u92 92),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z365 71),Z4445,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5402 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z5974,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7358 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z564,Z4781,Z564,Z564⟩,⟨Z1385,(R Z5510 u93 93),Z1385,Z1385⟩,⟨(R u107 Z2438 107),Z6232,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,(R (R Z7745 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z754,(R Z4898 u117 117),Z754,Z754⟩,⟨(R u65 Z1704 65),(R Z5613 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u36 Z2672 36),(R Z6516 u104 104),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4295,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5326 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1993 7),Z5826,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6957,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4543,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1198,(R Z5420 u93 93),Z1198,Z1198⟩,⟨(R u107 Z2269 107),Z6020,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3352,(R (R Z7525 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z597 u92 92),Z4800,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5539 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2507,Z6300,Z2507,Z2507⟩,⟨Z3672,Z7772,Z3672,Z3672⟩⟩,⟨⟨(R u78 Z796 78),(R Z5207 u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1761 u100 100),Z5638,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2713 u100 100),(R (R Z6564 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4199 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5241,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 (R Z1843 u35 35) 36),Z5732,(R u36 (R Z1843 u35 35) 36),(R u36 (R Z1843 u35 35) 36)⟩,⟨Z2830,(R Z6684 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z309 7),(R Z4367 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,Z5350,Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z5850,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),(R (R Z7097 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z486,Z4667,Z486,Z486⟩,⟨(R u84 Z1227 84),Z5454,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2344,Z6096,Z2344,Z2344⟩,⟨Z3425,(R (R Z7633 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z693 78),Z4833,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1585,(R Z5569 u93 93),Z1585,Z1585⟩,⟨Z2610,Z6400,Z2610,Z2610⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),Z5292,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1921 u117 117),Z5762,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6759 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4408 u93 93) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R Z5381 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,(R Z5867 u127 127),Z2173,Z2173⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z7254 u28 28) u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4716 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5493 u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2409,Z6176,Z2409,Z2409⟩,⟨Z3503,(R (R Z7693 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R Z4867 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5585 u93 93) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u99 Z2649 99),Z6472,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4272,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),(R Z5311 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1969,(R Z5782 u127 127),Z1969,Z1969⟩,⟨(R (R Z2929 u104 104) u128 128),(R (R Z6846 u28 28) u92 92),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4455 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5407 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2238 107),Z5986,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,(R (R Z7445 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z576,(R Z4785 u93 93),Z576,Z576⟩,⟨(R Z1390 u92 92),(R Z5515 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2459,Z6248,Z2459,Z2459⟩,⟨Z3609,(R (R Z7757 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨Z777,Z5193,Z777,Z777⟩,⟨(R u36 Z1725 36),Z5625,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u36 Z2680 36),Z6532,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4303,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5332 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2019 71),Z5830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6980,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4571,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1206,(R Z5425 u93 93),Z1206,Z1206⟩,⟨(R u107 Z2275 107),Z6032,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3372,(R (R Z7530 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z4813 u93 93),Z618,Z618⟩,⟨Z1553,(R Z5545 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R (R Z6312 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7785,Z3696,Z3696⟩⟩,⟨⟨(R u78 Z800 78),Z5220,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5643 u117 117),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6584 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3993 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4204,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z5245,Z882,Z882⟩,⟨Z1885,Z5738,Z1885,Z1885⟩,⟨Z2838,Z6694,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),(R Z4379 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z5366,Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5854,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7133 u28 28) u92 92),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z514,Z4683,Z514,Z514⟩,⟨(R u57 Z1248 57),(R Z5463 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),Z6116,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4837 u127 127),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5573 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2620,(R (R Z6412 u28 28) u92 92),Z2620,Z2620⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4243,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R Z5297 u127 127),Z910,Z910⟩,⟨Z1928,(R Z5770 u117 117),Z1928,Z1928⟩,⟨Z2888,(R Z6788 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z5394,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,(R (R Z5871 u117 117) u127 127),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7310 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z548,(R Z4732 u127 127),Z548,Z548⟩,⟨Z1341,Z5497,Z1341,Z1341⟩,⟨Z2425,Z6192,Z2425,Z2425⟩,⟨Z3521,(R (R Z7733 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),Z4887,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5602,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2658 99),Z6486,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3827⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4283,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z999 84),Z5316,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1974 u104 104),(R Z5787 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6858 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4524,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1167 71),(R Z5411 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,Z5996,Z2255,Z2255⟩,⟨Z3325,(R (R Z7451 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z583,Z4792,Z583,Z583⟩,⟨(R u30 Z1449 30),(R Z5519 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6264,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3653,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3653,Z3653⟩⟩,⟨⟨Z783,Z5198,Z783,Z783⟩,⟨Z1744,Z5629,Z1744,Z1744⟩,⟨(R u84 Z2696 84),(R (R Z6548 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3868⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4311 u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1027,(R (R Z5336 u93 93) u117 117),Z1027,Z1027⟩,⟨(R u36 Z2036 36),(R Z5836 u127 127),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2960 121),(R (R Z6995 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z470,Z4623,Z470,Z470⟩,⟨Z1212,(R Z5429 u93 93),Z1212,Z1212⟩,⟨Z2287,Z6048,Z2287,Z2287⟩,⟨Z3378,(R (R Z7568 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4819 u93 93),Z625,Z625⟩,⟨Z1558,(R Z5549 u93 93),Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6340,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z7803 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z811,(R Z5225 u93 93),Z811,Z811⟩,⟨(R u36 Z1830 36),(R (R Z5649 u117 117) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2809 126),Z6600,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4005⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34059 ok34059)
