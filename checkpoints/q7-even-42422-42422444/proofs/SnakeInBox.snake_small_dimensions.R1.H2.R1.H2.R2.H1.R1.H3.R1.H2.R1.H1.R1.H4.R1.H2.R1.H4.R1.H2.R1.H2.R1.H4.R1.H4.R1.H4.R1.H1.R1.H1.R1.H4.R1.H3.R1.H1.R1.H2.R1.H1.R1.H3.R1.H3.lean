import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s16673 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981902373625217110) (lf 90117) (lf 90117)) (lf 16711622839) (lf 1957999) (lf 1080989263955099748)) (node (node (lf 3288473609) (lf 1117024657037197418) (lf 3288473609) (lf 3288473609)) (lf 113263389532354) (lf 206716307046488) (lf 9150593950447406153752)) (node (node (lf 10805747853) (lf 87967910264864) (lf 10805747853) (lf 10805747853)) (lf 1531272257522515988) (lf 3490133) (lf 1080987067414872160)) (node (lf 11879637129) (lf 1008928926708973774) (lf 1035911484024225803) (lf 8412670172889455689804))) (node (node (node (lf 1597587) (lf 1035945570495938646) (lf 1597587) (lf 1597587)) (lf 105015575691422) (lf 131407076245678) (lf 954857689203769368)) (node (node (lf 14295441557) (lf 101164197281800) (lf 14295441557) (lf 14295441557)) (lf 8707854109071898083468) (lf 17248952545) (lf 1116976278928293912)) (node (node (lf 2214846489) (lf 122058139484248) (lf 2214846489) (lf 2214846489)) (lf 122060220809366) (lf 3514795) (lf 131952939090032)) (node (lf 1062944631225090188) (lf 7181475939) (lf 11543756811) (lf 1026932873683042380))) (node (node (node (lf 1368199) (lf 1026940570264436826) (lf 1368199) (lf 1368199)) (lf 1613893) (lf 974947) (lf 819738702179123224)) (node (node (lf 7896026202252887867526) (lf 720658409657204758) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 14027448525) (lf 3293455) (lf 1035940076024807500)) (node (lf 11476983971) (lf 1558297154224275530) (lf 3408241) (lf 8043744286519220420662)) (node (lf 11879702701) (lf 125909249589412) (lf 963886877550231636) (lf 8855401042256591503444))) (node (node (node (lf 13758734477) (lf 1080987064327864416) (lf 13758734477) (lf 13758734477)) (lf 125907840311429) (lf 8523800663) (lf 9150539907251877609496)) (node (node (lf 10330573015638421438472) (lf 909809594007109654) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 5839167571) (lf 3522881) (lf 1026938374328189014)) (node (lf 15369281669) (lf 1810645) (lf 3416479) (lf 1008906380545622070)) (node (lf 34638307581975) (lf 62129454243941) (lf 1117010364392734806) (lf 1026937270387376212)))) (node (node (node (node (lf 286731) (lf 8412724221582542372950) (lf 286731) (lf 286731)) (lf 16711622809) (lf 62129856897103) (lf 1080990363466727526)) (node (node (lf 14026940553) (lf 7010429355525432049672) (lf 14026940553) (lf 14026940553)) (lf 44535388921925) (lf 16712122552) (lf 8855464059666025971736)) (node (node (lf 120956615032972) (lf 101166210678822) (lf 120956615032972) (lf 120956615032972)) (lf 120960574963860) (lf 3490135) (lf 125355869159524)) (node (lf 96768164659336) (lf 1004422578034032798) (lf 83571944439832) (lf 8486466156383682871372))) (node (node (node (lf 2483101701) (lf 9150666042126304673878) (lf 2483101701) (lf 2483101701)) (lf 401441) (lf 1657386792662138960) (lf 1026915283241828376)) (node (node (lf 14295408773) (lf 999873890375893000) (lf 14295408773) (lf 14295408773)) (lf 7449747535) (lf 3195139) (lf 981884785868357686)) (node (node (lf 6509830161) (lf 999903577189695550) (lf 6509830161) (lf 6509830161)) (lf 1108007568553951382) (lf 3457381) (lf 8265060179407863906358)) (node (lf 3154468903) (lf 15369789603) (lf 1008906381149601846) (lf 1035940072937799756))) (node (node (node (lf 1188963496839159814) (lf 1117012562409242714) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 55530505150469) (lf 679987) (lf 7822338305145354944536)) (node (node (lf 18143619768341) (lf 747680006213517334) (lf 18143619768341) (lf 18143619768341)) (lf 16174948559) (lf 3408153) (lf 112161729790028)) (node (lf 160531180961796) (lf 999920078253867210) (lf 3359091) (lf 963870382929657910)) (node (lf 1080961229026328720) (lf 61029942616103) (lf 1026937272333533268) (lf 8412697198885266473044))) (node (node (node (lf 1302673) (lf 9150621013826612281444) (lf 1302673) (lf 1302673)) (lf 12027736546106338197510) (lf 7986667575) (lf 8412679151501408124952)) (node (node (lf 828750302635278472) (lf 999881587628425238) (lf 828750302635278472) (lf 828750302635278472)) (lf 14698586323) (lf 3211591) (lf 1117010366875762774)) (node (lf 15369281669) (lf 69825498701915) (lf 3441023) (lf 9150611981338590085174)) (node (lf 11437512784544503480342) (lf 1621361844068098150) (lf 1035947767908483083) (lf 1035944469642133588)))) (node (node (node (node (lf 1106053) (lf 1008923972731666518) (lf 1106053) (lf 1106053)) (lf 12752076954) (lf 61030076833839) (lf 126452897923174)) (node (node (lf 14161191059) (lf 8191029983444245594120) (lf 14161191059) (lf 14161191059)) (lf 1495239061920055308) (lf 1941725) (lf 8855473066865280729112)) (node (node (lf 12819112095) (lf 999890383050309670) (lf 12819112095) (lf 12819112095)) (lf 1761367) (lf 3473755) (lf 126455380787302)) (node (lf 11745468587) (lf 1585320401054597152) (lf 119858310889479) (lf 963882478899740748))) (node (node (node (lf 13221666949) (lf 8486511200076538052698) (lf 13221666949) (lf 13221666949)) (lf 5033730115) (lf 132507192107185) (lf 1116987275789402136)) (node (node (lf 47832447000599) (lf 828744804740546580) (lf 47832447000599) (lf 47832447000599)) (lf 14027448523) (lf 3482023) (lf 1080963977670688822)) (node (node (lf 1008894837821472912) (lf 999906875724726340) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 66526963769431) (lf 3309929) (lf 8043735279319965663286)) (node (lf 12819226795) (lf 57731139264549) (lf 954875280248963148) (lf 9150666036628746534988))) (node (node (node (lf 106507) (lf 8486529217773582450784) (lf 106507) (lf 106507)) (lf 14295802051) (lf 1859795) (lf 8855355973274968883224)) (node (node (lf 48930482233367) (lf 101165136658454) (lf 48930482233367) (lf 48930482233367)) (lf 14027432081) (lf 3309861) (lf 1026937274816561236)) (node (lf 15369281699) (lf 15101305051) (lf 3408249) (lf 8265123229802647207990)) (node (lf 12416491669) (lf 108203214782563847118798918) (lf 1080980467862077524) (lf 981901275455766612))) (node (node (node (lf 1433735) (lf 125352782151780) (lf 1433735) (lf 1433735)) (lf 1704072) (lf 16577781975) (lf 9150548914451132366872)) (node (node (lf 1269907) (lf 792721501253402656) (lf 1269907) (lf 1269907)) (lf 14430134467) (lf 3375437) (lf 1035947772606201946)) (node (lf 15503515811) (lf 52232909938767) (lf 94568201642008) (lf 1035927978309894198)) (node (lf 855785096552431766) (lf 1630361895557480490) (lf 1035951068658057312) (lf 1117009263874359380)))) (node (node (node (node (lf 1204359) (lf 9150611998930776129622) (lf 1204359) (lf 1204359)) (lf 4228309023) (lf 131957436235950) (lf 136348502573176)) (node (node (lf 10268876947) (lf 828753600028393480) (lf 10268876947) (lf 10268876947)) (lf 8117504253868195217548) (lf 1720444884563509310) (lf 1116976278525526040)) (node (node (lf 12819095703) (lf 104465953243198) (lf 12819095703) (lf 12819095703)) (lf 52232641372183) (lf 3375457) (lf 131952938975338)) (node (lf 95119232770189) (lf 9445746397716005126304) (lf 126455380754443) (lf 8486529206778466173004))) (node (node (node (lf 319495) (lf 8486529214475047567450) (lf 319495) (lf 319495)) (lf 15235326147) (lf 1153054011731837136) (lf 7896026202248525037592)) (node (node (lf 118209782161559) (lf 101165002588180) (lf 118209782161559) (lf 118209782161559)) (lf 16040714443) (lf 3211529) (lf 963882481986748492)) (node (node (lf 2886000675) (lf 122052770775128) (lf 2886000675) (lf 2886000675)) (lf 53332287332377) (lf 3457387) (lf 954863183674900534)) (node (lf 1450033) (lf 1603336999258325028) (lf 112157300195335) (lf 8265105231896812109908))) (node (node (node (lf 1155085) (lf 1026943868799320160) (lf 1155085) (lf 1155085)) (lf 15369609413) (lf 8121147495) (lf 8412670144302153367576)) (node (node (lf 48930482233353) (lf 855766398478565398) (lf 48930482233353) (lf 48930482233353)) (lf 16174948497) (lf 3178801) (lf 1117009267364134996)) (node (lf 11611185285) (lf 15101305045) (lf 3506553) (lf 8412724203990356328502)) (node (lf 1343636) (lf 1108016365720846502) (lf 1008923973335646294) (lf 8855446078252865290324))) (node (node (node (lf 1695919) (lf 1117019159479009382) (lf 1695919) (lf 1695919)) (lf 99739700883462732043010058) (lf 2039929) (lf 8412724187497681911832)) (node (node (lf 10805797013) (lf 855771896036704288) (lf 10805797013) (lf 10805797013)) (lf 8043744303020015894674) (lf 3375445) (lf 119858311184474)) (node (lf 8486322024707295297670) (lf 123710025195727) (lf 963853892201398296) (lf 9150666024534118629430)) (node (lf 1515703) (lf 16175177901) (lf 1117015861950873696) (lf 1117009264277127252))))) (node (node (node (node (node (lf 155653) (lf 8855419057754612645974) (lf 155653) (lf 155653)) (lf 136901614297241) (lf 62129856929895) (lf 1117018060974129252)) (node (node (lf 5435957257) (lf 136347898544234) (lf 5435957257) (lf 5435957257)) (lf 119860593524939) (lf 17181909238) (lf 1008889887871205400)) (node (node (lf 14832279693) (lf 999889283538681892) (lf 14832279693) (lf 14832279693)) (lf 12544182333624451366932) (lf 3359063) (lf 1117015864433901664)) (node (lf 12416508041) (lf 1008928926708973726) (lf 83571944275992) (lf 954875278302806092))) (node (node (node (lf 1597603) (lf 1080981565830152278) (lf 1597603) (lf 1597603)) (lf 516145) (lf 1974385) (lf 963864888458526744)) (node (node (lf 14295441557) (lf 855758701897170952) (lf 14295441557) (lf 14295441557)) (lf 5436465227) (lf 141303889133792) (lf 918834391085056054)) (node (node (lf 6509830175) (lf 122058139566174) (lf 6509830175) (lf 6509830175)) (lf 1108007568553951382) (lf 3375461) (lf 136350985601144)) (node (lf 1062946280693858444) (lf 7181492323) (lf 954863185621057590) (lf 1035940071595622476))) (node (node (node (lf 1122313) (lf 1035947768177016922) (lf 1122313) (lf 1122313)) (lf 55530505150531) (lf 974931) (lf 8855256894083166552088)) (node (node (lf 7896026205551489900678) (lf 8191075027137100775446) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 123709085573325) (lf 3178773) (lf 112161729626188)) (node (lf 15235113123) (lf 1558297154224275482) (lf 3441009) (lf 8265105215404137693238)) (node (lf 16174686383) (lf 1062975421309026468) (lf 963886874261880843) (lf 9150548947436481200212))) (node (node (node (lf 918828891648401540) (lf 1117015861346893920) (lf 918828891648401540) (lf 918828891648401540)) (lf 8412670172895966150788) (lf 8523800631) (lf 954846692342661144)) (node (node (lf 101715094462613) (lf 8191291199919214952470) (lf 101715094462613) (lf 101715094462613)) (lf 6107603027) (lf 3547567) (lf 1035945573582946390)) (node (lf 11611185285) (lf 1810637) (lf 3359103) (lf 8486529194683838267446)) (node (lf 11437260579116744491030) (lf 66527500755045) (lf 117656804900950) (lf 8855464092651374805076)))) (node (node (node (node (lf 548875) (lf 8486511197877514797142) (lf 548875) (lf 548875)) (lf 16711622809) (lf 62129856897071) (lf 1080990361923141643)) (node (node (lf 1812111379) (lf 666607517547266056) (lf 1812111379) (lf 1812111379)) (lf 1495239061920104516) (lf 17181909176) (lf 9150611964845915668504)) (node (node (lf 120957017686156) (lf 855775194571587622) (lf 120957017686156) (lf 120957017686156)) (lf 117112082825364) (lf 3359067) (lf 1080989266438127716)) (node (lf 101166211170440) (lf 1843297) (lf 112161729863756) (lf 963882477557563468))) (node (node (node (lf 4630814725) (lf 1080981566769725526) (lf 4630814725) (lf 4630814725)) (lf 175926021586976) (lf 1657386792662138928) (lf 1035922482496585752)) (node (node (lf 1237015) (lf 74773770731528) (lf 1237015) (lf 1237015)) (lf 5302214727) (lf 3260675) (lf 1008906383632629814)) (node (node (lf 15100813471) (lf 999903577189843006) (lf 15100813471) (lf 15100813471)) (lf 53332287348821) (lf 3506533) (lf 8412634131997808754742)) (node (lf 7449468967) (lf 15504007363) (lf 1035927978913873974) (lf 1080976068272013388))) (node (node (node (lf 1122437) (lf 119855224012890) (lf 1122437) (lf 1122437)) (lf 55531042021381) (lf 1666396739890462770) (lf 8265060162915189489688)) (node (node (lf 13745439023113) (lf 747680007421476886) (lf 13745439023113) (lf 13745439023113)) (lf 132506252353743) (lf 3490073) (lf 963886880033259604)) (node (lf 160535408844834) (lf 999920078253867162) (lf 3391859) (lf 8855401025763917086774)) (node (lf 3691405347) (lf 57731273252903) (lf 1035944471588290644) (lf 8486484175180238897236))) (node (node (node (lf 1433745) (lf 1035953267077333092) (lf 1433745) (lf 1433745)) (lf 1704132) (lf 16712130791) (lf 8486466127796380549144)) (node (node (lf 828750302635262088) (lf 84669375381530) (lf 828750302635262088) (lf 828750302635262088)) (lf 14295916739) (lf 3227975) (lf 117659287928918)) (node (lf 56628540203047) (lf 69825498701911) (lf 3473791) (lf 1035927976967716918)) (node (lf 105015777091751) (lf 1630363545429098570) (lf 119855827992666) (lf 8855473099850629562452)))) (node (node (node (node (lf 1204357) (lf 8486529212276024311894) (lf 1204357) (lf 1204357)) (lf 1392794) (lf 132507192058063) (lf 126452293746699)) (node (node (lf 10403111059) (lf 828750301493461000) (lf 10403111059) (lf 10403111059)) (lf 114912724082885) (lf 17181802716) (lf 9150620972045170425880)) (node (node (lf 14966595743) (lf 91266445148198) (lf 14966595743) (lf 14966595743)) (lf 52232775721031) (lf 3490139) (lf 1080990365949755494)) (node (lf 11611234467) (lf 123710025113761) (lf 119858311258202) (lf 981896876067078220))) (node (node (node (lf 13221798021) (lf 1008926170412744794) (lf 13221798021) (lf 13221798021)) (lf 5033746499) (lf 141303419363537) (lf 94568201568280)) (node (node (lf 47832447049751) (lf 675621313871790100) (lf 47832447049751) (lf 47832447049751)) (lf 14966989007) (lf 3514795) (lf 1116992774689718326)) (node (node (lf 2617548835) (lf 122052099637318) (lf 2617548835) (lf 2617548835)) (lf 53332287348761) (lf 3359083) (lf 8265096208204882935862)) (node (lf 16040452267) (lf 57731139018789) (lf 1008918475777507404) (lf 1080976069211586636))) (node (node (node (lf 221195) (lf 1026943867457142880) (lf 221195) (lf 221195)) (lf 15369543875) (lf 16510632146) (lf 9150503878454858579992)) (node (node (lf 48929945346057) (lf 101165136805910) (lf 48929945346057) (lf 48929945346057)) (lf 132506252353741) (lf 3162407) (lf 1035944474071318612)) (node (lf 125905692565667) (lf 14832853205) (lf 3424633) (lf 8412697182392592056374)) (node (lf 1507492) (lf 108203214782563847118798886) (lf 1117009264881107028) (lf 8412724220483030745172))) (node (node (node (lf 1695879) (lf 9150666049822886068324) (lf 1695879) (lf 1695879)) (lf 1663051) (lf 16577781943) (lf 963853891597418520)) (node (node (lf 14698111123) (lf 855785095008075808) (lf 14698111123) (lf 14698111123)) (lf 14430134419) (lf 3391821) (lf 119858311020634)) (node (lf 12282355879) (lf 69825364451415) (lf 819738704125280280) (lf 1080963973644107830)) (node (lf 1107989974287311014) (lf 13355938164155175485482) (lf 1035951066443415563) (lf 116556689129556)))) (node (node (node (node (lf 1335431) (lf 1026938371241181270) (lf 1335431) (lf 1335431)) (lf 8523341879) (lf 1080995317645164718) (lf 136347898544139)) (node (node (lf 1220755) (lf 747672310840082440) (lf 1220755) (lf 1220755)) (lf 8707800064226900869260) (lf 1720444884026638398) (lf 83571340296216)) (node (node (lf 14966579351) (lf 12348751942) (lf 14966579351) (lf 14966579351)) (lf 103367511432038939215151126) (lf 3408225) (lf 136350985551978)) (node (lf 792728653582860428) (lf 1153045214564843680) (lf 136350985674872) (lf 1026932872340865100))) (node (node (node (lf 581639) (lf 1026940568922259546) (lf 581639) (lf 581639)) (lf 14161633475) (lf 1085498367919390896) (lf 8264961083723387158552)) (node (node (lf 118209782145171) (lf 855765298966937620) (lf 118209782145171) (lf 118209782145171)) (lf 16040845519) (lf 3293449) (lf 981896880496263244)) (node (node (lf 3422904355) (lf 1071978764487606360) (lf 3422904355) (lf 3422904355)) (lf 66526426865689) (lf 3506539) (lf 8855392018564662329398)) (node (lf 7583703087) (lf 1603338648727093284) (lf 112157300195339) (lf 8412679184486756958292))) (node (node (node (lf 13758505101) (lf 8855473106447699329120) (lf 13758505101) (lf 13758505101)) (lf 15369674949) (lf 8121147479) (lf 8486457120597125791768)) (node (node (lf 10330573015638421454868) (lf 8191210135125922136086) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 132506252353681) (lf 3277107) (lf 116559776301140)) (node (lf 15369347237) (lf 15101305037) (lf 3539321) (lf 1008906379203444790)) (node (lf 12349374612) (lf 130857387704486) (lf 1035945571099918422) (lf 9150593983432754987092))) (node (node (node (lf 927837191354318982) (lf 9150666050922397696102) (lf 927837191354318982) (lf 927837191354318982)) (lf 113813212455107) (lf 1693419988264484952) (lf 8486511163792654336024)) (node (node (lf 10805797005) (lf 87966836375584) (lf 10805797005) (lf 10805797005)) (lf 1744981) (lf 3391829) (lf 1026943871886327904)) (node (lf 11879637157) (lf 123710025195679) (lf 1008889888475185176) (lf 1080963974583681078)) (node (lf 12416639129) (lf 15906676941) (lf 123154363039840) (lf 8265123247394833252438))))) (node (node (node (node (node (lf 286725) (lf 9150566962934502342742) (lf 286725) (lf 286725)) (lf 1515673) (lf 69826572574827) (lf 125353386295396)) (node (node (lf 5436219409) (lf 1117024657439916144) (lf 5436219409) (lf 5436219409)) (lf 119860459299010) (lf 140754200477880) (lf 8486529178191163850776)) (node (node (lf 120957017735316) (lf 90166933520420) (lf 120957017735316) (lf 120957017735316)) (lf 1531272257522401300) (lf 3408215) (lf 123156846067808)) (node (lf 12416491657) (lf 1008928926708908190) (lf 1080947482513244184) (lf 954875279644983372))) (node (node (node (lf 873787397950718084) (lf 1117010363385987158) (lf 873787397950718084) (lf 873787397950718084)) (lf 516129) (lf 62129856913489) (lf 981879286968041496)) (node (node (lf 1220741) (lf 8191210127429340741640) (lf 1220741) (lf 1220741)) (lf 5436465223) (lf 3162371) (lf 954863188104085558)) (node (node (lf 2214797329) (lf 130854232637544) (lf 2214797329) (lf 2214797329)) (lf 135254360342678) (lf 3391845) (lf 7822338321638029361206)) (node (lf 3288719399) (lf 15504023779) (lf 963870384875814966) (lf 8855473095452583051340))) (node (node (node (lf 9739988966106397196292) (lf 8855473103149164445786) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 55531042021443) (lf 974899) (lf 9150404799263056248856)) (node (node (lf 7896026205551422750854) (lf 738672808166719510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132505178595533) (lf 3195157) (lf 1080976072298594380)) (node (lf 1017906985415508131) (lf 1558297154224209946) (lf 3457393) (lf 8412679167994082541622)) (node (lf 16174686381) (lf 129757741613220) (lf 981901276059746388) (lf 963886876946251860))) (node (node (node (lf 81605370723245044590002182) (lf 1035953265735155812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 56630687948871) (lf 7986798679) (lf 8043744270026546003992)) (node (node (lf 101715631349911) (lf 999881586957287446) (lf 101715631349911) (lf 101715631349911)) (lf 6107619411) (lf 3227973) (lf 117659287765078)) (node (lf 15369347237) (lf 1826911) (lf 3383707) (lf 1026920777712959542)) (node (lf 11437512784544503578662) (lf 66528037642343) (lf 1008926172358901850) (lf 9150611997831264501844)))) (node (node (node (node (lf 548899) (lf 1008923971389489238) (lf 548899) (lf 548899)) (lf 1556650) (lf 69826572574767) (lf 1117019160485757030)) (node (node (lf 3422724115) (lf 828744803935240200) (lf 3422724115) (lf 3422724115)) (lf 1495239061920104460) (lf 2105581) (lf 1026904286380720152)) (node (node (lf 6375596055) (lf 8191210143922015158310) (lf 6375596055) (lf 6375596055)) (lf 990909030104334484) (lf 3391835) (lf 1117018063457157220)) (node (lf 101166882275464) (lf 1585320401457315920) (lf 116559776374868) (lf 8855401037858544992332))) (node (node (node (lf 10000375941) (lf 1117010363788755030) (lf 10000375941) (lf 10000375941)) (lf 1597507) (lf 1657386792259289136) (lf 94568201404440)) (node (node (lf 30238247673875) (lf 693631314334793740) (lf 30238247673875) (lf 30238247673875)) (lf 6375989319) (lf 3293443) (lf 1026920782142144566)) (node (node (lf 15100813465) (lf 104460584681534) (lf 15100813465) (lf 15100813465)) (lf 66526426882133) (lf 3424615) (lf 918834386655871030)) (node (lf 16040468655) (lf 15504007331) (lf 1116992772206690358) (lf 1117004865827848268))) (node (node (node (lf 1187977) (lf 9150666044325327929434) (lf 1187977) (lf 1187977)) (lf 11953868503918561476612) (lf 2023651) (lf 8486421091800106762264)) (node (node (lf 48929945346069) (lf 8191102048734865047574) (lf 48929945346069) (lf 48929945346069)) (lf 15101206733) (lf 3178789) (lf 981901278542774356)) (node (lf 11611185315) (lf 999920078253801626) (lf 3252619) (lf 9150548930943806783542)) (node (lf 3691405331) (lf 56631493189671) (lf 1035944469373550603) (lf 981901274113589332))) (node (node (node (lf 1695889) (lf 1080989262411546724) (lf 1695889) (lf 1695889)) (lf 13960249480) (lf 16712130775) (lf 963853890255241240)) (node (node (lf 1269787) (lf 828753601639006240) (lf 1269787) (lf 1269787)) (lf 14295916691) (lf 3293511) (lf 1008926174841929818)) (node (lf 10846928735012479320070) (lf 69825498701903) (lf 3506559) (lf 8855473083357955145782)) (node (lf 105015777091735) (lf 1630363545429098538) (lf 1080983766396960858) (lf 1035944470984310868)))) (node (node (node (node (lf 1335429) (lf 1026938369899003990) (lf 1335429) (lf 1335429)) (lf 1564735) (lf 132507192058031) (lf 1117024658043895920)) (node (node (lf 1220629) (lf 720650713075810312) (lf 1220629) (lf 1220629)) (lf 130305886871693) (lf 1720444884563640414) (lf 1035911485635477528)) (node (node (lf 10671579287) (lf 999895880608448560) (lf 10671579287) (lf 10671579287)) (lf 52232775720983) (lf 3162463) (lf 1117019162968784998)) (node (lf 11745452195) (lf 1153045214564942032) (lf 119858310889483) (lf 1008918473831350348))) (node (node (node (lf 73735) (lf 9150593986731289870426) (lf 73735) (lf 73735)) (lf 13624713411) (lf 141303419363505) (lf 7527091320773662916632)) (node (node (lf 84023517438318590189256710) (lf 720657310145576980) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040730831) (lf 3383707) (lf 100067101884470)) (node (node (lf 2885984291) (lf 6980042822) (lf 2885984291) (lf 2885984291)) (lf 66526426882073) (lf 3391851) (lf 8412670160794827784246)) (node (lf 12819226791) (lf 1603338648727339076) (lf 1035940073541779532) (lf 1117004866230616140))) (node (node (node (lf 352267) (lf 8855464099248444571744) (lf 352267) (lf 352267)) (lf 117111747289283) (lf 2023543) (lf 7896161310237346398232)) (node (node (lf 18143619751945) (lf 999900282413105174) (lf 18143619751945) (lf 18143619751945)) (lf 16175079633) (lf 3211559) (lf 116559776137300)) (node (lf 15369281699) (lf 14832853197) (lf 3449251) (lf 8855419040162426601526)) (node (lf 1507476) (lf 108203214755541699262988326) (lf 116557293273172) (lf 8486511196778003169364))) (node (node (node (lf 1433759) (lf 1080989263351119972) (lf 1433759) (lf 1433759)) (lf 58829979623499) (lf 16577650871) (lf 8265123213309972791320)) (node (node (lf 1794203) (lf 101165807747104) (lf 1794203) (lf 1794203)) (lf 14698569923) (lf 3457357) (lf 1080983768879988826)) (node (lf 15503581351) (lf 105785658228184424664121374) (lf 918817891967762439) (lf 1116992771199942710)) (node (lf 1107986675685179542) (lf 16175177957) (lf 123154362876000) (lf 9150666041026793046100)))) (node (node (node (node (lf 1597575) (lf 1035945569153761366) (lf 1597575) (lf 1597575)) (lf 12819292335) (lf 131957436039342) (lf 819749700382408728)) (node (node (lf 14295408787) (lf 8191102041038283653128) (lf 14295408787) (lf 14295408787)) (lf 8707854109071898132620) (lf 17249018097) (lf 9150666008041444212760)) (node (node (lf 14966841503) (lf 122058139484230) (lf 14966841503) (lf 14966841503)) (lf 103367511405016791359471638) (lf 3440993) (lf 11543756906)) (node (lf 1062946280693907620) (lf 1153045214430625952) (lf 11543756807) (lf 8855464088253328293964))) (node (node (node (lf 1122439) (lf 8855464095949909688410) (lf 1122439) (lf 1122439)) (lf 15235375299) (lf 1153054011731607728) (lf 8412535036313332006936)) (node (node (lf 6715326495144419672198) (lf 81370840498196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1712209) (lf 3162383) (lf 1008918478260535372)) (node (node (lf 11208532131) (lf 130849266532440) (lf 11208532131) (lf 11208532131)) (lf 66526963769369) (lf 3285391) (lf 9150539923744552026166)) (node (lf 7583703057) (lf 129757741859012) (lf 112159246762060) (lf 8486466160781729382484))) (node (node (node (lf 11610988677) (lf 1035951068054077536) (lf 11610988677) (lf 11610988677)) (lf 14295801989) (lf 8121147447) (lf 954846691000483864)) (node (node (lf 10330573011789929414664) (lf 82469278236694) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8855446076609906966672) (lf 3359031) (lf 981902378054402134)) (node (lf 1351813) (lf 1843421) (lf 3187075) (lf 8855446061760190873654)) (node (lf 1499191) (lf 135255434215590) (lf 1035945568885194763) (lf 1008922873220038740))) (node (node (node (lf 1140957193) (lf 1080990362862747750) (lf 1140957193) (lf 1140957193)) (lf 120410416455883) (lf 206716307161192) (lf 1008889886529028120)) (node (node (lf 10403094669) (lf 909815091565248544) (lf 10403094669) (lf 10403094669)) (lf 48933972369477) (lf 3424597) (lf 1035951071141085280)) (node (lf 12416508069) (lf 123710025162959) (lf 1026904286984699928) (lf 1116992771602710582)) (node (lf 16711622839) (lf 15906676909) (lf 1035953267681312868) (lf 8412697199984778100822))))) (node (node (node (node (node (lf 548869) (lf 981902374967394390) (lf 548869) (lf 548869)) (lf 2039993) (lf 69826572574823) (lf 126450951569419)) (node (node (lf 10805715085) (lf 828743704423596040) (lf 10805715085) (lf 10805715085)) (lf 119860593516738) (lf 140754200477880) (lf 1026904285038542872)) (node (node (lf 120957017735308) (lf 999900283486847014) (lf 120957017735308) (lf 120957017735308)) (lf 120960574963908) (lf 3424599) (lf 1035953270164340836)) (node (lf 12416589961) (lf 1008928926440472734) (lf 1116976279532273688) (lf 8043744298613848326220))) (node (node (node (lf 1409359877) (lf 117656200757334) (lf 1409359877) (lf 1409359877)) (lf 4228259873) (lf 62129856716849) (lf 1008900884732313624)) (node (node (lf 1745045) (lf 999873890375745544) (lf 1745045) (lf 1745045)) (lf 6376005711) (lf 3187075) (lf 963870387358842934)) (node (node (lf 6509830169) (lf 104459510792254) (lf 6509830169) (lf 6509830169)) (lf 135254830145686) (lf 3424613) (lf 8043699250522946633782)) (node (lf 7449485359) (lf 15369789635) (lf 981884783385329718) (lf 9150621000632472748108))) (node (node (node (lf 1188959098322862084) (lf 1080983764853407834) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 55531042086981) (lf 811091) (lf 819738703521300504)) (node (node (lf 1253401) (lf 828753600967917590) (lf 1253401) (lf 1253401)) (lf 15101206735) (lf 3227927) (lf 1117004869317623884)) (node (lf 1351717) (lf 1558295504352788506) (lf 3482023) (lf 8486466144289054965814)) (node (lf 16174686353) (lf 1892455) (lf 1008922873824018516) (lf 8265123246295321624660))) (node (node (node (lf 1187975) (lf 8855473108646722584676) (lf 1187975) (lf 1187975)) (lf 12027664488512300269574) (lf 7986798647) (lf 8265105198911463276568)) (node (node (lf 828746454143238280) (lf 82470352125974) (lf 828746454143238280) (lf 828746454143238280)) (lf 14430150867) (lf 3162439) (lf 1080981569856733270)) (node (lf 125905692565637) (lf 53332690034775) (lf 3408255) (lf 8855464076158700388406)) (node (lf 11437512784544503578646) (lf 66528037642341) (lf 1035947770123173978) (lf 1026937271729553492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150593984532266614870) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1556634) (lf 69826438324327) (lf 1117019159478976523)) (node (node (lf 10134659219) (lf 675614716802023432) (lf 10134659219) (lf 10134659219)) (lf 1495237412451287052) (lf 2105565) (lf 1035911484293300248)) (node (node (lf 10805829783) (lf 999890383050162214) (lf 10805829783) (lf 10805829783)) (lf 120960574849172) (lf 3440987) (lf 125355869323364)) (node (lf 1400875) (lf 1585320401457315872) (lf 117659288002646) (lf 9150548943038434689100))) (node (node (node (lf 11074183301) (lf 8412724223781565628506) (lf 11074183301) (lf 11074183301)) (lf 4765294659) (lf 132507192107217) (lf 1080958478770372632)) (node (node (lf 30238650343447) (lf 855760900920426508) (lf 30238650343447) (lf 30238650343447)) (lf 7449731143) (lf 3318163) (lf 100067101720630)) (node (node (lf 15100813457) (lf 1071961172301512766) (lf 15100813457) (lf 15100813457)) (lf 48934106603545) (lf 3457383) (lf 7896161326730020814902)) (node (lf 11745452199) (lf 1035953273856082082) (lf 100064618856502) (lf 112158642618444))) (node (node (node (lf 1253513) (lf 1117012562812010586) (lf 1253513) (lf 1253513)) (lf 13758931139) (lf 2023635) (lf 918817893981454360)) (node (node (lf 18143619768329) (lf 855785094336987158) (lf 18143619768329) (lf 18143619768329)) (lf 16174948557) (lf 3195173) (lf 1008922876307046484)) (node (lf 1351843) (lf 990912328639266970) (lf 3375481) (lf 963870384271835190)) (node (lf 1378131176212152338) (lf 61029808136231) (lf 116555346771979) (lf 8855419056655101018196))) (node (node (node (lf 1302663) (lf 1117018059967381604) (lf 1302663) (lf 1302663)) (lf 1605768) (lf 16712130743) (lf 8855401009271242670104)) (node (node (lf 1302683) (lf 747685504979615776) (lf 1302683) (lf 1302683)) (lf 14698602707) (lf 3244363) (lf 1026940573351444570)) (node (lf 10847144907794593103878) (lf 69825498701855) (lf 83571943604235) (lf 9150620988537844842550)) (node (lf 135802505339063) (lf 1630363545428901930) (lf 1026943869403299936) (lf 1080980466318524500)))) (node (node (node (node (lf 1597573) (lf 8855464093750886432854) (lf 1597573) (lf 1597573)) (lf 4228309039) (lf 131957436235982) (lf 136347898544135)) (node (node (lf 1243006692703223812) (lf 8191075019440519381000) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 8707854109071898132676) (lf 1720444884563640382) (lf 1080947480969691160)) (node (node (lf 12819095707) (lf 96764003287088) (lf 12819095707) (lf 12819095707)) (lf 48934106488855) (lf 3318163) (lf 126455380951142)) (node (lf 95669055742114) (lf 1013431976714698912) (lf 123156846141536) (lf 1008918475173527628))) (node (node (node (lf 188423) (lf 1008926171754922074) (lf 188423) (lf 188423)) (lf 14161584323) (lf 132507191877809) (lf 7822239225953552613400)) (node (node (lf 118207768879251) (lf 747678907909849108) (lf 118207768879251) (lf 118207768879251)) (lf 14966972619) (lf 3178761) (lf 954875282731991116)) (node (node (lf 3422855203) (lf 999910174259609674) (lf 3422855203) (lf 3422855203)) (lf 66526963769429) (lf 3441003) (lf 8486457137089800208438)) (node (lf 16040583343) (lf 1603338648727339044) (lf 1035940071326973963) (lf 8043744303011894837332))) (node (node (node (lf 614411) (lf 9150612004428334268512) (lf 614411) (lf 614411)) (lf 14295867589) (lf 8523817079) (lf 8265096191712208519192)) (node (node (lf 48929945329673) (lf 101165136936982) (lf 48929945329673) (lf 48929945329673)) (lf 15101206673) (lf 3309863) (lf 1080980470345105492)) (node (lf 1417381) (lf 1810651) (lf 3473785) (lf 981884782781349942)) (node (lf 12349374612) (lf 135255904018658) (lf 981902375571374166) (lf 1008922871877861460))) (node (node (node (lf 1695903) (lf 1117018060370149476) (lf 1695903) (lf 1695903)) (lf 58829979607107) (lf 1117028512710705334) (lf 981868290106933272)) (node (node (lf 10671579283) (lf 101165807894560) (lf 10671579283) (lf 10671579283)) (lf 14698569875) (lf 3490125) (lf 1117012565899018330)) (node (lf 15503646887) (lf 123710025195735) (lf 954846692946640920) (lf 100064014712886)) (node (lf 1107989974220062870) (lf 16175177933) (lf 1080987064931844192) (lf 1080980467258097748)))) (node (node (node (node (lf 1335443) (lf 8855473100950141190230) (lf 1335443) (lf 1335443)) (lf 12819292319) (lf 1080995317645164718) (lf 918828892184739864)) (node (node (lf 1253525) (lf 855785093397463048) (lf 1253525) (lf 1253525)) (lf 8707854107422429315212) (lf 17249018081) (lf 1080947481909264408)) (node (node (lf 1318945) (lf 12348883014) (lf 1318945) (lf 1318945)) (lf 135254830145746) (lf 3490145) (lf 1117024660526923888)) (node (lf 1062946280693907596) (lf 6913040483) (lf 11543830654) (lf 9150611993433217990732))) (node (node (node (lf 1237127) (lf 9150612001129799385178) (lf 1237127) (lf 1237127)) (lf 1017928978064244931) (lf 1153054011597390000) (lf 8486322012608304431128)) (node (node (lf 7895918115861830975622) (lf 828750302432985110) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62128917192781) (lf 3244303) (lf 1026932876770050124)) (node (lf 11476967587) (lf 1794139) (lf 3375473) (lf 954863185017077814)) (node (lf 1369155862660497424) (lf 129757741858980) (lf 963886874261880839) (lf 963886875604074580))) (node (node (node (lf 13758472325) (lf 123153758896224) (lf 13758472325) (lf 13758472325)) (lf 15369543813) (lf 8523800679) (lf 8855392002071987912728)) (node (node (lf 10330573015638421454856) (lf 999881586957139990) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1728595) (lf 3424567) (lf 1008923975818674262)) (node (lf 1876133) (lf 14832804045) (lf 3219847) (lf 9150593966940080570422)) (node (lf 30239992635415) (lf 135255904018598) (lf 1080981567373705302) (lf 8486529211176512684116))) (node (node (node (lf 2214731785) (lf 1117019159881777254) (lf 2214731785) (lf 2214731785)) (lf 120410282221763) (lf 206716307161176) (lf 8855446045267516456984)) (node (node (lf 14832328853) (lf 999887084515426336) (lf 14832328853) (lf 14832328853)) (lf 1531272257522516036) (lf 3473749) (lf 123156845903968)) (node (lf 12416589991) (lf 122610245099679) (lf 1035911486239457304) (lf 7896161338824648720460)) (node (lf 12416639129) (lf 15906480301) (lf 1035953265466703883) (lf 8486484176279750525014))))))
set_option maxRecDepth 524288 in
private def p16673 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27d2278c35706be183c27889c50c1513c61ab84f1092628144f844f189e2015c0288a010b9a26ec2db828f0b32091c1fe85fe89e3184c02b805509e128161af860f0c26015c02a849f0be6166403085b7051a13c627884db13c127fe1ab861300ae015430389f50c160fbc29d84f7051a16dc030859893eb0d7c30789c5893a271424949ed80c2068a4eac49d09250d7e50289d513da17344fa8a010bd2184c029805706be0d642db85f30662275c2ee851105ce13d44ff4a0593aa27b42e6805700a20c3c184824104ae0d1c2db851109ea0a3a501c369071d28061a982e9061127b64fa8337067617cc4f6858093eb184c4fa8551130927fe02b8051061627f6120828e93eb27d42ff853513f726f430349f989da14941da844705fd27de4f0860a93eb27542cc89f382ca07624f8c0f5021127be173830a93db2754096804f040a03aa4f5c4a1092527a602780ea93cf128416a839c93cb13f417f49e385ce0c224eac61308ae029c04f85cd0b020cec4ea498d865a26324f0c60707df10141f749df86ae276a4eec51b0719276e07a834a93b30d8418349d786d20d121a3c05300ae0b7c174834693ab11fc04a805700aa154427685350602111c1f8860693a7146c28e84ed0aa60c04221847e93a3055c0ec49cf824e0e424e6c3a9074e0092085c33706020bfc04a824102160a8408f82bd07210d1e1a385e8939704bc095807a9393029c0ec49c782be074a4e2c3f90b31270e0d9813f827e065a4e0c3fb0c0e26f42ff428d80ae014414649bf8bfe0ff42cc49bd80ae01544cc49bb87fe16624dcc5530a6d0a3615f828c936f267c28789b58aa611fa16dc2db00f5269e02b805507ea17fc303899987420fc24c9c2e3068d0d561aa834e897b0a0c1438235064d09a613484bd0069159625e8044891f0ffc14f439b80da01ac20e43978736123c1cb44cf85de0d441bb8348801f133c0074561932605ba2afc2e7060d15761c981308237046c05e4555845e099a2a4c4b70069151e0358069044114f604d814f004914e608c808f017914ce11c823708a514c60db82208a5b147c1c644c1817e11d40f944a7933209a2045c0390981011e01d84a6804f022c0134035806a011a022c035008905b601c816c84d300ec13442678076099a13cc05704f1149e2aa852c8a0f155428344df8aaa137a290c5550a4d13ce2b084f289c715744d344a58aba1292270c4e309c1147e290851e8a27148428945098a421422280c5210a0113de29084f68a5f151c29c45298a8e14ba27ac54709e9145e2a385288897159422544db8aca14ca268c5170a61133e28b84d0839f14f40e744a98abe12a2256c55f099d112e2a4844a839f136c0e7400f895a003a255c4ab001d12a6254800e894b129400749b386c2260205ec03f0179030e01f80c2818b00fc06240c1807e030205fc03f017d26c6235898682f301040bc40e5807e043c07280bc935f0ffc0ce49ad88da120a4d5c385070e0bbc1a7454d86d61b72275c02104c5131e0d9842082df00e40b742b3856601ea25fc1c300f512f627384b680cb00d403284bd0aba12dc0238005098102d603284c70169001e03284bd097e15742a684b709d6011400382669347019425e84bf0aba153425b84eb1346099a168c2d100f526a603082a0934b00d44d249a7897a01924d2c065097a157425b8046898313040b749a3800e011a2a5c5610a96112a024c03500911396166839c898b15342724027804e00d403f8045098a025a4d0c25312b1267e172836706852676171833b131912ce2598500933725a41c7499788ae11f22b1c5670a1b158428645538aaa154a27dc5090a4215b2276c56109f51366230836b0931135e1f1895089a715942b18988898b13142af84b8837f13640df44af928e148a253c4d309ae129c25784b709da265c023499989ae145c27644c7898e153425f4997800e09a24c9c99309a526562ae84d289cf157427349938aba12da2a2c5670a6b158429a44c189ae019425784c089b3019426c855d097912c625885449323115c24b894908f5253622b894c931f095c1af8306931b0c044c5c50108fe12ce2598558896b12d42b1498988ae126225ac4b50a9e11fa242c49d0909261e24e8482930b115c23f4983824e0ccc1c7498185ce25f24bfc4630931082604f820892fb029c18444dd8aca1372104c20903a925ee1b080a1061125e6027827092ef02c40f344fd8aaa13f2265c4b3099525d627c850b8aca142a281c5650a050ebe00f8021075d25ce1b1805b025e041a4b8c1430366065a4b7c469066625b6058831a835f06bc0cb496b871a25a62a985550a39259e231821b03c9259617082fe92c7083c109813f0f4f06c40cb479d8f3a258c1f083e70f4d258e3d883e30f491e763cf879d07ca1e624b0c49f0915257e0398024887f0adc1434439887210fc0d682bb00f50d6e1ad829c86471134228832292bb11ac24445158aba1452193c35b05410c86193844f06410e0e0af83c487030e0c03b838092b70bc417981d312b305a40aa802492af117419e847e92ab0d8c249495384ea0fba4a8c47d076e253e2a885258ac2149216bc275068d0b1e16382d700f5253623e894b892e25262a789478aca158a4a2c45b066a11fa4a1c45d08fd250617582ed004905e60a081af02f124fe1b382e50681) (q (ReplayFast.packedGroup 6 0xcc432a453d82ba14f24dcc08f03a9236e1f188da849b08c41264607880a181a013c0d5004d24861ab8920914f282c453400d86c600322f9c3e10be526a61ab89c083f7027c0fd401580d60054031492b85060a0411d89da9247061c21d4015802a005c0cb80790501011e1e78046924303d41a6491d81ea084a035c06b00da065c0118280921f0aec0d9807a897312cc4a2400b8a8210aa003c0070002002c25c490d937211fa040c081008f0014023490787ce0f9443248ef848e0ee2474c35906111196232845b08c221fa328c6890ca2091c32f48e388a614cc0d7c3ad004905060a081ae91bf0d7420cc4a1112d105e20b807908311f6e1978333066a1f6a46dc459073e28c423e48d591aa171c19885c091ab0cdc19685d88897112c23e48cd8af600fc19583370af2161c51a832084f30f3c13c48c385c60bfa454c8a90ab112d625a8494914f00fc190807300de229a454c51f0721229e5008384914b0d844f1489d808211c41ee43238aae120209cc03f06450116203821b13e100de22d847e800702040d284e3006e12dc0018044811704e4045489b89a6265a44bc3f90925224607a820e8897112c2a744d1874a0efa1efc451089a0c92100c5e10ba611c410043db87be11341ed426988ae1252006c3ff13510016006800504d112ee1fa83bc8093012415e803d04e1108e23781fd0989012651a804887d3010401f803d1136232c06788ee840300fc1738324809301040248911007e239444b889111aa01c40378067113a04c447f80cf040215cc0f082211255012644b88d5007e2294471820b112200fc03780670262230c03f80d90af60cac2bb803f11be0104466847900e6019c01e804904de23a425d82570796134416e842307d1229644b83171122034c46a889d040201bc020890f00e215cc0f082211251227610588d4912300fc01e88a911220c5c4534897807e0c8446a807100de176444e88db112e15e41018221114a169244bc06f00ce00f406381270262225a46dc03f0642178c2ec88d500e201bc483890d0af2080c11085a50436236a486c06f00ce00fc06381270262230a483c03f064223542ec806f00ce082c0988579024e034c47f489d807e0c842f1807100de010401e8911113a23340698579040608842d2821b1219235651a803f06420104490891d11aa241c18b848908d6176c1e58922946b01cc037803f070e0e1423682ef0649034645080d11119229601f803d1122078445245ff8bfe1462296c52d0ad928ce020803f08de07d2277c1b903111316020803f03e905be1d283dc808f011c0b742a388a2051213cc1ab02dd0936151828904f2093426284ee887b0bc411ec23d08a510ee21d848d087928a64e58a288a2314bc288463f8c7e0f8c31e4a318aa214941da4a2f88b211ea516c47508a528ae1d083b494530d741cc41fb83f60752303c3690c0e111c22183eb0a8a1252303c3690c0e2882513c45708f500b62488107020a00b40314a25874a0ef2511c09d03b128861b48340943f100c1d183ea833f0ffc030819e943b094c12f802489d7004c27545438a42150a50dc157033515862b080349433025418049e58482279250bc04f01d128564a384969427140417f4a1184ea24fa507c36305392836238832494170d644f14a0987420eda503c275068122ee19c88b785c60c02444c88901a6078445b48899112034c45d497788d225da502c2e1065e0c024ffc369068527f60a1845293f7114c0a1821293ef143428d838e93eb00e409984a493e3117c24b44d389a6153a49ec93d12260f3c49a43bb87ce0eec1c9c94f08f90396088813101ca0e4c11081b1042603e4222c44504e1039608880e500f20882072c9e1022212a410980f101ca0c824f0c03f0641270617789da93030d744c043b987420ee24dfc9b907d926ee21589ad8962155a2b2c55109da0c0227ec4fd0a6d12e62b28266888b06140ec41e98ac60d0a0f1c1e3088a07a2254c1b100f502d625484b8806f00dc05a49a788da120e24f848292fb0eac2398452818b045404980c4915b11bc309c1fd090d183e1f6860b842a063c10646078a2615b4288852f080a0fac22084948bff251c24a45f3873e0eda2f4c2e106560c022e6c2e10b9917761c7851f0ad9173619584d9060213f42b445b7840e07522c0c21b12fd14ee04f81d489ef055c0e944f5813e08140ea43ef889e0d844be435f86c20c221a3c359060d0a3622b899c80af101424b4053842a1362028c35f00a214ec02989a70c15014e028853b0c26015c02a89e080a30a342f9835d07de17a4029805700a213dc28989930b9a0d1c4c7830713fa16da1afc28d0be60d741af860f051f127c249428d87de17a41af860f0c26014c02b805513ae143c28884fd09ea14bc14785cd05c60a342c085ff0bba12744fb45dd86be183c4d684830bba113419583bd04820bfa146c9a71382182c14685b68b03015c029861307de17a44eb85110a5e27ea147c05700a6184c1f785e913ae144427a8361014e015c028830f0482095c14785b687df03d41f744f185d2263a1f7c35f0c1e0d5c1f78493093e17cc278805300a2029c04f85cd0b020ce44ff88ac8b3306c411043ef937e26ec30583570c26015c02a859907fe181c2db83ef0a7613dc02b8051051e090412385cd138b0ba418349bb86ae) (ReplayFast.packedGroup 6 0x3d41078599154204441a68295020d144605385b689770eac55642f981ea005a168c50706350b0616082d082ab264c28883ea80db03d414f406b84ea091c461897509fe03b42978a6f042501a61b3838e80471e9c109801f00460be44fe402d85c21b7200bc963040e074a00ac01701ea2aec4b18155002e03d44c5896303b2027c10987a706ae00b42518493002a2a844d58599026227c40368386802b0d5c1a6892b002a01ac03b8a9a805b083c10981b112c6074c0fe822100d204440168a7e87e71c8c2e686e8850f0afc4e74211929611fa0aac3fb147104e622d89b6802f005c09c815502d22ad410883f5097629fc00d801d0b8e17ec2d985e50bea03b4558845704ea0b5c1f9850f0be226d41d2889d11a9084609c86ed02721c1409c86ff02722ad4367813902aa1c0427a84570d7a189c19d89b50a1e14dc2b48210827304e41b1825907f6268409c8a9f02aa11e4251413982aa2ad409c871d0de62b5436a4139956a05540b4813907ea12ec53f801b003a03b4558820d042a164c14385bd0baa09d419b82d712ea143c12089b5144a1164308428786d22b544c485b10ace09d428689d682732ad40aa81390dea1be420286cd066e05a435d8593057e0a1c52782690de21b744ac847109f2114c1ee894712b62ae45664139956a055452b81390db52aa604a899c82731c8409c86c8953b0254307c1f903a904e619b8275057e183c09c84f5066e294431986eb0e2e049c1c88a6b0a3614742008535153a26d252bcad50dae2b4c303415582aa2b6c38d415582aa2b6c37b495988e2114c16f82f305e20c044ac89dd812a07620aac15515b61c0a2f1c9dd068105562f1801786c6096454f801707f6055425189a1859e0a5c52b84ba82ab2aa41de83c501e203bc1d381548bc7268456d8722827305a455d81390bc60a1a4d0cadb13421c7c2cd84ba93432b6c30382750d8d12ee0b4828707ea262c25d89a1077d2b6e10389c6934303c44d04ad982be0f02141c2b105052b5e07e81d895ab0da422b8337136a143c2b48a85137d2b4e13a86b682ab05544ac842315a300945588071150505a6052816903b12b3e172836712dd2b3652e86a89597101452e4ac98b3201a4088802c8b33084c2cc820e958f097c1e049ab9542041c016806d042600544d54ac5880a118c24a4ac38442083a4f8c2ef08ea27c2560c2b705012afe0c783ec949f2a8c4d68a4e957b0e94535498b87ea29fa4b5c17107b904264c588c2810f25ac23f4063820a0424043806285af0b8c16b4a7f9576258c1df49ff86ca29fa4dfc2e313fd0a1e1d483a7155909864df847c80bf117422c8736802f0d8c1fd801700be0984143413981e203bc07a83a9074e257c09c8aac95770ea43d34ab983d62a4255bc2b7070d065600d8145032a01ea558cab115591dc622b845d08b21dc255ac25b155d2ace0af81d8870b0e8c20183ec82730e1409c4ab180e2065a557c0a7155d0a7e14f820f02220412557c361061d2ab60128aab81e21e9a54dc131020d0a7e0828109010e04c2143c287053d29a611a828093e30ea4229495384ea181a307c36713ba24fa296ca6908fd111e1d1840f0c1e27c2134c36b066214b41344211880a09d44a98a9b07d6063c10a8447042203b416b4aa992c60f12553c9bb132d2a9610a81f69547101c1f28428954304741074a4b87f6292a54fc3fb12a92a7622083ea83ef11bc106820f028203bc07881f6953710141f58441092d0a1611a82848a0f141c2874a6988ae11743bb4329817a0ca2029c94700a527561fb89d492470da45344203924609c20fbc1f703e6080c05f4a998436136254bc0fd04212a561b98369101d2a4e1b4812715152a460a0820c951f05041ed47a784261e9c107418188020f6c0c0843a951b0dcc4044a8b933611fa544c94f08f505461d48151077d28961fa8a24950f11c422942b9857210ea542ca47131129de2078a770a8a27c2541c22104192a0621d83db030209c21c9c393145529ee53b854514fd284e515852b942614aa1f9c40f08be0fcc2b38a7b092d0fce2868535132629c41f94a7f881e117c24a4a7d848e27e253dc215041929c60c780ed042529be0c7899889af29bc29544bf873e116426b423d88e629c20d9c1b30419071e0e384be847708ec11e417b87b605ec21d4a7985aa0e5253bc3a3081e0faa521c11f148529d64b883dc94e70b7c1804a7182ee0f72537c5010609282e4fc8a0a94db091c4b24a6b88e20f5a143c28705620a824b4c38f12d211ea534c36b0ff9299e22b89b494cb14dc2908a2a93bb14344ee4a63881e20e252bc01d14ad29861788024921b0e8448683f094bf07140d14a5d88c6086c24b4a5b89420e5252cc17707b5295e039828682170d8c2a8855909da147c0854a5584820032529c2cf0019112e1d184590895294622c890d143d293e1f28a2e949b1144226831e9497096451244fd89fa0c02524c43d050d291e10a80ed041d2916202840f0fd51ede1b4836b0f6d25d6171899312ea0bfa405c3731015290e2508398931b0b844c64a4193160c1251fc39112d21202269c4d308fd0fce1d1840f07e528f62808559144d28ee1668394947309641e14991880a26424c6c45b131928de297856b092d28d64a489429463101c4f84a0b8aa2289a500c15b0789276e2a8847a9383))) (q (q (ReplayFast.packedGroup 6 0x29c0ec896301da167c1868361003e168209cc331027116864f1815d029e168409c858f0b251686198833d061215e44a0430d89ea167c05381d912c603d40ea83610b4207e405381d912c603d41b0801f029e05742d3845d061a17ac2c9430d814e11fc2a8852503b2258c077814706c2007c1dc8241061a0bac56845a193c616822d3c5a70b251686198833d0cc9167e05381d906c2007c00b859b0b2705740a78519128209441864519829e0574012436f866e12ec56a86f3066e115c1b7851906de0cdc25d8ad507c6164c378859d83f2158e29f81d30a7a075229fc47302ee14761d583dc86df0cdc25d8ad50b2a1644354821b128613d42a785590ab618944a3851f09c2049c2c08a5d04560e441b7836d010912ee22b80f5041e258c10a81d9012a11fc2a8854f09da251c180894b131112964b180f903a9069e0d3829f012e12940fd84bb067a188228cc6070987051c4a944bb83f6115c3668a930c411296252833d09ea1882252c6cd06d209de3528a350b01069e14f80970daa03d44b181d9013e074c109818f08ae069c55081f90b31069e1ab80f513520d3429f82731219025e14f85190db6025c38e86db03f60cdc4ac80ed0bea254c0a381a708ea167c1f1871702ee053c0ae84bb07b9025e38e856301da0e8419b86f905c616742d086b508ba250c4da85510a1e1474276854b13260c0446181cb039a09dc04a8241049612940ea81d90986025c0938391030a0af413641b5844206dc0da83da8ac70cdc4b181d9012a1be4171830109fa1404200855908fe115437587708a330a7c36d83370a3214b607a89588a3303d4109818f041e0d5c14f8599154204444ef834d020a0b7c1398095060213fc280852f0ab22664296429f802a005c3868017053e1c0a1f9c2f107562a1a14fc69f002e158c0fd87230e3618c419c8127053e1bdc1b4898b071e1b1c28d836309da143445d8519137d0a7e0fd801701ea0d5c107821312c61e9c14f821503a6050c04a81ef08a60bbc1f9495b85e225f24acc96312a707e40e945638d3e005c4a987230dee1acc1b4821b0b02158c2b380ed09da258c0ec8095013e22ec318456386d226fc2b1897e92a703d410789630b3208540ec8aa1012a26a41f9494f880a2b142a283ec92970d9416f89de8df7005437d493f802a005c386483789ea19d2380ca910bfe0832191c51706451bae2d9821308a205041ec44fd92c6084c0ec818f012a13f2371c36301fa0a622ffc3e10e2a29d41ed44278b66084c228814107b906fe53285b6834f17fc2404085810a109c0d381be8d3f005c36c460788f617fe4a78a088bc70cec19686668bbb0f9c23d85510a9b14942768a0912ea0c0229fc33d1381144e1fb895485a3140c2a7405388d202c41688342802f014c00a80170df5144650a853e802f005c02986fe85f32a440f940179296005a160c46105ca0dcc0f48498827b13b4502401f803e2aaa00bc511002e082417c80530dda1af428986ce805f1ee42a687dc802f14441b189d505f2014c017801701da1c1437686cf0d561b7c380840514ba0b8c1b981e8805f0d8c104846f03ee108c0fe821f043a008c0e981d501e200bc07e80bf03ea04f40128533090e123416082a08bab1d4410d88368a9b0dcc2c04519812a03b414f45138dbe189c197806a8a13177424c4053802a0be42ea850900a61bbc38786bf0e12254c303870a80a7005417c85090dde175410480530e1e1afc38486e30c5114262ff85d50412153428489b30a260da428c85e30d3e09d453d862b136218ba34fc6070d2d178e2f186070e31178e4c586070dad146630386c48a27142423682090a261464303869e8a3326cc2f1871c8a27261c3d9450984121bac1b489590a12188c316862f05ca09d424e8a2114f6144c315856d08d6160424381fd0c3914261b481270dc61b941728509066625bc1c785190d5d1b8e093836904ea29ec3718581127e1b9c353849d115924fe19989f7127d1b8e2b3850d127e1b9c4d886e292b3082430f8369024e1ae41728509066625bc1c786a30a33256428c46eb8d9218cc09386eb06ce0ccc1c7851b0e3a1434508454d8bfe0be44ad854c933f049c19c838e93070c144778975812a051c0ec495b8c0e1bd22a6c2090bfe0be437c854d12b61aa423781fd090e127437a495b8b0215b436e851f13061892303c46d130d142623083690a0a1424286856d133e291c24c45ff9296014a2f1c98b0db5014e10485d505f2178c4ad83690bfe1b0c372862d057e014c4ba45ff86d2101430382750c3e1ae4093833308c217fa2f1c6f90d921c7437585e30c65262e19c806a80a70ccc1c680ed0a32014c10745e3857e0b9413a83670666178a24dc5410ace10ac111849a8bab17544a5c46d040e122227ec4fd0b6d1756104801701da0d8c4ea82f9129617544c586e70dea18bc4cf8127066627da4c5c5d512b625d437284051316159c28689bf06861b2c16f898e9317160424d8aa50d4d25d6230899f0a2615b42c084d9092a085420281f70d5d256e2ea86250dba1bcc093833308c210142ffc5ff071d256602981f69297005c07682f90beb1bac37c86330666267c1b3812713ed17561b4854c8b9b0da41b586648b7b28dc2dbc3a107d916ce4fd87a68b630d5c07a89df069e2a8455b437f93520dfc2cc429586ae) (ReplayFast.packedGroup 6 0x42437940178046007c00b801509420d742498513012e069c0fd820900d61b2409c861e84131be435d845708fe154429284c311dd069e2508513034e01ac35189430aa213b4461824105aa09aa0d3c6bb0d521174123847f0aa214942768982802f008c00f83a1002a12841ae84930a26025c0d382090db61adc22b827508fe15442a7855b0a6a251c270899907d6063c20082d5041a10ec10a81b91312005c11542098fa2171422b847f0aa2153c0fc8535128e074c0ea84470a7a14fc3e541a789420d7436d827706ca29e204bc0f512c6083c0d381d28047007c0118097051e082438c86f500d61b12104c3e704121c7414f86c284130f9c10482e300d6177422b86c8853f091c5054097812e0a3a146c51903a5025e14f8719053e1c8437a8457136a143c29b8569088e1c4c04b86b103f618bc09cca9d0519025e00a89430b0215441b984ed0dce230c238824102720b3404b429f802a0f9c16086f3053e1c72160c3e7002a082417185dd1426115412082cd09021544276850d012e04e2104c2090df10a7e51382e30aa213b428689f90602090404a81d9059a025c4b1428f851e1b5214ac4051376289a147c6d70db60f9c104c4051322088c55341cf85ca25b20d8c24111b5008e00f80f512c6083c10981d30362008c0e781f91585008e07a820f042606c400a81f704fa0dec10f89df089e008c104855109da04e2104c47f0902116c22e83e70e95008e36a834d0db5007e01180e50e36008c00f80e5041200540fb86f700d61b1a104c02301ca1b620fbc3771351007e01180e5003d07ae0c781be803f007c38d409785c60d74076834313260d94139839701f60a6200fc01502761b6404b801e83d30e5c1ce837d091a29241ad401f8742007c00a835d0b361bdc391871f05c6101427e80ed059a0554139808d08ea07e40ea81d301fa07a428c408d81da1acc231821b14ba16f42b3818f0a1a08341a1808d06ca0e5a0f4c5330531050e10787a7042607ac0a1819481cb269c00a408d825a04bc07c80e503a9008e011808d0db207a437b86c700d61c6a0f4c0f5039e14b42cc41cf802a0d7403b837b125624820d3c1f91591023600a820712c1008e011808c820b03bc550405385c211a40588053063603b4282810509da2862046c71b002a023409dc4a10a250236391808d0dee1c7c20286e908c204ea046c723002a03d410787a7042608540c781410362050c13e807706f6087c20e89df1242113c1398a77133214bc2b5802d092e10141ec887a805b1184231874c804700b40d380150daa07a436a833f004603b400a871d011a07dc10a82c10dc9069e00a802d034e073c0f4c46f011b0b8c19f849f06ba0b3451d808d06ca044c2cc838901da03ec15b83430532279428741cf890600520d3c01506ba275436b81a708aa1b6c20286cb02770dcc09d849501da159c2698212834f0cfc01180ed0db61014365813b88c20dcc17281e90929023624f84e4805b00541ae89d5034e00b40ee81f7042a087410f827d0de60e842c885950df21b7437a840508c20b8424b856709da14d42a582ff060216dc1258245011a04ec0e784aa805b00541ae828f052a069c354802d002a127c1ae86f90dba0824312829f06ca28ea0d3c01506ba0a3c0d381f7043a087c366827d802a03d43d38973003601ec13e83791241069e14a86cc802f0d945214015802e005437d413992c616cc0ec82df1431005600a80a7114a04e200ac1390612005c00a81a7012f03d41778096827304e41848017002a0d840d3c6ef0da22b543874139834e0c2400b8015014e07644b180ed02710d861848017002a1b8419886d109761c3a09cc6ef02721b82184c017127d06be1d581ae83df0eb44b541a785d203d40d380978b6611d41864017802e00be05381d503b2258c0778361003e0c24175859e802f025c37f802f002e13ec04b801f03de074c29d8147084e0fcc5048523128e136c22385930b390fce21383e30b3a0cec46683f30cf516762e387d507e70fcc28c41ef89ea005c27d83a108ae025c01781ef0b3a07640a3895107c6007c21385d50b270cec31341ef805e005c04b81ef03a614ec4b180f50b2507be0178017012e07bc063809f03b2258c07a883683df109c0f785938f8e0cec33a41ef81ea0bbc186820f0f4e084c0f789fc884f178c3dc83350cad00be213801709f6025c01781d50a7602542c9402f884e00bc00b84fb08ae025c00f847f0aa2153c29a8947088e16740ec85970b4e1bf22eac5c70faa169e238851902fa14722cec095013e164a213c02f002e13ec1a68457012e179423f85510a9e14d44a38447106211c421380ef0b3a17540da8497041a1004547402f802e13ec1a68457012e169c0ea847f0a9e251c37685f503f200ba2fac45708fe0b8c26c83730dbd00be01787328bd70dcc26c45a789f6005c1a68097013e025437685938c4e0a34367434d88ae03d41ab820f042608540c7834c89f7025c382429f88c202c42c084fb0635005e04b8017053e029c0ec83610bf2007c2c945a188e2238a26cc5510a9e14344a38a850685134e0c785350b6d0dfe22b84d286470c8c1db436f89b2299c2b4434d88fe15442a78535128e26644c4827306ca0d32186c0f506fd069e17485b0812f0c3414f809706de069a2cfc14f02ba07e4568430d89ea)) (q (ReplayFast.packedGroup 6 0x187c09389850ab2147c1c7836506d20dac35d89a90d710b2e18782ca862b150c1da4313851210a2159c405046509e651884af0be508ce1d085170a5e0dec1db420b8a36159c1c68425092902060d2808083a3064400a4089811200f408e82b2831b0aac119826682d705ac1e9406d86ae01b20c5c2af02660d6a06ac58906d615e2064c5a506d616ba01ac3371515004601a85d9019216a410585f9031a17c400885f707ca116423e854f128e01142fd40c988ea062a008c0350bb2010401e80d504e20324167818902be07444538010831b00d42ec803f07be2272073c9ad08f900d607385f1031a16a42fd821b00690636239818b83f2131201ac04101ce17c41ed840103ba00d4188820b0bf201cc03785fb070e084418a8317036a24a2073c18d006a039c2d480b10af6082c2fc8041007a08140c5814702be242448f85ef062e0f34191418d806a039c2d480b10af6082c2fc8041007a0f8c2f7815f040a062a073c1f900e2019c020803d031a062c06a815703910356020803d031a03260e2859680ff010401f844d03e900a601489f50a9100d610585f9007e00d446e83350af600fc10288d0806b039c10280e70626082c2fc845b007e00f42bd8335111e0c6406488c101aa01fc0fc81d10b5223144a28121026600a42a78035128e140c05384b70b8e265428a82e1133a09e418d8a5d055a0dd218cc06f00ce04c2073c20b0bf200fc073857b066a234a073c20b0bf20c4401f80e711aa234a073c03f007a02840734313808200fc4638205007e010410585f90af60cd446540b5816a00d2105c041007e01241b2831913c2176410588c90626232a105c423041616a218cc319084616a218cc3a7041701241b289e10bb20c6418a80b10af6082c48d43a7808200f4103818b02ae010401e818d00e2019c01f88d711a20f2c2f8846b06c2121c21a81c88713159423d437b8b6e051c0c7819c86f311cc262436180820f6a095c06102550d4e1fe8a0082a70ff40a9429b86a62712065c0cb11110a6614d849105310d6e1e784a704f10d3612b80148693028c47443419172228406588d2867f01d403b841c863f02ec1ef41c38386105421d41538752054c1df427d952a09f441a40f381e60092184c02501e2083a072c46501c90b161fa83be85730b1415c4115822a02fa05ec115012602f204bc805012e209211ac2350049035606488b51116033c45940c98192223c06a88c081930324065889485e7046405f42ef813e039a169c1b708410b0e26081f081e70d5c17b80f305862b041a742c386ae03ec1a5828101e6257a14ec3bf074e0ea40ec828f81360092108c457042100e622b84b4800700e4001427d86d620120d3c7b7034d09ee23a82f308a5095e1ae89ea83d7018450741db813e076a0d3c7b906e61f1a0a1c5cd0cea0dcc333412f8cee0d9c33940078076001a016c457005904ae1b1848e81f70d5c1a440e588b22082046c4a503a5016e4ef892105ea0a02008c011003a00f4131826e803700541ae808d0286016c25083f705a60e741ca812f025609ec07d87a7003610e202dc01504ae005c04681eb08ea016c36a80e5067607ec31640e5802a09f438d405b811a005c00a805b01ca0cec0d340b9825a02e40ff8a16834f07ec3178633080a0f9c55382231299039636b86db01ca0f9c22b83a106ba0b344cb8951072625342a881470482085429a81a703b1016e00b805b011909f624f861283d7005c04681fb061e016a0f4c309065a0cec3364155866a197a02dc01506ba07ec14e81430e461c6c2cd871f0db20b2c2028475059a055427281e9072e123402d810506fa292403d8297043a090438081eb0419055623a8143002a0a7437b82e30e461c6c20283a10b3604bc095815506ca0df44e5828f043a03b41068343028217fc286849a82ab0054166835d072a1234190827d01da03ec0aa827306b509f6107896303da074a0a1c01501ea09f4107897312c60b0c10f814303a50ade3fa869d065e20a213ec0f5041e0adc10e827c853b127c456408d802a04ec046427b853a12f413d843e811b005412b84f5011a005c17786d5067618b2177c08d002e00541ae82cd05de0e5c1ce8105091a166419f833b0c660c7c317433f8db61b5c18fc3e708ae0e844a88393028e09040ec80fd064d0c3e187832d0676188a187c6cb066a1882184c7bf066a197215bc015154204ac1cb425789e2095a147c20f0f4e0a3c10940e58db6101436b408d805e005416682b705de03941cb86d9020a166438d81f70dee1c8c38f82e3080a0232177c015059a09dc22281d4856f00541ae8309073a0e5c24681050b3203d41c48079056e0bbc56b835a861300541ae812b04ee16640ec80f501f60bbc03c8389072a123425e829c85df088416dc13f04190b2e36c86e9065e18c2160c46905ca09d41b9806b0a0e0d0208dc32502360c7a150c45708b620aa14fc45708ba1dea12bc35d04ae0b344c7830f05d60a7c24682a1052e040421f8396853f0d741ce8395020210fc14c4209831e0822147c01b095109de09580f90b31082613983f0839f0b2c16d41a7827216dc139818f152e0a6209cc3a107d5042616a8270802f00bc00b409784ea1e3a035c373039d008e3b8847a803f0b8c1708802802f007c01180170daa005425085130e3a1b0c22b82470976) (ReplayFast.packedGroup 6 0x120406d84cb0ab10c4e1d583d685f7055c4a9416382c60762168c7db05a20cec19e87b885d30ba417d42d18fb60b44407430b859a0c9a168c7db06721f0a06bc7ff06d620c2069c2d10d0219841958670819b0d0406688b101ae2232066c0d3019a221a168c2d10bc6195a168c337138106a6324864b066e194a02ac1a900a9034606883988527026c4f9425587fa0f0a01cc3ef007101ae17285ea807311c422a80390aa211fc03587b909ea178a035c45508fe0cb44a284f50cad00e627a847104aa00e4035844f0b6211c422a82930dbe199c3fd829513390a4e12a84710bc6261401c829306e61bb4159c4ed06f60a5604a89d085270b842a7850308aa0c6c05884d90ce901ae22a87b905261f1c27a8657066a2514168806a8527113c2d8403988e600e4355405b865a29b201cc47300b61d6412a8039132e1544276855708e21d0c22a82950e660cb4536872907fe1d6c14983930eba09045294295889e0a5412089d8852b11cc02d8759007211541c9875a85270a540dc82b280b7095401c89970aa213b423984710e8611342278a4b0e520a4c02d8732807311cc227830b00721d6402dc25b13b100e623983e70eba00e416c82c908e21d0c227830b12f618ec4a2854f128e0e2423984710e860954008805b13120854107820d01de0c4a01cc25508e611c43a1844f061625ec31d833507ce1d741c486ab038a10ec20084130072016e1b2837300b61d421c4c30b089e263a185c47308e21d0c12a844d0e660cb44c2855109da0a4c3948a4b0eb20f9c3ae8729059e0fdc4c285510a4a1d6c1858061001a07140d18241028e0ee2185c72905ff0fdc1a6429385c20cb417f8241048e1d641de83fd0d550956149844f08e2204412a845508fe15442768ab3012a029c1bd87dc8527113c238881104aa11cc3b0894310b20a4c3ee844f08e2204412a84550aa21494185886107ce0e24504885e87130f9c1708255028e076404a8388861711c440887dd05c20c2c42c8241048e1e5c167800d0e090c2e27682ff0fb90a4e2388811089e0c2c2a8852505250c2e12a80368527113c05381d9028e0c2c12083b910bd095619683350fba25ec34141eb82c602a40ec40df84aa0c2a045c3ff03d500060d5800080cb020c4d2405580aa022a004c29301bd00061e48065000200242b043a986760cf43e943a787f207140ce439991ee224c06988be852f0d8c14b4065835601921c6c213022e08321c3c2bf07210dee170832d06010dd612d855e86df0ffc4aa435b91e6033c467435182ae076a1a4ca89145506760ab819c862f0f8c348431383a201ea17dc7d5067a196a174c337067619ea16fc337067619fa158c7e307c61faa0a1c33b0cd104be0a1812f0d0509861d1840307ca0982157c4030626287a13cc9f913b5097e1fe816509a109760ad83fd077d094e1728a06847310141f64237895a05220fec3fb078906de13c86a082a309fc11f411588e207bc28e8024808f0abc02340f3855e04cc117835a81cf0abc1ad40e381ce10b206cc1b70839034606880d9019e234a06fc2b114d1024e04981148183038c05bc08f018102ae08c80c2814711b4244409981321b1c1038adb0d7e028c24e86c507c2257436040a381321b1c103848a813307f4351858b01461b041f183e50d7e1b141fa838302a2090412f825304b61adc055833b0c3e081404c40ab8b16250c2a884ed118603cc35d40a383fa1a8c11c86bf07ce1b1405586c90d7e051c0a7815d0146162c10d80df0c3e013c08486bd02f61ae4535826f07be114405b85a082f70cc41b740df81be1af416a817a81bf0cf418b40a38b16100412e86c90d86159c2b4821b042214942a9837507721adc120894101460d1c30f89570d7902ae35182370156113c23886b901be15a42a98943128a0cb430f80a30d6d037e364821b08e21ae416f825d0b022a6435b836506e61af41ba86bb05aa12841a8894308760e642ad81b9023e138411540ab8d4608dc05580df0d6e0dd44a1854f128e0f5c12ec40114ba1b2206fc6a309ea187c12e86b905ce037a12ec45d066a25142a7850304ba0ba435d806b0d9109764a2854f128e0d1c35e8a990d9102ae351823708a202ac35b80a3068e187c35e812712ae0cf42ac84cb01be1ae405889dd01b5037e051811b013a27ba055c451046e0dd44a185510ab2132c12e86b9064a09bc13580ab0086013c16a861f0d7a049c06f425d89da074c0ec8205012a281430f423785f61144226825d046e1ada12ec58b04ba288c47142fb846e1adc1bd82fb089e11c435c8331066a1af41a4861e85f709741ee858b05f50dee12e858b1286153c4a382df0d92297420083d905f705c44a0845285bf11c435c86c91532160435e836506b20b5452d423786ea08dc01881d8846f0bec2758263046e0b7a1bac33706761af430f832385aa25e216fc2410b16250c2a884ed0b42259435c423983fa1a8c0af83a50782090412d86b703a6076410280950c3e0cec4a1855109da0c0c16f82e108a611c435c41fd84721b1c0fe846f03a60c8c362858b15b61afc1f086c10a7e05dc28c89b903e908e60fc837504721b021bac1f90b16158a191c1fd090908e61f189c70d7d075e170832d147a0c02051c0a3061502661fa815f02a20e0c1df81d7047200c404c80248633029c0ea431789ea)))) (q (q (q (ReplayFast.packedGroup 6 0x184400180070c1a00dc4c282cd0aa216d427984ed009217f412d85cb11860a2c4b285e704e6133c2ed400781920074304803d04de09c415e80030c2201c4039841f000e15fc0378041007e108c11085ab043624bc48588d9124e228c20680cf0196011c47c8101115d000e003857f0006172c19d8339065e183400889a70bb5000e30882410006096c2fe8049040e1832024c041007a115c1dd83e7028e13bc07140378c1a00f4138826f0c12001c2bf807300de019c008813105ba049c19e8259120201242fe401d8192001c001803d040e0074308858904de09c40638361086e0024040401d818e0044064800700e6010401f803d003a09c415e82cf019a0f6c1408401086e02042c38037141a09a42bc408180de001c0338131002203240938081067a0ce41998200810300f41f4889511f623f447882ab01010336003857f0c1a0cf409388a90799032606680d10192180c2cd803d04e20af41378241073e0f1c02080d502ae062206ac1b9038a1854024831508590346064803f007a09bc12d80cd01a217841ef825d0b3503462e980070b0e000c19780d1016207e42d640d1808200fc46588dd0796239a066c2070005032622c80cd019203541f2847d0aae12c401e8271057a0344551860481a3033422c80c901aa034401e83e500e2019c02080e90392057c0c440e9807a09bc12d83c700e601c401f825d08360f7c130848c81a30f940038041007a15f42b8815b0b0606240dc807e8193033422c8007007a03242a8847f04de122c0638011067a15f412d8576819313b406480cd04821164003803d01d215f413880c704b60af40088577066e259404380d10af103a6003806f00ce031c0088131067a049c1f488fb0796240206ac00700e6019c01e85850c0209bc138824104b609642e882dd067611fc2a884ed118625942f685df06ee2782068c36513c1033601e81b104dd032601e826e818f00f4084407f88b2100c21a404987ce0f84306403788a2113c02083dc800f0814001c2ef018e000c18c85768007012400180c70a76161a001c0c7008200fc0018007042a07c42b9821b0b11001e01b80070af100de01f89e107be0d942c4889d11360dfc066857e800f03444c64003800603240084003818e000c003811f01aa00fc02081f1042a01fc2308a2d0af205ec2c44007866e0e2c0378067000e04c447b400783f6000e29d8007006e0cdc1c580c700de019c020803f007a15bc0988573117e23d4476889308ba250c0f080350ab60ab408684e1000608aa003c037066e031c08f8129024603542b989430aa2153c276894709ba0344063857300e201bc01e830108921624110858114ba0db410d8967113e06ac003891881ab00fc01e80e8806f0cdc01b82e10aa213b418080d1812a0752066c3e509161612064c03f007a04b407440c7807e00f406880c70092019c01e80c9019a05942f040cd8092035406485d300de019c06380cd012a04c41ae8041007e03e405885ad03e20de410a860d0c3204f42808a04827b15b451886150832166a07cc32f023e036c09e84c8819303240ee806f019a03e40388ac28193019c063803d019205964f0846904e103260378067018e033407c8101012a04c41ae80d50092010401f80c908c213141bc81d308aa0594130c33b066a17020b2c01d08fe15442768165133a0c141bd85d70482163c1a7834b04c22b020b2c1470b96163425f81650b91032623685a50b461084064847e819b00fc01e80cc81ab00fc01e80a701990326259837a814702541bd4049946601c40378067008200fc01e822112c2028c008804901920bbc06a8131024e0f641ab81e1117d0bbe01f803d05dd123e04a88b6891b010449e448b807a0cdc13882d5002110a6201842889130e7c1f083b488db116c22e85a48513100c14484288033008400c860f0a7a254a168c45b08d9034e16880d285ef0bdc17a802484c30ffc1854113873a044c1ca415588b2098203ec32d02a9011e03e804687d72a3442c428985120faa242c94312922972210c421090a19141968638890b0cbc19d874c884318dc39783350e790d6e43f888507c221da176c42106b5059e1fe816702a62872175c2eb05da14644e44483848e135c1a043c588be0da424c43bd866e22da0b3c3bd139a059c1e24159829a0564012434785ce0d1a236c45d08ae1d3a235c27d109d11a6089855c88cb0a942aa431388e20c4a1a8c20506a10aa6238851c81cb11e40724053865e014a042c2a90109032e02180ca81cb115c0724461889e07d213cc247066e09e2226c229147d102e52a89f8837706ec205842a888b06e415e842c86df0dbc00a432781620c9a21fc99b006d10e61ff89ec846f08dc2744435937611f2213c2bb0839109625c837a8843108443d840f11011086202840710f10d6e43f88850806220a1abc35b113d018e1ab80f500c50fee3e2833b0ce50fce2888428811f0c94047811a87df03d43d343d991da231c0678898879f045c110409f813e27a21e6c33d13090f26198803683fb09640fe43c3814a026c0d743c1880a16da048c09114c10efe26382d304190ee610384f684ab27340b28254876f09f443141db840a076a1d6c9cd07810afe15f842887332104531883a82c702940b1438987f2056452f436b814a07621a0c24707690cae1d28ac6864f) (ReplayFast.packedGroup 6 0xcaa03ec07d0f820cec33740d781ae0cdc19e863681d721541f1885a81ab00643b383e30ed9024e3a283350c7902260c981b080f7006439d83e70e69009615a841c80270094003801280430b3c04581c5033e10ec15c84c68027008401282cf001a093c00c808b06c6071421c82b9029a004c0ac4021804a01ec01083f9003207140ab83a70876068c26380770a622b5c107407b85920b6416a8021004a0fe400c81c502ae0d4402e83a701d605e40c48259003201ec0ec81d1042a03540448095023a011c3b8847f0aa213b404980d10fce0f8c3f640d1916e0dec403409380321dc412c821106fe034409781a707c626741cc4021804200941fc82570032058c12f81c502ae0e9c21d81d90346063c0c98401012a048c07e810103e2083c08d82d1042a084423f826b0aa209042768535060a1f9c2db87f2810f248c049407b841e083407781d100f5008616a802507f207140ab81a3074e01741a882bd04be00640e781d90326048c080810303e2046c44b82d108fe10cc1eb85590072147c0438391024e04ba009c0210026047c2a380f701e2166410981110332041a02ac0550b6d017602e838881ef0834107819101ee01ea086c459035d03ae0af810c81af18ec19d873281a3035c1b4880a804b0094017c3f50699009601780248133029c0bd835e804b009404c80d103860c8c11e40d18132005c3874099804a095400a82d509420d7412d839513ce04ec0898365046a02641f180a106fa03440b2843b05a606ca04cc0eb0b0207dc2b386f10a1a026438886d305c6281a11ac0190c7e08d419d83e30e69096e0128017130a15442a78535128e1c24223870684b30ba41f180b884ab0c8c00a4009801209ba11ec23d07c61f9c19d868c847b1fb419d8694846b006439b833b0c7d0806428833d0d09070e0e183e30fce0cdc42c41c38fda0cdc42e40b9875202e2047c47105ce023c4f1418583a6053c1004025802a0b540e1802508262a0208dc01908f2046c11a80d2823711c40f781db046a061401082f1023506160ae820104c606141374235840a027a0edc1db03b20294048808e844311c40f7822107b605f4189803d03b108861898201807a075208ec11d02320c820c0c2cf07ee0a5c1368273030204e20ffc1d303f60f3c4b141fb85b6074a0b7c47102dd07b61fa815f02d204320d7c45b08ba1d1a0d6c15f03b5015e10d8056822f08344b18117036906ae10d85bc83430b5c377401981f600620a1c2df0fb20cf432f40fb82be254a05fc2cf04d500660d78019017e033c46f81a1064603ec050870f003202fc19188df0da2183c04a8629130a15442768a050dc1028605081430f75068600c80bf11be033c1f1832301f6005c075c0eb0f7a0cd432d40fb86ba0b54250839502260df40b283bf087503ae19d832d0cd503961d7827a817f0bec00a40b98cf20cdc32c409387d620ba02dc24112c9013e049820e809707b44dc80be806b02a4072403387f60cb419a8662804b0d7406889e68033006401983e707c60bec3894019804a11e4067803303f20f9c1f1881f03f61a444a2855109da0cd401a82a10c1e0c640e980190082025405287eb029e2674170805b108a0c0c3ce81a104fe090416686e306a900d601983e307ce033c0fd869110b6207c01983e707c625142a884ed0c1e025405385e90fd500ce02780350066012c433887501721a2407589810fc503ae19d84750c1e07e404d809501f60102025c3e5006621ac01983e5006a013c05c868503ee20e422b804b13021f7a025ca9d133900ce027802588ea05dc29f823d14b207bc18f8a4d004a109c02581ad04de00cc0c440e5813a0092050c335065a1962027c0cf006a013c40b81fb0d1225142a884ed0c1e07e418c8095140a1f8a027c0e507ca204c43583e5035620e41728373009e1a1426c8944809f04b40ff804f01d60254050898d0fbd06ae1f281fb0d0a25142a789471122085402b8906806b00d442a83e5019e214201ac20103f61a2430780a70fc600d40d540fb85e2116423f899d0a9e20f44a3843d10da27fc07d4035806a21d20d5c2010c1e029c3f1809503f61a240d58816806b049c22b803506ca0da44d4883c819f11cc0fd860f003207e44a98177019e07cc0fa82a905e508061f2860f05f6254c067853f0e0d06ae0d58a0483e3024454341dd8a9e251c2a885350782182c02b41cf81ea2244023811d0b310726053817b11d1031e19880c6838f111400641b182e20a8a0d7c0a70c1d06ae25983c88007000c48741a180060bda0bdc00305d50566001815882cf000c0b341658006071a0adc003075904f600182548123000c0484131800628a2094c003035d048e00183c2822b000c08a411f80060c22086c0030539042e00182348213000c0e740f980061462074c0031439035600184a881a3000c4e540cf800614f203dc00300f5033600182c6804b000c01240cb80062502064c8df002d031e1b3843e8103116c19689b480ff07b4055407380c2042a038c18f0372067a037c24704f21104221852b0769019e53e89da80930ffc03081a0808f058c01f404180060a3201fc003123a277c0c982f6807b000c052828e806f0cd4193401d854a099a008c3e500fd001e0ab89c88007000c00e807100820f6c039841c80070074064803d0c1209bc1388241057a)) (q (ReplayFast.packedGroup 6 0x4f40024013812a0382002c013000a0052009c157000a11e40ec801f01a607ac51180890252263c0368012803f0bec003800102ae12042ac851f0996154427681d9012a097c002801f008e0dec32c87d300c61cd2023c669101205643a2401f82ae076400282fb000e000424085590a3e154427680b7012a007c22d837b00ca1ccc31b812712d201a41b280470e610196240855109da0dec2a7894700ca195c54c866280cb02c4473403f80021f5c39c80630cb9007e0ab81d9024601b401e82fb000e058c00084810ab2147c2a884ed012a0014035801f0e861cbc31c83bd133e00fc3a0401f82ae12042a885251456090429a89bd14120764091806d007a08b417d800709da025422e802914fa153445b81cf01a21e1c0ee8181003d00a622e802b0902156428f84cb0a9e13743dc85bf0caa049c4b4839101b6038404182a7015e02b40328029016a085c09b81e480d713b43df8a7d116e1e2c096880080c7049c01b404b871a0282019c2e10a990016002803303920c3a019c033000a018c09d806b1496006c025811701d61ab2035c063000a05ec4e480a701be258c07880f880c7001401981c9002e012c0008063074a057c56c82c503b2090404a84810aa213b418286a500721b5a031c0170da21afc35686e1128602042a8850f09da0dec04a81d902ba258c03180ed0341012e35786e50e121b544a183a50aa22b64276805a806711cc0bb81f903e607d410f804a800b237c0ab82fb00e6076404a825f078e048c036803d045a00141ff8061013d00160e7800105a211f42a7894700661544276809d000a01ac06881d702a501ae3c086590fce1eec39a82c10f9100160e782d108fa15442768393000a07740a88651140a01ac3e7400585a211f42ac84cb0a9e140c26e85510a6a143427680d10cc61cfc3e287d10f0a02c401b825305ca09d406e831d024a08941b88139000a039c0f1409d8aa213b4000809d015203440eb80670f1502a63f987bf00d61f3204fc24f06150276438881500d620ea03ec38d150500ce168847900fa00cc210805703d100c6299803104c501ee48082271259015623981f902ee07d405d895b01f1009e47588bd1202009c4554035873a034a009c03504a20274054829b006a032c094823f050609aa000c0010026006455a81ad02be076404a805502d2026c074815b0dae090414f8a41067618ba02ac00102be076404a81ad156a0f940b4809b01d2056c120805500f60f9400c877108fe1544276830500721cda03dc62b06761b4a02ac00102be076404d816902b609040748095035a2ad400c80f705a20c3c23f855109da0c1435280398daa047c36d40018072027c009800100f60444009800100f6006401c81c905620cec06a829f02360f8c3898157039e07645548844800300e404f801900720724009807b02060f1c14f807d022e005c0ab81d908fe02542a8854f0ab213b429a84dd0a06132c0a8837b0e76197c3f780b101b603740588225024a04844bb81e308920c6c18e82ad000201520a8c29f0cde1f044ce81cf1005045e34487e3102e25142a8870b09da055c4ee8a048207045c0ab8092814306d4106407b80720f941f3801900f61d8c48384f50d0a07243ef833b023e21aa03dc3e70072004c00c810306a2055c0e4811703b20254050863d00f610943a240a187ce028422e847f0aa213b40a8837b0fc2047c3f34151814220540a2c11f1035045e23881ef03b5040e1f3801909ea024c356803903920f9c050870901d7047c387409388e208840f781db1386045a039c15703b20d640f58a2301120c1c0948251006a01b60b88102807300e400c801300e61d740368643067a035400a809902ae01ec0b181d9012a048c4e98161133e1d2c1b28367008e1d52039c01907ce00e41f2876300da024c31e8759002600540938157000e07641b5807b012a048c4e98161070e1d14395894505c20ffc039403f86ca00fa01cc03900db0d4400a4039802600e403680eb0222255c2a8855909da147c0a8814482cb03f40cd415187c6004c08880eb067a00540038157056207644cf809506ca22dc0238844828b004c0368039022203ac4ab85590a3e132c2a884ed067a006400a8007052a0542036c3e507ce00e434282011286153c2818851028a204c56788390ab2147c265855109da00540368007012a05620a2c03907ce0f9410089430aa213b41f383e50402006400a830d000e055c41c87df091e07620a1c175067e109c194403988ba004c0a28099028600540ab81d902c60254091847f0aa2156427684cb0a3e00e40b081650cbe0dec3374165824e0e3c06d83650162011c3e088b71005058623881ef03e1054634487e302b222dc186883c807300e43ec8a7308a5051622e83e7002a055c00380b908fe15442ac84ed0996147c0a2815103b202540ac86590bd219a20acc127071e036c1b280b1008e1eec0a9c8b70ff905463e98809029b27741bd4145802a04f60ab847103de07640b1812303e1024e31e809306760cf439a8759011f0d64047412f8d0e2b2c346412d8756093c17a8150823f1014242409f840a04b404f40f782be076407b83a502de05c40f840e982a60a4c074813c823b21d41f1887c823721b443388750227103c2424111862e1a22083c27511c1040e0c981448113022406540f782c2) (ReplayFast.packedGroup 6 0x9e038815700aa001c00280110042000422e847b0a9e251c2a884ed004e00a401d8067007210e40dc803f01c60af4205403f83b207dc04a88b7108d00ee4368865008a21c201cc7ab0f4601143d740298fde00a43f4402782ae01541888479004e00de251836e804f000422e847b0ab2147c01380370d0e21b442982870f3500de000845d08f6156c27085590a3e132c2ab84b10a52019c32785b90f561e8c2dd879503760e7c4ee8036804f19743f78783050e1f5a010c027005e004401380208067260400a4027838a000422e801108f6156428f855109da01c40ab8439000e237c01381d9039e025445b8001106620ec0348792804f19743eb87f3039e049c50187cc8023004422e80050002009c23d855109da01c455a815f002a07640fb80950066047c01c88b70df100ce36b88b70de9009e0f6801180220154013870702261c3a013c0170023001400089430aae12c40088055004e046c08f886b08062944035827300660afc13a8859099e2102013c15700aa00440e283a707f2068c0bc8059031e07144a1854f128e154429a84f30002009c03080338f42044c3cc4027804e100421d82bd0522244c48280f31269009e52e83ed074621aa008c0050066000402a845d0692181c03383a11286154429a8311004e004401d87a9023e1e9201dc9430aae12c4294845d02261ecc015840302aa10a41e88135046e1192008c47b0c0e00441a44033813200cc36880170067015404c89430a9e251c2a8853500661f7c22387e6806f049c06d80e107220e3c0578083054e00ec1ea83d103c202141154033800201544a1845d0c0e0d2400885510a6a009c1d0854f128e155c25880130fd6047c3f64013888e1e1414487f68023154429a8557038a0e9c1fc818f02f208cc4cc82311226062c49a40058132004400987390c821d244a2855109da00140af8033006e1ce2002c01300221d2404c87390c8225142a884ed000a1dac08680010eca29f439680470002055c21c81b9038a1dcc21a84070eed004e008803f0dca00fc0098001000a0434008847b0aa213b404c80810da900fe0388012806f016c1a94029808a1fca009c0110026008600b87088027026400880050002043423d854f128e004c010881d104601144134021813200440028001021a11ec01482b30aa1004e0148001021a11ec2ac84cb0aa2055c0e283a711be05e40c489130086008447381df006e19b440681d9024e004a01bc2e10162152c347839f0d0d00a6000810d08f615642658557096214a42a8852502ae1f842e7865d0f7e1fa41cf81d9012a00fc46f87ef037612242f9802b006e099420483d080430314055820e802300840008005021a11ec2a884ed002200a402480478066006c02340498002043423d855109da1a8c53e8033008f057c356403383b2028c3534029805200840008005021a11ec2a885350022055c03880330092009c0c78767070a1d8a019c10d008e11ec0198550808f043423d85570a5215440238744806713b40a6402980020044002802100520bfc0008011000a008401486a70002004400280210052043423d855109da018c000810d08f615443568a7d0d4500a60868157038a0e9c0bc89051226245c09981a502da1354256814b0292092c1a44021800a004404c873707460004086847b0aae12c42a8853500421cec352807100d61cd439282890691008639b83a3021a00a401086a480531c94352872f0c6e000423d85510a6a237c0e283a700e21ccc0c78735122e049c22683f106920924063824c804f181c1d08349028e09040324011800202644a185510a4a14d42ab84b1004e001401480110066057c4a1855109da0dac0ec80950136056c1208304806701440198817102601ac37040339286154429a845d0002181c1d08349028e090401940519286155c294855108ba00040238145102d011e29a860707420d2453e824b0f1a1e240aa8403143e04d41e88237031900463e087bd0746055400886cb031e06e40ab89af033a1dfc1fe828914561eea014c005004e026401481ed0132009c00280511286156428f84cb0aa213b4370815711be076404a804680a311740008349048202fc00089430aa229f42a789470a6a1e242238790805300a40f687ba8053117400086070692005c01480210efd00a612181470b8607640648095005100ce0328016804f250c2ab84b10aa214d4292809900020014013803300f60b844a1855109da0144040c15f029901464a185510a6a1174000808100a21a1430383a1069229f4122824b0a96090432681cd0396003c00d40818002112c0e681cb01021a240aa80110c52063c0dc815714362b5c10940818746250c2a8853508ba00043038349137a29f4122824b0482005c007c14700ca05242ba800e80f7196c32f83a302aa0044310818f0372055c4d7819d0c920ff41448a2b0cb100ce03d81ed12861544276800100660dec04a81d902ae18a203dc65b1286153c4a385510a6a01ce223866280c7016c03940278162000403188e70186031405580c1021e01ec0138187122d018e03188d680e70fd41c140718526059a037c241155d00de058803701ba048409289a480db0e8c208816a80d70554038801080d30cdc037403b8076268a032c049041204aa031c0b703a9015627a801f000a024c02a8952803f))) (q (q (ReplayFast.packedGroup 6 0x81c17680110026063c002888110f621cc3bc888508be06aa002c027040e000c0088013031e0004176800b0072220c43f861b10ee185c3be83a30b6e06fc23385370a6a148426f85270a8217cc03683d107a610a4215802b045e0a9409981bd0292133427389f509c600740e680048017009c10380030022004c0c9818f00020bb400f802107c2117c0ab81d90002001c0b1809b001a1dd41e085bd0a6a088c005400d87c20e7c22f821b008a16f41f985670fe20af42928341001a1eb2010c76f10f2118c0d5401f90de21a43b483a31596151411c401382ae076403e821303820592008c0010e3e011c000872300021c541cf83e10e361acc56585670ad6149429a84b11456006c14486c6801302f42cc8119041d000e019805902ae00040138207040a076401080951392073c025818f002609dc1ae8191031e000c1ed817f030610e41388009019a03bc1078215002220b435087f91106010c3da884f065e041a008c01f005a00ec00885bd080a1de4414884d0f620adc16040118eea1fc441280571091000e19f839b0006004200fc68b0fca1da443b8819107e008c02940138002128c0698381005e0dbc481893911ca010c01f802d006e0ec41d9805b1262007c1428305126e13b404b820b002500de0168857009e1a2c0938036806701640ab847103de00cc0ec405b8d321a744a7864480b3009c012817d00b604fc03e4033804e0814052809b006600f2012c1d9002a09dc02f83db00b20094213839680bf05d40a0807c80af0dcc029404f8ed2086c43b403f807e1a7201dc699007616f43454043905a1a84058877c80771a6434e84050d41009e02b835d004e106404689e6804f015c02f81d303aa061427b8961007611dc11d853312c603f402784f703a6017c29d814702be015c4b0800100860bb40a783ef082e00ec18c892500721e741658017004e21ba024c0cd04d500ee0e9815f0632015c4b0805f03aa14ec01d84f7030a0c341788325064211541b281050b3203b4000841705da249401c84950ace1434024879d0dee0d141a1827505c61fc2021c0430c8a086c350405f89ee07fc0ba805b87b6016603c80d90365015e27b801480a31b4445b86ee809f0b3414c4049859a093c135404780021c32021c69d0d2606dc345403980720d6a01fc779016220a201dc0bd0a72083a01cc11d07ca0f9c4354037810e1422019c091022a11c40a18312805f09f41db846b06ce20b2014c9331222062c48140278ed22064160883e804720fc1b98818804301fc027401f8f8602c439e40138d0202c43af4011804a0e5a007c3e1073e120a000c4f50001001610c80b303cd0006002800f0002190419a833b067a1d2439c875b06b20d1c047837504821dac46d87648003004400780050132197419b867d0d361174000847d0a9e251c31688df0d2e011402a868e802311740078001000a0cec04c847d0a9e251c19e87d70daa237c02a8028801f003c00880130c7a01c430e40138022003c04c86370002191c22b83a1072611f44a88241048e15440a386350a6a019430e4011800a0cec0078099002201c435240118002003c00280d70e7e265c22b86a511be00ba007c011001e1174000847d0a9e251c009801f0c662974200840f157a18aa00fc00f00221174000847d0aa2149400f80010c520e841a0801b0c3d007e007809900221882009c00f01320c3c0024011800a117419d800108fa153c4a385510a6a026400786db088e0154369400f80e2004c008845d000211f42a78947000a026446f801f001e04bc344400f88ba11f42a88535074226f41c98951048e0904015824505fa152c0e681cb001d007e33180570cbd004e008845d000211f42a789470aa214d423c8005013201c405c83a107262544120814700ca06a4123801f00e6196a008c07108ba0004002801106ba0cec23e854f128e026420c80130fc6015c3f34013800211741c9824108fa154429a83a112a2051c0328005067600441ae854f128e155c25880990832007c00987ed148a2972008c00501320cf419d800108fa153c4a385510a6a007c3ea84470fb90036006810b011500160088005004201543b5802308b21dcc00084810aae12c42a885250eca17cc244814704822abc39c80670e5a1abc0e38438804300440028021004701c43574021802200143b286af038a0044002800100aa055c46f876b08721d6c22c872d04f2236c0378738800b0044002800100aa0084013803302be008c2a884ed130207dc0ec80950d4a22dc35440338022009c00b86ac804f009c002802100aa00440ab80710002008c3b8855109da26040fb81d9012a00bc45b87550ea607743ab402f8e761cd40ee873e804f008446f8011002e00bc3564021802a008404c801100aa0014000847900e2055c01b830d03b2025424085510aae13b429a84b1004e22dc18087510ea61c9c2218278804f1cec02f87370e6a1c9415783488043005404c801100aa00040ab8071038a0fe40d184390046153c4a3855109da1dc40e781d9012a03f41078215004222dc3a8875304f21c9a010c7330e6e1cfc1e2873080230044010800108ba11ec2a789470aa213b4002802700aa00cc01c815f002a00a401d81d903ee025445b884b008a210a01dc00108ba11ec2a884ed007d00e6000845d08f6153c4a380170075) (ReplayFast.packedGroup 4 0x261658008801f11bc24f84868013002438f400d8fca1e7c40c868b10de21a441f8275140a0e8c27f84f90a5e142c1f88a7105ad002636c87150d8e003c386400180020bec0014001801203ec0004009800e0c6402a80090006001c27a830f08ea074c4b182f901ca0104077821d0a66012400a400b83a6053c00281fb02e60b0a004c00706320154001800703a6053c30780950032005c1f780090aa213b40284009944e28bc435400783f2000e0088001001a000c1d3817902ae0fe40e281a303b2002c01382050012081c46f81cf000e00f407e822d0b32083c03b810505a60c84069802f005224ea008c003002a12841ae834d001a00441df842f05760e52008c003002a009c16a8202801b009c1028003040e00040068157038a01741fc88df0016073c00381d90346048c08081f101a60e0401788ff04522452006c00300be00541a684a1001a1054209842f086201f4098813f0312065c4b88105009a0652006c05f07b5001603a81970719000e0028027040e000400188850ef22204176887b14ba0e8c2b385350e3e2afc00940038002009c103800302be07f4038800505da1c8c0008715001a117c24b85670a6a1c6c363838514ee063c13a821301ea1bda006c21b0d65002e0c98012800b000c0af825f0049000e0018001004e)) (q (ReplayFast.packedGroup 2 0xee40044001800603ec17d80050002006c3864005800e13dc0028009804e003c00a4005800e075404d81d302be053c27a84f70632009c004847500620054002800b043a0122004c007004e000427b81d302be075404d8095029e13d418c808d12c600541f78005001603fc0068009043a042406484a10069) (ReplayFast.packedGroup 0 0x1019e000a000c001040e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16673 : (runProg 6 (evenMask 217) (s16673,get4 s16673 0) p16673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h90 h93 h96 h99 h100 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s16673 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5792 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u84 Z1429 84),Z2825,Z4682⟩,⟨⟨(R u7 Z340 7),(R Z5869 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1920 u69 69) u117 117),(R (R (R Z3097 u28 28) u58 58) u64 64),Z4887⟩,⟨⟨(R u78 Z689 78),(R (R Z7484 u108 108) u116 116),(R u78 Z689 78),(R u78 Z689 78)⟩,(R (R Z2159 u46 46) u58 58),Z3713,(R Z5295 u22 22)⟩,⟨(R u84 Z1002 84),(R Z2448 u127 127),Z4031,Z5711⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5810 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1604 u96 96) u127 127),(R (R Z2877 u117 117) u127 127),(R Z4774 u22 22)⟩,⟨⟨(R u78 Z479 78),(R (R Z6844 u28 28) u108 108),(R u78 Z479 78),(R u78 Z479 78)⟩,Z1976,(R u126 Z3304 126),(R Z4903 u127 127)⟩,⟨⟨(R u32 Z764 32),(R (R Z7763 u28 28) u108 108),(R u32 Z764 32),(R u32 Z764 32)⟩,(R (R Z2237 u99 99) u108 108),Z3763,(R (R Z5311 u22 22) u127 127)⟩,⟨(R Z1127 u94 94),(R u57 Z2512 57),(R (R Z4251 u22 22) u127 127),(R Z5742 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5827 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1712,(R u57 Z2939 57),(R Z4809 u117 117)⟩,⟨⟨Z543,(R Z7198 u108 108),Z543,Z543⟩,(R u100 Z2057 100),Z3388,(R Z5263 u22 22)⟩,⟨(R u65 Z849 65),(R (R Z2316 u46 46) u61 61),Z3827,Z5473⟩,⟨(R u84 Z1209 84),(R (R Z2610 u116 116) u122 122),Z4554,Z5758⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5851 u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1757,(R u57 Z3030 57),Z4866⟩,⟨⟨(R Z572 u28 28),(R Z7279 u108 108),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z2086 57),Z3619,(R Z5279 u22 22)⟩,⟨(R u84 Z906 84),(R u126 (R u78 Z2393 78) 126),Z3875,(R Z5493 u127 127)⟩,⟨Z1358,Z2667,Z4614,(R Z5775 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5796,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u90 Z1436 90),Z2831,Z4698⟩,⟨⟨(R u71 Z367 71),Z6739,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1925,(R (R (R Z3121 u108 108) u116 116) u122 122),Z4891⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z7595 u28 28) u116 116),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R (R Z2185 u108 108) u122 122),Z3722,(R (R Z5299 u22 22) u117 117)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2453 u127 127),(R Z4046 u127 127),Z5720⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5814,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 (R u30 Z1620 30) 32),(R (R Z2899 u54 54) u64 64),(R Z4778 u22 22)⟩,⟨⟨(R u90 Z486 90),(R Z6878 u108 108),(R u90 Z486 90),(R u90 Z486 90)⟩,(R u7 Z1987 7),Z3319,(R Z5214 u22 22)⟩,⟨⟨(R u32 Z778 32),(R Z7779 u99 99),(R u32 Z778 32),(R u32 Z778 32)⟩,(R Z2241 u99 99),Z3780,Z5457⟩,⟨(R u7 Z1141 7),(R u121 Z2542 121),Z4342,(R Z5746 u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5833 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,Z1731,(R u57 Z2947 57),Z4849⟩,⟨⟨Z547,(R Z7220 u99 99),Z547,Z547⟩,(R u100 Z2062 100),Z3433,(R (R Z5267 u22 22) u127 127)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z2342 u125 125),Z3833,(R Z5477 u117 117)⟩,⟨(R Z1232 u96 96),Z2620,Z4566,Z5762⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5855,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1788 u36 36),(R u57 Z3034 57),Z4870⟩,⟨⟨(R Z597 u108 108),(R Z7290 u116 116),(R Z597 u108 108),(R Z597 u108 108)⟩,(R u121 Z2115 121),Z3644,(R Z5283 u22 22)⟩,⟨(R u90 Z910 90),Z2404,Z3883,Z5497⟩,⟨(R Z1366 u28 28),(R (R Z2691 u20 20) u36 36),Z4631,(R Z5779 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5801 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2838,(R Z4706 u127 127)⟩,⟨⟨(R u65 Z422 65),Z6761,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1950 u46 46) u54 54),(R u126 Z3207 126),Z4895⟩,⟨⟨(R u71 Z739 71),(R Z7627 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2189,Z3738,(R (R Z5303 u22 22) u117 117)⟩,⟨(R u93 Z1051 93),(R (R Z2480 u46 46) u64 64),(R Z4221 u22 22),(R Z5724 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5818,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z1666 1),Z2908,(R Z4782 u22 22)⟩,⟨⟨Z503,(R Z7043 u28 28),Z503,Z503⟩,(R u71 Z2007 71),Z3335,(R Z5219 u22 22)⟩,⟨⟨(R Z809 u96 96),(R Z7812 u108 108),(R Z809 u96 96),(R Z809 u96 96)⟩,Z2248,Z3799,Z5465⟩,⟨(R u71 Z1169 71),Z2564,Z4514,Z5750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5838,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u100 Z1740 100),(R u121 Z2961 121),Z4856⟩,⟨⟨Z553,(R (R Z7250 u28 28) u99 99),Z553,Z553⟩,(R u100 Z2069 100),Z3495,(R Z5271 u22 22)⟩,⟨(R u84 Z894 84),(R u126 Z2377 126),Z3859,Z5481⟩,⟨(R u90 Z1328 90),Z2634,Z4578,(R Z5767 u127 127)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5859 u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),(R u121 Z3058 121),Z4874⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z7440 u108 108),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,(R u121 Z2123 121),Z3671,(R Z5287 u22 22)⟩,⟨(R u84 Z947 84),Z2412,(R Z3982 u22 22),(R Z5502 u127 127)⟩,⟨(R Z1388 u89 89),(R (R Z2744 u54 54) u61 61),Z4654,(R Z5784 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5805,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1559 32),(R (R Z2873 u117 117) u127 127),(R Z4730 u127 127)⟩,⟨⟨(R u90 Z469 90),(R Z6808 u28 28),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1972,(R (R Z3234 u61 61) u64 64),(R Z4899 u117 117)⟩,⟨⟨(R u71 Z748 71),(R (R Z7734 u28 28) u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2207,Z3758,(R (R Z5307 u22 22) u117 117)⟩,⟨Z1108,Z2504,(R Z4235 u22 22),Z5738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z1695 65),(R Z2925 u116 116),Z4804⟩,⟨⟨Z529,(R (R Z7133 u28 28) u108 108),Z529,Z529⟩,(R u71 Z2019 71),Z3352,(R Z5259 u22 22)⟩,⟨⟨(R u1 Z823 1),(R (R Z7849 u108 108) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2255,Z3806,(R Z5469 u117 117)⟩,⟨Z1182,(R (R Z2585 u54 54) u58 58),(R Z4537 u117 117),Z5754⟩⟩,⟨⟨⟨Z247,(R Z5842 u127 127),Z247,Z247⟩,(R u100 Z1750 100),(R u57 Z3020 57),Z4862⟩,⟨⟨Z564,(R Z7261 u108 108),Z564,Z564⟩,(R u100 Z2075 100),Z3545,(R Z5275 u22 22)⟩,⟨(R u84 Z902 84),(R u126 Z2386 126),Z3863,Z5488⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z2661 u116 116),Z4594,Z5771⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5864 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1893,Z3071,Z4883⟩,⟨⟨(R u78 Z679 78),(R Z7457 u108 108),(R u78 Z679 78),(R u78 Z679 78)⟩,Z2131,Z3707,(R (R Z5291 u22 22) u127 127)⟩,⟨Z969,Z2429,Z4014,Z5506⟩,⟨(R u90 (R u84 Z1422 84) 90),(R u126 Z2813 126),Z4666,(R Z5788 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5793,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1430,Z2826,Z4686⟩,⟨⟨(R u7 Z341 7),(R (R Z5871 u117 117) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1921 u69 69) u117 117),(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z4888 u127 127)⟩,⟨⟨(R u78 Z696 78),(R Z7561 u108 108),(R u78 Z696 78),(R u78 Z696 78)⟩,(R Z2160 u58 58),Z3716,(R Z5296 u22 22)⟩,⟨(R u84 Z1004 84),(R Z2450 u127 127),(R Z4034 u117 117),(R Z5713 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5811 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 (R u30 Z1608 30) 32),Z2878,(R Z4775 u22 22)⟩,⟨⟨(R u90 Z482 90),(R Z6852 u108 108),(R u90 Z482 90),(R u90 Z482 90)⟩,(R u7 Z1981 7),(R (R Z3315 u96 96) u127 127),(R Z5211 u22 22)⟩,⟨⟨(R u32 Z768 32),(R (R Z7766 u28 28) u116 116),(R u32 Z768 32),(R u32 Z768 32)⟩,(R Z2238 u108 108),Z3775,(R (R Z5312 u22 22) u127 127)⟩,⟨(R Z1128 u94 94),(R u57 Z2518 57),Z4330,(R Z5743 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5828 u117 117),Z141,Z141⟩,Z1718,(R u57 Z2940 57),Z4810⟩,⟨⟨Z544,Z7199,Z544,Z544⟩,Z2058,Z3412,(R (R Z5264 u22 22) u117 117)⟩,⟨(R u65 Z856 65),(R (R Z2318 u46 46) u61 61),Z3828,Z5474⟩,⟨(R u84 Z1215 84),(R Z2611 u122 122),Z4555,Z5759⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5852 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1763,(R u57 Z3031 57),(R Z4867 u127 127)⟩,⟨⟨Z575,Z7284,Z575,Z575⟩,(R u57 Z2089 57),Z3620,(R Z5280 u22 22)⟩,⟨(R u90 Z907 90),(R u126 (R u78 Z2394 78) 126),Z3880,Z5494⟩,⟨(R Z1362 u28 28),Z2668,(R Z4618 u127 127),Z5776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5797,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u84 Z1440 84),Z2832,Z4699⟩,⟨⟨(R u1 Z392 1),(R Z6744 u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1945 u46 46) u54 54),(R (R (R Z3123 u108 108) u116 116) u122 122),Z4892⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z7601 u108 108),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R (R Z2186 u108 108) u122 122),Z3733,(R Z5300 u22 22)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2454,(R Z4210 u22 22),(R Z5721 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5815 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2900 u54 54) u64 64),(R Z4779 u22 22)⟩,⟨⟨Z493,(R (R Z6879 u108 108) u116 116),Z493,Z493⟩,(R u7 Z1990 7),Z3323,(R Z5215 u22 22)⟩,⟨⟨(R u78 Z788 78),(R Z7791 u108 108),(R u78 Z788 78),(R u78 Z788 78)⟩,Z2243,Z3782,Z5458⟩,⟨(R u7 Z1148 7),(R u121 Z2547 121),Z4350,(R Z5747 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5834 u117 117) u127 127),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1732,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4852⟩,⟨⟨Z548,(R Z7223 u108 108),Z548,Z548⟩,Z2064,Z3437,(R Z5268 u22 22)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z2344 u125 125),Z3835,Z5478⟩,⟨(R u57 Z1250 57),Z2623,Z4570,Z5763⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5856 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),(R u121 Z3046 121),Z4871⟩,⟨⟨(R Z598 u108 108),(R (R Z7393 u108 108) u116 116),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u121 Z2117 121),Z3645,(R (R Z5284 u22 22) u127 127)⟩,⟨Z935,Z2407,Z3884,(R Z5499 u117 117)⟩,⟨Z1372,(R (R Z2740 u54 54) u61 61),(R Z4634 u117 117),Z5780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5802,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2857,(R Z4707 u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z6783 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1951,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z4896⟩,⟨⟨(R u71 Z740 71),(R (R Z7628 u108 108) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2194,Z3739,(R Z5304 u22 22)⟩,⟨(R u93 Z1054 93),Z2489,(R Z4222 u22 22),(R Z5728 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5819 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z1672 1),Z2912,(R (R Z4783 u22 22) u127 127)⟩,⟨⟨Z512,(R Z7049 u108 108),Z512,Z512⟩,(R u71 Z2012 71),Z3337,(R Z5220 u22 22)⟩,⟨⟨(R u1 Z814 1),(R (R Z7827 u99 99) u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2249,Z3801,Z5466⟩,⟨(R u71 Z1171 71),Z2576,Z4526,(R Z5751 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5839 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u100 Z1741 100),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4857⟩,⟨⟨Z555,(R (R Z7253 u28 28) u108 108),Z555,Z555⟩,Z2070,Z3498,(R Z5272 u22 22)⟩,⟨Z897,(R u126 Z2380 126),Z3860,Z5482⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2635,Z4582,Z5768⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5860,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1871,(R u121 Z3059 121),(R Z4875 u127 127)⟩,⟨⟨(R u78 Z632 78),(R Z7444 u28 28),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u121 Z2125 121),Z3672,(R (R Z5288 u22 22) u117 117)⟩,⟨(R u84 Z948 84),Z2413,Z3990,(R Z5503 u117 117)⟩,⟨(R Z1389 u89 89),(R Z2745 u61 61),Z4655,(R (R Z5785 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5806 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1560 32),(R Z2874 u117 117),(R Z4731 u127 127)⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R Z6814 u108 108),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,Z1973,(R (R Z3235 u61 61) u64 64),(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2212,Z3759,(R (R Z5308 u22 22) u117 117)⟩,⟨(R Z1123 u94 94),(R Z2505 u108 108),(R Z4246 u22 22),(R Z5739 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5824 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z1703 65),(R Z2927 u116 116),Z4806⟩,⟨⟨Z535,(R Z7141 u108 108),Z535,Z535⟩,(R u71 Z2023 71),Z3357,(R Z5260 u22 22)⟩,⟨⟨(R u1 Z828 1),(R Z7850 u108 108),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2258,Z3808,Z5470⟩,⟨(R u32 Z1191 32),(R (R Z2586 u54 54) u58 58),(R Z4539 u117 117),Z5755⟩⟩,⟨⟨⟨(R u78 Z288 78),Z5844,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u100 Z1752 100),(R u57 Z3021 57),Z4863⟩,⟨⟨(R Z569 u28 28),Z7262,(R Z569 u28 28),(R Z569 u28 28)⟩,Z2076,Z3559,(R (R Z5276 u22 22) u127 127)⟩,⟨(R u84 Z903 84),(R u126 Z2388 126),Z3864,(R Z5490 u117 117)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z2662 u99 99) u116 116),Z4602,Z5772⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z5866,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1898,(R (R Z3092 u58 58) u64 64),Z4884⟩,⟨⟨(R u78 Z680 78),(R (R Z7470 u99 99) u108 108),(R u78 Z680 78),(R u78 Z680 78)⟩,Z2136,Z3708,(R Z5292 u22 22)⟩,⟨(R u84 Z997 84),Z2431,Z4022,(R Z5507 u127 127)⟩,⟨(R u90 Z1423 90),(R u126 Z2815 126),(R Z4670 u127 127),Z5789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5794,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 (R u84 Z1434 84) 90),Z2827,(R Z4690 u127 127)⟩,⟨⟨(R u7 Z344 7),(R Z5872 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1922 u69 69) u117 117),(R (R Z3119 u116 116) u122 122),Z4889⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z7562 u108 108) u116 116),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,(R (R Z2162 u46 46) u58 58),Z3718,(R (R Z5297 u22 22) u127 127)⟩,⟨(R u84 Z1010 84),(R Z2451 u127 127),Z4038,(R Z5716 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5812 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 (R u30 Z1609 30) 32),Z2884,(R Z4776 u22 22)⟩,⟨⟨(R u90 (R u78 Z483 78) 90),Z6853,(R u90 (R u78 Z483 78) 90),(R u90 (R u78 Z483 78) 90)⟩,(R u7 Z1984 7),Z3317,(R Z5212 u22 22)⟩,⟨⟨(R u32 Z775 32),(R (R Z7768 u28 28) u116 116),(R u32 Z775 32),(R u32 Z775 32)⟩,(R (R Z2239 u99 99) u108 108),Z3776,Z5454⟩,⟨(R u7 Z1135 7),(R u121 Z2535 121),Z4334,Z5744⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5829,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1720,(R u57 Z2941 57),Z4811⟩,⟨⟨Z545,(R Z7211 u108 108),Z545,Z545⟩,Z2059,Z3413,(R Z5265 u22 22)⟩,⟨(R Z859 u89 89),(R (R Z2319 u46 46) u61 61),Z3829,Z5475⟩,⟨(R u84 Z1221 84),(R (R Z2612 u116 116) u122 122),Z4558,(R Z5760 u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5853 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1782,(R u57 Z3032 57),Z4868⟩,⟨⟨Z578,(R Z7287 u108 108),Z578,Z578⟩,(R u57 Z2095 57),Z3635,(R (R Z5281 u22 22) u117 117)⟩,⟨(R u90 Z908 90),Z2401,Z3881,(R Z5495 u117 117)⟩,⟨(R Z1363 u28 28),Z2671,Z4622,Z5777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5798 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2834,Z4702⟩,⟨⟨(R u1 Z395 1),(R Z6754 u28 28),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1948 u46 46) u54 54),(R u126 Z3201 126),(R Z4893 u127 127)⟩,⟨⟨(R u7 Z723 7),Z7602,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2187 u122 122),Z3735,(R Z5301 u22 22)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z2475 u46 46) u64 64),(R Z4214 u22 22),Z5722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5816 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1659,(R (R Z2904 u54 54) u64 64),(R (R Z4780 u22 22) u117 117)⟩,⟨⟨Z496,(R Z6928 u108 108),Z496,Z496⟩,(R u7 Z1995 7),Z3325,(R Z5216 u22 22)⟩,⟨⟨(R u78 Z797 78),(R (R Z7792 u108 108) u116 116),(R u78 Z797 78),(R u78 Z797 78)⟩,Z2245,Z3787,(R Z5460 u117 117)⟩,⟨(R u71 Z1165 71),(R u121 Z2548 121),Z4362,(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5835,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R Z1734 u36 36),(R u121 Z2955 121),Z4854⟩,⟨⟨Z550,Z7224,Z550,Z550⟩,(R u100 Z2067 100),Z3488,(R Z5269 u22 22)⟩,⟨(R u84 Z891 84),(R Z2345 u125 125),Z3854,Z5479⟩,⟨(R u57 Z1251 57),Z2629,Z4571,(R Z5764 u117 117)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5857 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u100 (R Z1867 u99 99) 100) u116 116),(R u121 Z3047 121),(R Z4872 u117 117)⟩,⟨⟨Z599,(R Z7413 u28 28),Z599,Z599⟩,(R u121 Z2119 121),Z3649,(R Z5285 u22 22)⟩,⟨(R Z938 u20 20),Z2409,Z3885,Z5500⟩,⟨Z1373,(R (R Z2741 u54 54) u61 61),Z4638,(R Z5782 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5803 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1553,Z2858,Z4722⟩,⟨⟨Z440,(R Z6789 u108 108),Z440,Z440⟩,Z1960,(R (R Z3232 u61 61) u64 64),(R Z4897 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z7727 u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2196,Z3750,(R Z5305 u22 22)⟩,⟨(R u93 Z1060 93),(R Z2501 u108 108),(R Z4223 u22 22),(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z1692 65),Z2913,Z4802⟩,⟨⟨Z515,(R Z7078 u108 108),Z515,Z515⟩,(R u71 Z2013 71),Z3341,(R (R Z5221 u22 22) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z7828 u99 99) u108 108) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2252,Z3803,Z5467⟩,⟨(R u71 Z1172 71),(R (R Z2581 u54 54) u58 58),Z4534,(R Z5752 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5840,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1743,Z3018,Z4859⟩,⟨⟨Z557,(R Z7254 u28 28),Z557,Z557⟩,(R u100 Z2073 100),Z3500,(R (R Z5273 u22 22) u117 117)⟩,⟨(R u90 Z899 90),(R u126 Z2382 126),Z3861,Z5485⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2637,(R Z4586 u127 127),Z5769⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5861 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1879,(R u121 Z3060 121),Z4876⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z7446 u28 28) u99 99),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,(R u121 Z2126 121),Z3675,(R Z5289 u22 22)⟩,⟨(R u84 Z950 84),Z2425,Z4005,(R Z5504 u117 117)⟩,⟨(R Z1391 u89 89),(R u126 Z2809 126),(R Z4658 u117 117),Z5786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5807 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1590 93),(R (R Z2875 u117 117) u127 127),(R Z4769 u22 22)⟩,⟨⟨(R u90 Z476 90),Z6815,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1974,(R u126 Z3301 126),Z4901⟩,⟨⟨(R u71 Z751 71),(R (R Z7751 u28 28) u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2213,Z3760,(R (R (R Z5309 u22 22) u117 117) u127 127)⟩,⟨(R Z1124 u94 94),(R Z2506 u108 108),(R (R Z4249 u22 22) u127 127),Z5740⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z1704 65),(R Z2929 u116 116),Z4807⟩,⟨⟨Z540,(R (R Z7168 u108 108) u116 116),Z540,Z540⟩,Z2030,Z3382,(R Z5261 u22 22)⟩,⟨⟨(R u65 Z840 65),(R (R Z7851 u108 108) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2261,Z3823,Z5471⟩,⟨(R u32 Z1202 32),(R (R Z2607 u116 116) u122 122),(R Z4550 u127 127),Z5756⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5846 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u100 Z1753 100),(R u57 Z3022 57),(R Z4864 u117 117)⟩,⟨⟨(R Z570 u28 28),(R (R Z7274 u99 99) u108 108),(R Z570 u28 28),(R Z570 u28 28)⟩,Z2080,Z3572,(R Z5277 u22 22)⟩,⟨(R u90 (R u84 Z904 84) 90),(R u126 (R u78 Z2390 78) 126),Z3866,Z5491⟩,⟨Z1341,(R (R Z2663 u99 99) u116 116),Z4603,(R Z5773 u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5867 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1899,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4885 u117 117)⟩,⟨⟨(R u78 Z683 78),(R Z7475 u108 108),(R u78 Z683 78),(R u78 Z683 78)⟩,Z2138,Z3710,(R Z5293 u22 22)⟩,⟨(R u84 Z998 84),Z2432,Z4026,(R Z5508 u127 127)⟩,⟨(R u90 Z1424 90),(R u126 Z2816 126),Z4674,Z5790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5795 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u90 (R u84 Z1435 84) 90),Z2830,(R Z4695 u117 117)⟩,⟨⟨(R u71 Z362 71),(R Z6738 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1923 u69 69) u117 117),(R (R Z3120 u108 108) u122 122),(R Z4890 u117 117)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z7594 u28 28),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R (R Z2183 u108 108) u122 122),Z3719,(R Z5298 u22 22)⟩,⟨(R u84 Z1013 84),(R Z2452 u127 127),Z4042,Z5717⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5813 u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1614 32),Z2888,(R Z4777 u22 22)⟩,⟨⟨(R u90 (R u78 Z485 78) 90),(R Z6866 u99 99),(R u90 (R u78 Z485 78) 90),(R u90 (R u78 Z485 78) 90)⟩,(R u7 Z1986 7),Z3318,(R Z5213 u22 22)⟩,⟨⟨(R u32 Z777 32),(R (R Z7778 u99 99) u108 108),(R u32 Z777 32),(R u32 Z777 32)⟩,(R (R Z2240 u99 99) u108 108),Z3778,Z5456⟩,⟨(R u7 Z1139 7),(R u121 Z2541 121),Z4338,Z5745⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5832 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1729,(R u57 Z2945 57),(R Z4812 u127 127)⟩,⟨⟨Z546,(R Z7217 u28 28),Z546,Z546⟩,(R u100 Z2061 100),Z3425,(R Z5266 u22 22)⟩,⟨Z864,(R (R Z2320 u46 46) u61 61),Z3830,Z5476⟩,⟨(R u84 Z1227 84),Z2613,Z4562,Z5761⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5854,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1787 u36 36),(R u57 Z3033 57),Z4869⟩,⟨⟨(R Z596 u108 108),(R (R Z7288 u108 108) u116 116),(R Z596 u108 108),(R Z596 u108 108)⟩,(R u121 Z2112 121),Z3642,(R Z5282 u22 22)⟩,⟨Z909,Z2402,Z3882,Z5496⟩,⟨(R Z1364 u28 28),Z2677,Z4630,(R Z5778 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5800,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2836,Z4703⟩,⟨⟨(R u65 Z415 65),(R Z6760 u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1949 u46 46) u54 54),(R u126 Z3202 126),(R Z4894 u117 117)⟩,⟨⟨(R u71 Z736 71),(R Z7615 u99 99),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z2188 u108 108) u122 122),Z3737,(R (R Z5302 u22 22) u127 127)⟩,⟨Z1023,(R (R Z2477 u46 46) u64 64),(R Z4218 u22 22),Z5723⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5817,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z1663 1),Z2907,(R Z4781 u22 22)⟩,⟨⟨Z499,(R Z7005 u108 108),Z499,Z499⟩,(R u7 Z1996 7),Z3326,(R (R Z5218 u22 22) u117 117)⟩,⟨⟨(R u78 Z799 78),(R Z7793 u108 108),(R u78 Z799 78),(R u78 Z799 78)⟩,Z2246,Z3789,Z5464⟩,⟨(R u71 Z1167 71),(R Z2556 u117 117),(R Z4366 u127 127),(R (R Z5749 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5837 u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u100 Z1739 100),(R u121 Z2956 121),(R Z4855 u117 117)⟩,⟨⟨Z551,(R Z7248 u28 28),Z551,Z551⟩,(R u100 Z2068 100),Z3489,(R Z5270 u22 22)⟩,⟨(R u90 (R u84 Z892 84) 90),(R Z2346 u125 125),Z3858,(R Z5480 u127 127)⟩,⟨(R (R Z1256 u26 26) u29 29),Z2632,(R Z4575 u117 117),Z5765⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5858 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R u121 Z3048 121),Z4873⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z7419 u108 108),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,(R u121 Z2121 121),Z3665,(R Z5286 u22 22)⟩,⟨(R Z940 u20 20),Z2411,Z3895,Z5501⟩,⟨Z1374,(R (R Z2743 u54 54) u61 61),Z4650,(R Z5783 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5804,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1558 32),(R (R Z2872 u117 117) u127 127),(R Z4729 u127 127)⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z6790,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,Z1971,(R (R Z3233 u61 61) u64 64),(R Z4898 u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R Z7728 u108 108) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2198,Z3756,(R (R Z5306 u22 22) u127 127)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2502 u108 108),(R Z4226 u22 22),(R Z5737 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5822 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z1694 65),Z2914,Z4803⟩,⟨⟨Z523,(R Z7103 u108 108),Z523,Z523⟩,(R u71 Z2018 71),Z3351,(R Z5258 u22 22)⟩,⟨⟨(R u1 Z819 1),(R Z7837 u108 108),(R u1 Z819 1),(R u1 Z819 1)⟩,Z2254,Z3805,Z5468⟩,⟨(R u71 Z1175 71),(R (R Z2582 u54 54) u58 58),Z4535,Z5753⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5841,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u100 Z1749 100),(R u57 Z3019 57),Z4861⟩,⟨⟨Z561,(R (R Z7255 u28 28) u116 116),Z561,Z561⟩,(R u100 Z2074 100),Z3505,(R Z5274 u22 22)⟩,⟨(R u90 (R u84 Z901 84) 90),(R u126 (R u78 Z2384 78) 126),Z3862,(R Z5487 u127 127)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z2660 u99 99) u116 116),Z4590,(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5862 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1888,(R Z3069 u127 127),(R Z4882 u127 127)⟩,⟨⟨(R u93 Z637 93),(R (R Z7449 u28 28) u108 108),(R u93 Z637 93),(R u93 Z637 93)⟩,(R u121 Z2128 121),Z3677,(R Z5290 u22 22)⟩,⟨(R u84 Z952 84),Z2428,Z4010,(R (R Z5505 u117 117) u127 127)⟩,⟨(R Z1393 u89 89),(R u126 Z2812 126),Z4662,(R Z5787 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5808,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1591 93),(R Z2876 u127 127),(R Z4773 u22 22)⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R Z6839 u28 28),(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,Z1975,(R u126 Z3302 126),(R Z4902 u127 127)⟩,⟨⟨Z758,(R (R (R Z7752 u28 28) u99 99) u116 116),Z758,Z758⟩,(R (R Z2236 u99 99) u108 108),Z3762,(R Z5310 u22 22)⟩,⟨(R Z1126 u94 94),(R u57 Z2509 57),(R (R Z4250 u22 22) u127 127),Z5741⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1706 u99 99),(R Z2930 u116 116),Z4808⟩,⟨⟨Z541,(R Z7192 u28 28),Z541,Z541⟩,Z2044,Z3385,(R Z5262 u22 22)⟩,⟨(R u65 Z843 65),Z2295,Z3826,(R Z5472 u127 127)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z2608 u116 116) u122 122),Z4553,(R Z5757 u117 117)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R (R Z5849 u117 117) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u100 Z1754 100),(R u57 Z3029 57),Z4865⟩,⟨⟨(R Z571 u28 28),(R Z7275 u99 99),(R Z571 u28 28),(R Z571 u28 28)⟩,Z2083,Z3575,(R Z5278 u22 22)⟩,⟨(R u90 (R u84 Z905 84) 90),(R u126 Z2391 126),Z3868,Z5492⟩,⟨Z1355,(R (R Z2664 u99 99) u116 116),Z4610,Z5774⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5868 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1902,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4886⟩,⟨⟨(R u78 Z685 78),(R Z7483 u108 108),(R u78 Z685 78),(R u78 Z685 78)⟩,(R (R Z2157 u46 46) u58 58),Z3712,(R (R Z5294 u22 22) u117 117)⟩,⟨(R u84 Z1001 84),Z2440,Z4030,Z5708⟩,⟨(R u84 Z1428 84),(R u126 Z2818 126),Z4675,Z5791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16673 ok16673)
