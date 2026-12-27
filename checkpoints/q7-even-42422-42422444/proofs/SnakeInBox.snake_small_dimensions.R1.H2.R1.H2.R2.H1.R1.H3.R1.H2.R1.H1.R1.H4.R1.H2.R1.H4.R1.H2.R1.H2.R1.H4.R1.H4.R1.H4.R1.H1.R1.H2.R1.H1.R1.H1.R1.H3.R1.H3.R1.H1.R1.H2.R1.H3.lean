import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s25860 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080963975456096310) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 7896026217641687826484) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132676) (lf 7453367386077380771848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 111830139851395718072385586)) (node (node (lf 42334217805837) (lf 16644104312) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 7896125297933001785398) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 7674737328758622568468) (lf 119311441649815) (lf 119311441649815)) (lf 3326231)) (node (node (lf 117110136283283) (lf 6641602571436743295004) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 117660629778496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 8191291208715307974694) (lf 14832803997) (lf 14832803997)) (lf 3277151)) (node (node (lf 1279055281468375052) (lf 7527082324569524437036) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 14161600707) (lf 15435907174) (lf 14161600707) (lf 14161600707)) (lf 7584161895) (lf 774704907143184412))) (node (node (node (lf 1138823) (lf 1080969473014235200) (lf 1138823) (lf 1138823)) (node (lf 15637815433) (lf 7896071253637961613364) (lf 15637815433) (lf 15637815433)) (node (lf 6510223437) (lf 8560289124092278980616) (lf 6510223437) (lf 6510223437)) (lf 7986798647)) (node (node (lf 385055) (lf 8264952076524132401176) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 8855401025763917086774) (lf 11879686289) (lf 11879686289)) (node (lf 6510288983) (lf 7969759134248457289750) (lf 6510288983) (lf 6510288983)) (lf 3162411)) (node (node (lf 47830433718291) (lf 8486313007608072929308) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638576050203) (lf 8855401037858544992332) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305049) (lf 8560181067388035842110) (lf 15101305049) (lf 15101305049)) (lf 3309935)) (node (node (lf 12953297041) (lf 9150404810258172526636) (lf 12953297041) (lf 12953297041)) (node (lf 98531217821735768159698950) (lf 1071961172771455038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 109412288176133265261609002) (lf 810742500255236140))) (node (node (node (lf 10000343173) (lf 1080980467862077524) (lf 10000343173) (lf 10000343173)) (node (lf 837765199746654346) (lf 8486457135990288580660) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916739) (lf 6272568601973985820684) (lf 14295916739) (lf 14295916739)) (lf 136905708339416)) (node (node (lf 5436219409) (lf 7822284261949826400280) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 864793390150582330) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 8191291199919214952470) (lf 123709622509781) (lf 123709622509781)) (lf 3359035)) (node (node (lf 963870386017198214) (lf 8486340029205837201436) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575917) (lf 8855401042256591503444) (lf 4362575917) (lf 4362575917)) (node (lf 15906414757) (lf 8781560015069509140550) (lf 15906414757) (lf 15906414757)) (lf 3506553)) (node (node (lf 11208532131) (lf 8855301941074556616748) (lf 11208532131) (lf 11208532131)) (node (lf 5973352517) (lf 7231790284410349322248) (lf 5973352517) (lf 5973352517)) (lf 110620845065368920025317422) (lf 819754097556504628))) (node (node (node (lf 1630343) (lf 123154631311456) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 12080463924) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 7969876222341210996748) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178761)) (node (node (lf 14161191059) (lf 8265105198911463276568) (lf 14161191059) (lf 14161191059)) (node (lf 12148048020) (lf 918839884214009920) (lf 12148048020) (lf 12148048020)) (node (lf 14967087259) (lf 7674737337554715590692) (lf 14967087259) (lf 14967087259)) (lf 3490121)) (node (node (lf 119307280490633) (lf 9150539909450900865052) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935550638) (lf 9150593984532266614870) (lf 105565935550638) (lf 105565935550638)) (lf 128108608413863) (lf 819738704125280280)) (node (node (lf 12148056227) (lf 8855446056262632734764) (lf 12148056227) (lf 12148056227)) (node (lf 12175328513094792527882) (lf 7231871349203642138632) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13577312604388730732592) (lf 12080701492)))) (node (node (node (node (lf 155659) (lf 12214951990) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 8855256909476329340980) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 7453376393276635529224) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859795)) (node (node (lf 112711552868493) (lf 7084252369413516525592) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 8855355989767643299894) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 7969930269934786052116) (lf 135804653068439) (lf 135804653068439)) (lf 3391773)) (node (node (lf 117108257235077) (lf 7895981168451274506268) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362526745) (lf 123158187999296) (lf 4362526745) (lf 4362526745)) (node (lf 1576312102153994270) (lf 8560081977201117233194) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3440993)) (node (node (lf 10537312397) (lf 810742498040643628) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 1117024657037197418) (lf 1613893) (lf 1613893)) (lf 16175145191) (lf 819740903416971292))) (node (node (node (lf 1204363) (lf 12886040640) (lf 1204363) (lf 1204363)) (node (lf 127554490237064) (lf 8855301945472603127860) (lf 127554490237064) (lf 127554490237064)) (node (lf 132506252353741) (lf 6124985642184786214924) (lf 132506252353741) (lf 132506252353741)) (lf 16712130743)) (node (node (lf 1187979) (lf 98966247473176) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 8855446061760190873654) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401625) (lf 8191210135125922136086) (lf 5973401625) (lf 5973401625)) (lf 3457325)) (node (node (lf 84022336846697872777953286) (lf 6863008536317934354460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 123158993305676) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 8781587032269226901566) (lf 1859683) (lf 1859683)) (lf 3441009)) (node (node (lf 15100747921) (lf 7822257251347178405932) (lf 15100747921) (lf 15100747921)) (node (lf 126458200121478) (lf 1044953869060997208) (lf 126458200121478) (lf 126458200121478)) (lf 7315742765) (lf 864785695783780396))) (node (node (node (lf 11074117765) (lf 14228217940) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 8265105214304626065460) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 7969669056758351577100) (lf 14430134419) (lf 14430134419)) (lf 1007677)) (node (node (lf 14026940557) (lf 864774698452910104) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 116560715481146) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509721) (lf 8191102050933888303130) (lf 123709622509721) (lf 123709622509721)) (lf 3244351)) (node (node (lf 1677910025) (lf 102265050841116) (lf 1677910025) (lf 1677910025)) (node (lf 4094009373) (lf 8855446078252865290324) (lf 4094009373) (lf 4094009373)) (node (lf 129757540286628) (lf 8560262136579375169606) (lf 129757540286628) (lf 129757540286628)) (lf 3391869)) (node (node (lf 11476983971) (lf 918828889097732140) (lf 11476983971) (lf 11476983971)) (node (lf 5973254153) (lf 6124994647185017716744) (lf 5973254153) (lf 5973254153)) (lf 16108085478) (lf 918833289358835764))) (node (node (node (lf 10268844169) (lf 15033491552) (lf 10268844169) (lf 10268844169)) (node (lf 3154468903) (lf 7084387493895012302902) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 8560262104693537964044) (lf 990910679573102740) (lf 990910679573102740)) (lf 3195149)) (node (node (lf 12013756563) (lf 9150548914451132366872) (lf 12013756563) (lf 12013756563)) (node (lf 3691307031) (lf 7896161332227578953792) (lf 3691307031) (lf 3691307031)) (node (lf 122060556353690) (lf 7010528451209908797478) (lf 122060556353690) (lf 122060556353690)) (lf 3391821)) (node (node (lf 85231410240267290920763402) (lf 117658213859356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575921) (lf 1117010363385987158) (lf 4362575921) (lf 4362575921)) (lf 135805726941383) (lf 954846692946640920)) (node (node (lf 1482917) (lf 8855473077860397006892) (lf 1482917) (lf 1482917)) (node (lf 44535388921925) (lf 8781397851398063046664) (lf 44535388921925) (lf 44535388921925)) (lf 132507057660081) (lf 864791193341919286)))) (node (node (node (node (lf 548883) (lf 1116994971498381370) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 8264979113515059462196) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 8560181037701221892104) (lf 7449747535) (lf 7449747535)) (lf 991349)) (node (node (lf 6346382602072256233604) (lf 7895981166252251250712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 8265096208204882935862) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076770979996205891734) (lf 8781623037976501747732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195173)) (node (node (lf 117110136348821) (lf 8855211860285916020764) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705077) (lf 1116998268758081600) (lf 8120705077) (lf 8120705077)) (node (lf 53332690018385) (lf 7969885246033140170794) (lf 53332690018385) (lf 53332690018385)) (lf 3457383)) (node (node (lf 4228112411) (lf 6863008545114027376684) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 666609718516678668) (lf 14295802051) (lf 14295802051)) (lf 16175145191) (lf 954848892238331932))) (node (node (node (lf 1597587) (lf 112159515033676) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 8265060178308352278580) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159329734800) (lf 7231790286609372577804) (lf 123159329734800) (lf 123159329734800)) (lf 1117028512710705334)) (node (node (lf 1433735) (lf 8486322012608304431128) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320592) (lf 8855473083357955145782) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332377) (lf 7453367393773962166294) (lf 53332287332377) (lf 53332287332377)) (lf 3309873)) (node (node (lf 84023517546408279781031942) (lf 7896026204447548293148) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155389082) (lf 1080976068272013388) (lf 104466155389082) (lf 104466155389082)) (node (lf 1859747) (lf 7674737355146901635140) (lf 1859747) (lf 1859747)) (lf 3359091)) (node (node (lf 123155772539024) (lf 8855274919476792344620) (lf 123155772539024) (lf 123155772539024)) (node (lf 7047012421) (lf 7231754255613330292744) (lf 7047012421) (lf 7047012421)) (lf 1974509) (lf 963864887317676076))) (node (node (node (lf 13221798021) (lf 1080981567373705302) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350157) (lf 117659824472116) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308436063486623812) (lf 7010528436916257636364) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1941725)) (node (node (lf 1450129) (lf 9150503878454858579992) (lf 1450129) (lf 1450129)) (node (lf 3557187605) (lf 1080966172667363386) (lf 3557187605) (lf 3557187605)) (node (lf 136903762026649) (lf 7969930273233320935450) (lf 136903762026649) (lf 136903762026649)) (lf 3408193)) (node (node (lf 5972893717) (lf 864776897476165660) (lf 5972893717) (lf 5972893717)) (node (lf 11732417495893667069982) (lf 126458065109076) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029942616103) (lf 8560262142076933308496) (lf 61029942616103) (lf 61029942616103)) (lf 3506557)) (node (node (lf 15235113123) (lf 8265096202707324796972) (lf 15235113123) (lf 15235113123)) (node (lf 7047094281) (lf 7453160220494521352200) (lf 7047094281) (lf 7047094281)) (lf 16040902830) (lf 963869285632622644))) (node (node (node (lf 221195) (lf 1117019160754192486) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 7527136373262611120182) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 7674521155976508391444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687)) (node (node (lf 46731190542357) (lf 8855473066865280729112) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 8855392024062220468288) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 8560145025396877279270) (lf 1843421) (lf 1843421)) (lf 3391829)) (node (node (lf 10537361555) (lf 126454307012636) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 136353804124246) (lf 1597507) (lf 1597507)) (lf 9076870068535266394310) (lf 1008889888743620632)) (node (node (lf 11611185285) (lf 11543593004) (lf 11611185285) (lf 11611185285)) (node (lf 12249124497688531386380) (lf 7305703361494888349704) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1085498367919390896) (lf 954863185889493046)))) (node (node (node (node (lf 1138821) (lf 954868683447631936) (lf 1138821) (lf 1138821)) (node (lf 15637733513) (lf 9150422829054728552500) (lf 15637733513) (lf 15637733513)) (node (lf 6375989319) (lf 8191291192222633558024) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 7527046286980775231620) (lf 6862999526919656341528) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 9150539923744552026166) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 7969741119849947774998) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 7822230220957885309074) (lf 6862999529118679597084) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405189058732671000) (lf 136352327729216) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 193520556769360) (lf 8560262124484747264048) (lf 193520556769360) (lf 193520556769360)) (lf 3441003)) (node (node (lf 6375858207) (lf 7896026213243641315372) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 936825696159399948) (lf 14295801989) (lf 14295801989)) (lf 2040041) (lf 1080949681536499740))) (node (node (node (lf 872488965) (lf 963886877818667092) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 9150503893848021368884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 7969660049559096819724) (lf 1728595) (lf 1728595)) (lf 136905775456473)) (node (node (lf 3288473613) (lf 100065759117336) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 9150666024534118629430) (lf 3959873587) (lf 3959873587)) (node (lf 8120967257) (lf 8191246163922941165590) (lf 8120967257) (lf 8120967257)) (lf 3522869)) (node (node (lf 118209782145171) (lf 9150404801462079504412) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124085) (lf 131955086458956) (lf 4094124085) (lf 4094124085)) (node (lf 15638225061) (lf 7969930296323065118788) (lf 15638225061) (lf 15638225061)) (lf 3408249)) (node (node (lf 1335331) (lf 7822284272944942678060) (lf 1335331) (lf 1335331)) (node (lf 5436399625) (lf 7969624018563054534664) (lf 5436399625) (lf 5436399625)) (lf 1941677) (lf 1080958477897957420))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 123157382692916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530389) (lf 8560054939110678544396) (lf 119311307530389) (lf 119311307530389)) (lf 3252619)) (node (node (lf 1812127763) (lf 954846691000483864) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 136351925076026) (lf 99517816152213) (lf 99517816152213)) (node (lf 9150593986187843240088) (lf 8560054952304818077732) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3293511)) (node (node (lf 10268893321) (lf 8265060165114212745244) (lf 10268893321) (lf 10268893321)) (node (lf 106115691372719) (lf 9150666041026793046100) (lf 106115691372719) (lf 106115691372719)) (lf 128108608643271) (lf 702645113813434392)) (node (node (lf 1315079680977813508) (lf 116559775957036) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1663051) (lf 7010456377123196321800) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 1080962875676033076))) (node (node (node (lf 1269899) (lf 136348770959466) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 8486367065097252634678) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 7969759133148945661972) (lf 122610110881991) (lf 122610110881991)) (lf 3211543)) (node (node (lf 99516071190675) (lf 1116976278525526040) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 8486466149786613104704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 7674737338654227218470) (lf 15101305045) (lf 15101305045)) (lf 3539285)) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 131956428636256) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266164902) (lf 1116976279532273688)) (node (node (lf 10847144907794593103878) (lf 6863008549512073887796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 7969849198544423469064) (lf 130305886871749) (lf 130305886871749)) (lf 1007735) (lf 1035927978913873974))))) (node (node (node (node (node (lf 155653) (lf 1116992772206690358) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 8264961099116549947444) (lf 12282355879) (lf 12282355879)) (node (lf 8117504253868195217548) (lf 7674728314962298044424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023651)) (node (node (lf 80999653353768227677749252) (lf 16644137080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 8265060179407863906358) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631495) (lf 7969885233938512265236) (lf 122609976631495) (lf 122609976631495)) (lf 3195163)) (node (node (lf 99516339658901) (lf 6715389547731715719196) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362526773) (lf 1008911876761583680) (lf 4362526773) (lf 4362526773)) (node (lf 14832738461) (lf 8560262118987189125158) (lf 14832738461) (lf 14832738461)) (lf 3318163)) (node (node (lf 10537361557) (lf 7896017206044386557996) (lf 10537361557) (lf 10537361557)) (node (lf 15235342531) (lf 9150666050922397696102) (lf 15235342531) (lf 15235342531)) (lf 8121032807) (lf 810733703893778460))) (node (node (node (lf 1204359) (lf 1116998269764829248) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 8265006135112823734324) (lf 96768164659336) (lf 96768164659336)) (node (lf 7583965261) (lf 5534689831825006821388) (lf 7583965261) (lf 7583965261)) (lf 7986667575)) (node (node (lf 647199) (lf 8486313005409049673752) (lf 647199) (lf 647199)) (node (lf 16174686381) (lf 117659958689846) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 8191120063133374562326) (lf 66526963769431) (lf 66526963769431)) (lf 3195179)) (node (node (lf 30238650343447) (lf 8855247889082935050268) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665770) (lf 9150548943038434689100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305041) (lf 8560199081786545356862) (lf 15101305041) (lf 15101305041)) (lf 3342703)) (node (node (lf 15100780689) (lf 100067101294636) (lf 15100780689) (lf 15100780689)) (node (lf 127008023044291) (lf 972891876976427088) (lf 127008023044291) (lf 127008023044291)) (lf 1941613) (lf 819749699241558060))) (node (node (node (lf 11074084997) (lf 1080980468130512980) (lf 11074084997) (lf 11074084997)) (node (lf 837764100167843978) (lf 8855392017465150701620) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 7231799293808627335180) (lf 14295916691) (lf 14295916691)) (lf 16712007896)) (node (node (lf 9731940489) (lf 7896071238244798824472) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 9150449853951027707962) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043093) (lf 8560226081394077073430) (lf 136903762043093) (lf 136903762043093)) (lf 3440955)) (node (node (lf 963870385950048390) (lf 837755299711893532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 9150548947436481200212) (lf 4362575901) (lf 4362575901)) (node (lf 129757943185604) (lf 7969930297422576746566) (lf 129757943185604) (lf 129757943185604)) (lf 3187075)) (node (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 7047094341) (lf 7305577260705321746440) (lf 7047094341) (lf 7047094341)) (lf 13503521126143666798638) (lf 837768496066019380))) (node (node (node (lf 1122313) (lf 1080987065200279648) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 9150666023434607001652) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217428) (lf 7674737324360576057356) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227913)) (node (node (lf 10403111059) (lf 8486466127796380549144) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 8855355995265201438784) (lf 1499191) (lf 1499191)) (node (lf 14967005339) (lf 7969930278730879074340) (lf 14967005339) (lf 14967005339)) (lf 3195211)) (node (node (lf 14563877001) (lf 116558702215196) (lf 14563877001) (lf 14563877001)) (node (lf 105015844192430) (lf 123159664394326) (lf 105015844192430) (lf 105015844192430)) (lf 131407143526599) (lf 819738704393715736)) (node (node (lf 12148121765) (lf 9150593961442522431532) (lf 12148121765) (lf 12148121765)) (node (lf 13758980291) (lf 7305658325498614562824) (lf 13758980291) (lf 13758980291)) (lf 132507192074449) (lf 12080734260)))) (node (node (node (node (lf 286731) (lf 954865384644313146) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (lf 1859763)) (node (node (lf 95118293049477) (lf 9150287705672744402968) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 9150503894947532996662) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571270) (lf 8560226080294565445652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440925)) (node (node (lf 117110136316053) (lf 8264916049926136627228) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705079) (lf 9150620994035402981440) (lf 8120705079) (lf 8120705079)) (node (lf 15101321431) (lf 7674701312056231444522) (lf 15101321431) (lf 15101321431)) (lf 3490145)) (node (node (lf 14832345237) (lf 8855247897879028072492) (lf 14832345237) (lf 14832345237)) (node (lf 5704884293) (lf 16107044970) (lf 5704884293) (lf 5704884293)) (lf 16712016103) (lf 837755301926486044))) (node (node (node (lf 1335435) (lf 954875280517398604) (lf 1335435) (lf 1335435)) (node (lf 127555161342088) (lf 9150449850652492824628) (lf 127555161342088) (lf 127555161342088)) (node (lf 132505178579089) (lf 6272559594774731063308) (lf 132505178579089) (lf 132505178579089)) (lf 16577781975)) (node (node (lf 1187975) (lf 6863008534118911098904) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 9150593966940080570422) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882073) (lf 8560145016600784257046) (lf 66526426882073) (lf 66526426882073)) (lf 3178801)) (node (node (lf 84023517438318590189256710) (lf 7084369465202851627036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1035940071595622476) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 8560262132181328658494) (lf 7181492323) (lf 7181492323)) (lf 3457393)) (node (node (lf 15101075609) (lf 8264979109117012951084) (lf 15101075609) (lf 15101075609)) (node (lf 1035945575395639430) (lf 5460866824533992112136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584194637) (lf 918828891312324652))) (node (node (node (lf 13221601413) (lf 1008923973335646294) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 8486466143189543338036) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 7969687071156861091852) (lf 1728707) (lf 1728707)) (lf 958573)) (node (node (lf 1187977) (lf 8855301930079440338968) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043033) (lf 7969759136447480545306) (lf 136903762043033) (lf 136903762043033)) (lf 3277119)) (node (node (lf 48929945346057) (lf 7527136358968959959068) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 129757942939812) (lf 8560289158177139441734) (lf 129757942939812) (lf 129757942939812)) (lf 3416479)) (node (node (lf 12013854883) (lf 8855355984270085161004) (lf 12013854883) (lf 12013854883)) (node (lf 7046995977) (lf 7010438362724686807048) (lf 7046995977) (lf 7046995977)) (lf 131957436235950) (lf 954862086109429812))) (node (node (node (lf 684626317392527492) (lf 15033524320) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243499) (lf 837769593363054646) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 6272568606372032331796) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 117657945423896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 8265096213702441074752) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060556288154) (lf 7969759143044550311974) (lf 122060556288154) (lf 122060556288154)) (lf 3457357)) (node (node (lf 10404098780955983101962) (lf 9150593952646429409308) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1441187619047702576) (lf 14362165334) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 135805726941351) (lf 954846693215076376)) (node (node (lf 1351813) (lf 126455380754476) (lf 1351813) (lf 1351813)) (node (lf 44535388921869) (lf 7010528434717234380808) (lf 44535388921869) (lf 44535388921869)) (lf 132506789224625) (lf 918834388602028086)))) (node (node (node (node (lf 548899) (lf 12483354682) (lf 548899) (lf 548899)) (node (lf 15637733541) (lf 8486340042399976734772) (lf 15637733541) (lf 15637733541)) (node (lf 5302214727) (lf 8781541966586139164680) (lf 5302214727) (lf 5302214727)) (lf 958549)) (node (node (lf 7526974222789667537028) (lf 774702705905336344) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 8486457137089800208438) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061472918) (lf 7010456384819777716246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227941)) (node (node (lf 117110136283269) (lf 9150359765465805717532) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120606745) (lf 12885770304) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401457315920) (lf 8560181056392919564330) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342697)) (node (node (lf 6375596059) (lf 7084369473998944649260) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 666609718919331852) (lf 14295867589) (lf 14295867589)) (lf 16712016103) (lf 963856091224653852))) (node (node (node (lf 1597603) (lf 1080976070084001868) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 8486421107193269551156) (lf 58827831894059) (lf 58827831894059)) (node (lf 131955422757008) (lf 7305577262904345001996) (lf 131955422757008) (lf 131955422757008)) (lf 2039929)) (node (node (lf 95667176423558) (lf 819738702179123224) (lf 95667176423558) (lf 95667176423558)) (node (lf 1466419) (lf 126456051843126) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 7674728322658879438870) (lf 8120901717) (lf 8120901717)) (lf 3375413)) (node (node (lf 100615582834835) (lf 8486322014807327686684) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816283967642) (lf 1117004865827848268) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007363) (lf 7969885260326791331908) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 123158188490904) (lf 9150422824656682041388) (lf 123158188490904) (lf 123158188490904)) (node (lf 4765294601) (lf 7305541231908302716936) (lf 4765294601) (lf 4765294601)) (lf 16175177933) (lf 963864887586111532))) (node (node (node (lf 73735) (lf 1080981567642140758) (lf 73735) (lf 73735)) (node (lf 90673421238057828838834188) (lf 8486511179185817124916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486623764) (lf 7231889365801174908940) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1933532)) (node (node (lf 1712273) (lf 112160387203096) (lf 1712273) (lf 1712273)) (node (lf 4094074901) (lf 1116994970223198266) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930329) (lf 8781623041275036631066) (lf 136904298930329) (lf 136904298930329)) (lf 3547567)) (node (node (lf 5972893705) (lf 8855301932278463594524) (lf 5972893705) (lf 5972893705)) (node (lf 11732412989545260630046) (lf 1080980466318524500) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273252903) (lf 8560289163674697580624) (lf 57731273252903) (lf 57731273252903)) (lf 3539325)) (node (node (lf 8338730055520019054755) (lf 954857686116761644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159817) (lf 7674521149379438624776) (lf 7047159817) (lf 7047159817)) (lf 1974385) (lf 1008905281906409524))) (node (node (node (lf 352267) (lf 15436144742) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 7822284278442500816950) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 7969669061156398088212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455)) (node (node (lf 46732801155093) (lf 9150620972045170425880) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 9150539929242110165056) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810645) (lf 7305793449980110340134) (lf 1810645) (lf 1810645)) (lf 3424597)) (node (node (lf 12550643867) (lf 1116978477548781596) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 126458870415456) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394278) (lf 1035911486239457304)) (node (node (lf 12148056197) (lf 9150666019036560490540) (lf 12148056197) (lf 12148056197)) (node (lf 12249124496039062568972) (lf 7305766411889671651336) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1085498367650955440) (lf 963870384875814966)))) (node (node (node (node (lf 1204357) (lf 963875882702389312) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 102266661453876) (lf 11879620745) (lf 11879620745)) (node (lf 7449731143) (lf 8560226073697495678984) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 253969) (lf 7527082313574408159256) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 116560447045686) (lf 12953460911) (lf 12953460911)) (node (lf 5973401685) (lf 8560036930209727168534) (lf 5973401685) (lf 5973401685)) (lf 3260711)) (node (node (lf 7822230218758660702340) (lf 7084360458003596869660) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405189058732654616) (lf 954875278302806092) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 123710025179345) (lf 8781532989073698357310) (lf 123710025179345) (lf 123710025179345)) (lf 3457387)) (node (node (lf 10537345169) (lf 8486322023603420708908) (lf 10537345169) (lf 10537345169)) (node (lf 954875284410613892) (lf 936825696562053132) (lf 954875284410613892) (lf 954875284410613892)) (lf 16712081641) (lf 1080949681804935196))) (node (node (node (lf 2483101701) (lf 1008922873824018516) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 112162266251316) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 8191020978444014092300) (lf 5839167571) (lf 5839167571)) (lf 136905708339416)) (node (node (lf 5435957261) (lf 9150422813661565763608) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (node (lf 6510288921) (lf 8560181045397803286550) (lf 6510288921) (lf 6510288921)) (lf 3178809)) (node (node (lf 819738705199775878) (lf 100066027552796) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094124077) (lf 136353133035596) (lf 4094124077) (lf 4094124077)) (node (lf 15906709701) (lf 8560226106682844512324) (lf 15906709701) (lf 15906709701)) (lf 3424633)) (node (node (lf 2617548835) (lf 7896071249239915102252) (lf 2617548835) (lf 2617548835)) (node (lf 7047159879) (lf 8559919828922833928200) (lf 7047159879) (lf 7047159879)) (lf 15906480301) (lf 1116987274916986924))) (node (node (node (lf 1122439) (lf 14362001419) (lf 1122439) (lf 1122439)) (node (lf 1062944631225090188) (lf 8855473082258443518004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 7969786150348663422988) (lf 121510599237829) (lf 121510599237829)) (lf 3318163)) (node (node (lf 10134659219) (lf 8855392002071987912728) (lf 10134659219) (lf 10134659219)) (node (lf 12148162724) (lf 7822338327135587500096) (lf 12148162724) (lf 12148162724)) (node (lf 1117012018962530456) (lf 7969786163542802956324) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3342663)) (node (node (lf 14563877015) (lf 9150503880653881835548) (lf 14563877015) (lf 14563877015)) (node (lf 864796144299327662) (lf 131955623329876) (lf 864796144299327662) (lf 864796144299327662)) (lf 131407277777095) (lf 702645114081869848)) (node (node (lf 11611185315) (lf 8855401020266358947884) (lf 11611185315) (lf 11611185315)) (node (lf 12175202411205714526218) (lf 7305604282303086018568) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 62129454063665) (lf 1080962875944468532))) (node (node (node (lf 1400971) (lf 1138794) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 864791191127326774) (lf 16040468655) (lf 16040468655)) (node (lf 135804653084887) (lf 7305793440084505690132) (lf 135804653084887) (lf 135804653084887)) (lf 3227927)) (node (node (lf 117108257235091) (lf 9150666008041444212760) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 963875880487796800) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 7969885243834116915238) (lf 15101305037) (lf 15101305037)) (lf 3359063)) (node (node (lf 15944730714125) (lf 6715425585324827770924) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 136354475212896) (lf 14161584323) (lf 14161584323)) (lf 9076870067985174806694) (lf 1116976279800709144)) (node (node (lf 10847144912193109417990) (lf 7084369478396991160372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301381) (lf 8560145008904202862600) (lf 121510062301381) (lf 121510062301381)) (lf 974931) (lf 1035927979182309430))))) (node (node (node (node (node (lf 286725) (lf 1116992772475125814) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 8486322028001467220020) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 7969876220142187741192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023635)) (node (node (lf 95118293082253) (lf 6346382606463792283672) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 8486421108292781178934) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 8560181044298291658772) (lf 118211661586583) (lf 118211661586583)) (lf 3244315)) (node (node (lf 117108525703317) (lf 6862963500321660567580) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421721) (lf 8855446067257749012544) (lf 3691421721) (lf 3691421721)) (node (lf 1826911) (lf 7010555475006696325162) (lf 1826911) (lf 1826911)) (lf 3375457)) (node (node (lf 10537361549) (lf 8264952087519248678956) (lf 10537361549) (lf 10537361549)) (node (lf 14161633475) (lf 131956831289446) (lf 14161633475) (lf 14161633475)) (lf 8121098345) (lf 810733704162213916))) (node (node (node (lf 1335431) (lf 1116998270033264704) (lf 1335431) (lf 1335431)) (node (lf 127555161342116) (lf 8486367063997741006900) (lf 127555161342116) (lf 127555161342116)) (node (lf 62128917192781) (lf 5682263784414951669772) (lf 62128917192781) (lf 62128917192781)) (lf 16712130791)) (node (node (lf 647215) (lf 8855247886883911794712) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 8486511180285328752694) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 7305766419586253045782) (lf 53332287348761) (lf 53332287348761)) (lf 3244331)) (node (node (lf 47830836387863) (lf 9150395794262824747036) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558541550665754) (lf 117661435084876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272273) (lf 7969930293024530235454) (lf 15101272273) (lf 15101272273)) (lf 3375473)) (node (node (lf 15101075613) (lf 7084387488397454164012) (lf 15101075613) (lf 15101075613)) (node (lf 117661100425350) (lf 1044949471014486096) (lf 117661100425350) (lf 117661100425350)) (lf 7584194667) (lf 819749699509993516))) (node (node (node (lf 13221568645) (lf 1117009264881107028) (lf 13221568645) (lf 13221568645)) (node (lf 837765199679471754) (lf 9150539922645040398388) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761491) (lf 7453160222693544607756) (lf 1761491) (lf 1761491)) (lf 1007723)) (node (node (lf 1187981) (lf 8265006119719660945432) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 8265096210403906191418) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764505) (lf 8560262110191096102934) (lf 119311441764505) (lf 119311441764505)) (lf 3522875)) (node (node (lf 1253401) (lf 8855274910680699322396) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 8486511196778003169364) (lf 4094074925) (lf 4094074925)) (node (lf 129757943185572) (lf 8191291226307494019142) (lf 129757943185572) (lf 129757943185572)) (lf 3219847)) (node (node (lf 12013838499) (lf 105564659515436) (lf 12013838499) (lf 12013838499)) (node (lf 5436383241) (lf 7674512142180183867400) (lf 5436383241) (lf 5436383241)) (lf 13503521126143398363182) (lf 864790093561856052))) (node (node (node (lf 9739988966106397196292) (lf 1117015861950873696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 131953475846196) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 7969885229540465754124) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260681)) (node (node (lf 12013723795) (lf 963853890255241240) (lf 12013723795) (lf 12013723795)) (node (lf 4228309031) (lf 9150503900445091135552) (lf 4228309031) (lf 4228309031)) (node (lf 14966939803) (lf 8781587017975575740452) (lf 14966939803) (lf 14966939803)) (lf 3244363)) (node (node (lf 972861642219094152) (lf 8855401011470265925660) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 8855473100950141190230) (lf 1581121) (lf 1581121)) (lf 131407143526567) (lf 864774700399067160)) (node (node (lf 1417381) (lf 123156845821996) (lf 1417381) (lf 1417381)) (node (lf 112163810721930) (lf 7453232278088559411208) (lf 112163810721930) (lf 112163810721930)) (lf 132507192074417) (lf 837769595577647158)))) (node (node (node (node (lf 548875) (lf 1080966174210916410) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 7084387492795500675124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 7969885227341442498568) (lf 5436465223) (lf 5436465223)) (lf 1728691)) (node (node (lf 112711552835717) (lf 85772107743256) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 112162400469046) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8191327264458147414166) (lf 8781587009179482718228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490077)) (node (node (lf 99516339626117) (lf 8486276978811053899804) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623129) (lf 126456722931776) (lf 8120623129) (lf 8120623129)) (node (lf 15034212566) (lf 8560145027595900534826) (lf 15034212566) (lf 15034212566)) (lf 3514795)) (node (node (lf 990878240020267148) (lf 9150395803058917769260) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 16643981418) (lf 117111747289283) (lf 117111747289283)) (lf 1908967) (lf 918820095219302428))) (node (node (node (lf 1597579) (lf 963882479772155980) (lf 1597579) (lf 1597579)) (node (lf 127555161325704) (lf 105565196386356) (lf 127555161325704) (lf 127555161325704)) (node (lf 132506252353681) (lf 6493920523659648335884) (lf 132506252353681) (lf 132506252353681)) (lf 16577781943)) (node (node (lf 1433745) (lf 7822239225953552613400) (lf 1433745) (lf 1433745)) (node (lf 16174817457) (lf 123157516910646) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 8781505945485701529622) (lf 6510288981) (lf 6510288981)) (lf 3211569)) (node (node (lf 84023517546404981246148614) (lf 7527091322972686172188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454634) (lf 8855473095452583051340) (lf 104466155454634) (lf 104466155454634)) (node (lf 1892579) (lf 8781623061066245931070) (lf 1892579) (lf 1892579)) (lf 3482023)) (node (node (lf 15101075601) (lf 8486340038001930223660) (lf 15101075601) (lf 15101075601)) (node (lf 5436399685) (lf 5534653800828964536328) (lf 5436399685) (lf 5436399685)) (lf 7584194605) (lf 954857688062918700))) (node (node (node (lf 11074183301) (lf 1008923973604081750) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8855401024664405458996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 7969732107153134878732) (lf 1728659) (lf 1728659)) (lf 892989)) (node (node (lf 11879456905) (lf 105563317338136) (lf 11879456905) (lf 11879456905)) (node (lf 6863008549520194945170) (lf 123157785346106) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930389) (lf 8191210137324945391642) (lf 136904298930389) (lf 136904298930389)) (lf 3309887)) (node (node (lf 5972893719) (lf 7822284264148849655836) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244535) (lf 123159530176596) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 8781695123058330501190) (lf 1892455) (lf 1892455)) (lf 3441021)) (node (node (lf 15235080355) (lf 9150503889449974857772) (lf 15235080355) (lf 15235080355)) (node (lf 7047159889) (lf 7231799291609604079624) (lf 7047159889) (lf 7047159889)) (lf 16108085422) (lf 954862086377865268))) (node (node (node (lf 1138699) (lf 126453166194790) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 9150422830154240180278) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 7010438369321756573716) (lf 48934106488855) (lf 48934106488855)) (lf 3211535)) (node (node (lf 1220629) (lf 9150593950447406153752) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 8486457142587358347328) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960373571738) (lf 7305766428382346068006) (lf 120960373571738) (lf 120960373571738)) (lf 3490125)) (node (node (lf 10404224882845061103626) (lf 123155772080156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953575601) (lf 9150666042126304673878) (lf 12953575601) (lf 12953575601)) (lf 131407143297191) (lf 963853892201398296)) (node (node (lf 99517413499013) (lf 1080958476085968940) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 7305676339897124077576) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367919587536) (lf 918834388870463542)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483387450) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 837768493851426868) (lf 11879637129) (lf 11879637129)) (node (lf 6375989323) (lf 7674755336560062316552) (lf 6375989323) (lf 6375989323)) (lf 958517)) (node (node (lf 7527046280383705464964) (lf 9150359763266782461976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 954863183674900534) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 8191048005539336503318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705049) (lf 9150666030031676768320) (lf 8120705049) (lf 8120705049)) (node (lf 193520556818520) (lf 8781541985277836836906) (lf 193520556818520) (lf 193520556818520)) (lf 3359083)) (node (node (lf 4228112407) (lf 7527091331768779194412) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 765688910319009804) (lf 117111747289221) (lf 117111747289221)) (lf 16712081641) (lf 1008892087766876188))) (node (node (node (lf 7158066364012550996100) (lf 13691347020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 918833287144243252) (lf 58827831861283) (lf 58827831861283)) (node (lf 1080987069898653840) (lf 7453151215494289850380) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8121032793)) (node (node (lf 1187857) (lf 8855256894083166552088) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1080963973644107830) (lf 3691421747) (lf 3691421747)) (node (lf 5973385241) (lf 7674737329858134196246) (lf 5973385241) (lf 5973385241)) (lf 3391797)) (node (node (lf 118207768879251) (lf 819740901202378780) (lf 118207768879251) (lf 118207768879251)) (node (lf 855786745484361882) (lf 13691076684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007331) (lf 8560181070686570725444) (lf 15504007331) (lf 15504007331)) (lf 3473779)) (node (node (lf 123158188490896) (lf 102266124582956) (lf 123158188490896) (lf 123158188490896)) (node (lf 5973352519) (lf 7453115184498247565320) (lf 5973352519) (lf 5973352519)) (lf 16175177901) (lf 1008900883859898412))) (node (node (node (lf 188423) (lf 1117010364392734806) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 8855446060660679245876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 7674611223571009454092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3187075)) (node (node (lf 14027202705) (lf 7896161310237346398232) (lf 14027202705) (lf 14027202705)) (node (lf 3557072917) (lf 12483117114) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454570708) (lf 7010528450110397169700) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211591)) (node (node (lf 10268893333) (lf 9150449837458353291292) (lf 10268893333) (lf 10268893333)) (node (lf 106115691405495) (lf 1117009263874359380) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 8781650092559614853200) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593296452) (lf 7969669054559328321544) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 62129856913489) (lf 1035926879670681652))) (node (node (node (lf 614411) (lf 15436177510) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 7896071254737473241142) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 7305658332095684329492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326223)) (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 116561118134336) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810637) (lf 7674728331454972461094) (lf 1810637) (lf 1810637)) (lf 3473749)) (node (node (lf 12550627475) (lf 10469851164) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 15033253984) (lf 5033746499) (lf 5033746499)) (lf 8781695141208057757862) (lf 83572212711448)) (node (node (lf 1368103) (lf 131952938975276) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 7453340364479616499720) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1085497268139327664) (lf 1008906381149601846)))) (node (node (node (node (lf 1335429) (lf 1035933476740448320) (lf 1335429) (lf 1335429)) (node (lf 15637815461) (lf 7527136372163099492404) (lf 15637815461) (lf 15637815461)) (node (lf 7449862223) (lf 8560262102494514708488) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 647185) (lf 7822230218754297856024) (lf 647185) (lf 647185)) (node (lf 16174686383) (lf 8265105215404137693238) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 7010528442413815775254) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 7527082315773431414812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 8855392030659290234956) (lf 1531963) (lf 1531963)) (node (lf 15101321433) (lf 7674737351848366751806) (lf 15101321433) (lf 15101321433)) (lf 3260783)) (node (node (lf 12953297049) (lf 819749697295401004) (lf 12953297049) (lf 12953297049)) (node (lf 1630279) (lf 909808496844292116) (lf 1630279) (lf 1630279)) (lf 61030076604459) (lf 10470088732))) (node (node (node (lf 4630585349) (lf 1008922874092453972) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649251) (lf 7896161325630509187124) (lf 102816082649251) (lf 102816082649251)) (node (lf 14430150867) (lf 8559955859918876213260) (lf 14430150867) (lf 14430150867)) (lf 16712122600)) (node (node (lf 3288473609) (lf 102264782405656) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 136351656640566) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769369) (lf 7674755344256643710998) (lf 66526963769369) (lf 66526963769369)) (lf 3211577)) (node (node (lf 963853893275631750) (lf 7084387479601361141788) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124061) (lf 8265105231896812109908) (lf 4094124061) (lf 4094124061)) (node (lf 15906709669) (lf 8560262135479863541828) (lf 15906709669) (lf 15906709669)) (lf 3449251)) (node (node (lf 2885984291) (lf 8265006130714777223212) (lf 2885984291) (lf 2885984291)) (node (lf 5973270537) (lf 5534689829625983565832) (lf 5973270537) (lf 5973270537)) (lf 1957999) (lf 11543863340))) (node (node (node (lf 1237127) (lf 14362435670) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 9150620987438333214772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 8560081960708442816524) (lf 119311307415701) (lf 119311307415701)) (lf 3482023)) (node (node (lf 10403094675) (lf 9150539907251877609496) (lf 10403094675) (lf 10403094675)) (node (lf 12148162708) (lf 7896125303430559924288) (lf 12148162708) (lf 12148162708)) (node (lf 1117015867454570648) (lf 8560081973902582349860) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3408201)) (node (node (lf 10268876937) (lf 112160655638556) (lf 10268876937) (lf 10268876937)) (node (lf 105565935583414) (lf 136353669906516) (lf 105565935583414) (lf 105565935583414)) (lf 131407277777063) (lf 810731504870522904)) (node (node (lf 12148056227) (lf 9150548925446248644652) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 6272640657369000624136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13577312605488510992464) (lf 1116991672695062580))) (node (node (node (lf 1663115) (lf 1117024658312331376) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 8855301946572114755638) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881943) (lf 7453367392674450538516) (lf 122610110881943) (lf 122610110881943)) (lf 3277079)) (node (node (lf 99516339626131) (lf 131951596797976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 8855401031261475225664) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 8191246172719034187814) (lf 15101304989) (lf 15101304989)) (lf 3408215)) (node (node (lf 1279055281468424212) (lf 6862999537914772619308) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15235326147) (lf 1080990361923174502) (lf 15235326147) (lf 15235326147)) (lf 1908841) (lf 10201653272)) (node (node (lf 88859811120685952352403462) (lf 7527091336166825705524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323589) (lf 8781505937789120135176) (lf 130306155323589) (lf 130306155323589)) (lf 1007699) (lf 100064887128118))))) (node (node (node (node (node (lf 548869) (lf 12214919222) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 819754095341912116) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 8560172030501967134728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023603)) (node (node (lf 112710479126669) (lf 6641530511643681980440) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 918834386655871030) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 7674755343157132083220) (lf 122609976533143) (lf 122609976533143)) (lf 3277083)) (node (node (lf 99516071190661) (lf 7084324429206577840156) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120623157) (lf 9150593972437638709312) (lf 8120623157) (lf 8120623157)) (node (lf 12913153249393488019486) (lf 7969786166841337839658) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408225)) (node (node (lf 121506572230797) (lf 8486313016404165951532) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 136354877866086) (lf 15235375299) (lf 15235375299)) (lf 1621361844068098150) (lf 819740903148535836))) (node (node (node (lf 1597575) (lf 12886007872) (lf 1597575) (lf 1597575)) (node (lf 1044931881714614408) (lf 864790091615698996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7584096337) (lf 6051198665889813790732) (lf 7584096337) (lf 7584096337)) (lf 16712130775)) (node (node (lf 81605370723245044590002182) (lf 9150395792063801491480) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 1008906379203444790) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 7969849206241004863510) (lf 8120901719) (lf 8120901719)) (lf 3326251)) (node (node (lf 47832447000599) (lf 98966515908636) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178115550791936065562) (lf 9150593979034708475980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1013431976714764496) (lf 8560226103384309628990) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408241)) (node (node (lf 12953264273) (lf 7527109346167288709164) (lf 12953264273) (lf 12953264273)) (node (lf 126457193447558) (lf 1071971068376105040) (lf 126457193447558) (lf 126457193447558)) (lf 7315742797) (lf 837764098019508268))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 7674521151578461880332) (lf 14430134467) (lf 14430134467)) (lf 1007675)) (node (node (lf 11879456909) (lf 8486367048604578218008) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 9150539925943575281722) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 8781623039076013375510) (lf 136904298930391) (lf 136904298930391)) (lf 3162431)) (node (node (lf 1677910037) (lf 9150422815860589019164) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 1008922871877861460) (lf 4094074909) (lf 4094074909)) (node (lf 127558517031076) (lf 8560226107782356140102) (lf 127558517031076) (lf 127558517031076)) (lf 3375485)) (node (node (lf 15235063971) (lf 7822338316140471222316) (lf 15235063971) (lf 15235063971)) (node (lf 7047159877) (lf 7969660047360073564168) (lf 7047159877) (lf 7047159877)) (lf 132507192058031) (lf 864790093830291508))) (node (node (node (lf 10268778629) (lf 1117015862219309152) (lf 10268778629) (lf 10268778629)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 7969930265536739541004) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293449)) (node (node (lf 14161207443) (lf 8855401009271242670104) (lf 14161207443) (lf 14161207443)) (node (lf 4228309015) (lf 112163071557696) (lf 4228309015) (lf 4228309015)) (node (lf 122060556353738) (lf 8781623046772594769956) (lf 122060556353738) (lf 122060556353738)) (lf 3342667)) (node (node (lf 1269787) (lf 9150548916650155622428) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 126458199326806) (lf 4362592305) (lf 4362592305)) (lf 127008828350631) (lf 864774700667502616)) (node (node (lf 12148056197) (lf 1035922479409578028) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 7674593206973476683784) (lf 1679437) (lf 1679437)) (lf 132507057856721) (lf 864791193073483830)))) (node (node (node (node (lf 286739) (lf 1080966174479351866) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 7527109350565335220276) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (lf 135255098540210)) (node (node (lf 112711552966797) (lf 6641602569237720039448) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678124) (lf 7896161326730020814902) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076798002144061571222) (lf 8560262109091584475156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522845)) (node (node (lf 117108525670533) (lf 774704904928591900) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362510361) (lf 1080969471202246720) (lf 4362510361) (lf 4362510361)) (node (lf 1843297) (lf 8781505956480817807402) (lf 1843297) (lf 1843297)) (lf 3359079)) (node (node (lf 2080595991) (lf 98967589650476) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 136355548954736) (lf 13758931139) (lf 13758931139)) (lf 136905372803303) (lf 954848891969896476))) (node (node (node (lf 1335443) (lf 1008918476045942860) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7896125296833490157620) (lf 1400875) (lf 1400875)) (node (lf 131956429430988) (lf 7010429357724455305228) (lf 131956429430988) (lf 131956429430988)) (lf 16577650871)) (node (node (lf 1433739) (lf 8264961083723387158552) (lf 1433739) (lf 1433739)) (node (lf 16174686353) (lf 1035927976967716918) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769429) (lf 7305793441184017317910) (lf 66526963769429) (lf 66526963769429)) (lf 3244337)) (node (node (lf 84023517546408279848181766) (lf 7822239228152575868956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155454618) (lf 126457528238156) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859779) (lf 8781695118660283990078) (lf 1859779) (lf 1859779)) (lf 3506545)) (node (node (lf 105563586494608) (lf 837764095804915756) (lf 105563586494608) (lf 105563586494608)) (node (lf 5973270597) (lf 7010393326728413020168) (lf 5973270597) (lf 5973270597)) (lf 7315497005) (lf 954857688331354156))) (node (node (node (lf 13221666949) (lf 1035945571368353878) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 9150548929844295155764) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8560027917512914272268) (lf 1744981) (lf 1744981)) (lf 1711434936395595836)) (node (node (lf 14026940553) (lf 7896125281440327368728) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 7969903251635556663322) (lf 123709622493337) (lf 123709622493337)) (lf 3350935)) (node (node (lf 1677893641) (lf 8265006121918684200988) (lf 1677893641) (lf 1677893641)) (node (lf 96111964126363120197550110) (lf 8855473099850629562452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 7969930299621600002122) (lf 61029942616135) (lf 61029942616135)) (lf 3473789)) (node (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 5973352457) (lf 7305586267904576503816) (lf 5973352457) (lf 5973352457)) (lf 131957436235950) (lf 963869285364187188))) (node (node (node (lf 106507) (lf 1080990363735162982) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 7305586274501646270484) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 954868681233039424) (lf 105015642841239) (lf 105015642841239)) (node (lf 122059885199514) (lf 8191210143922015158310) (lf 122059885199514) (lf 122059885199514)) (lf 3375445)) (node (node (lf 102814874558611) (lf 8855473069064303984668) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953567408) (lf 131955757547606) (lf 12953567408) (lf 12953567408)) (lf 135805189808295) (lf 1008889888475185176)) (node (node (lf 12148121765) (lf 1116987273641803820) (lf 12148121765) (lf 12148121765)) (node (lf 44535388872717) (lf 7010555456314998652936) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367919587504) (lf 954863185621057590)))) (node (node (node (node (lf 1106053) (lf 918839886428602432) (lf 1106053) (lf 1106053)) (node (lf 15637815463) (lf 8855274923874838855732) (lf 15637815463) (lf 15637815463)) (node (lf 7449731147) (lf 7969930263337716285448) (lf 7449731147) (lf 7449731147)) (lf 2023543)) (node (node (lf 7527046286980976582794) (lf 94568200896536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 8855392018564662329398) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 7305658333195195957270) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 7822122132367603810436) (lf 6715425576528734748700) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405158271735988248) (lf 131954281152576) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 193520556818512) (lf 8560262121186212380714) (lf 193520556818512) (lf 193520556818512)) (lf 3391851)) (node (node (lf 6375596055) (lf 7822239236948668891180) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 891789700288266252) (lf 13758931077) (lf 13758931077)) (lf 1974505) (lf 85771235967004))) (node (node (node (lf 1089541) (lf 963886877550231636) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 8855355988668131672116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429430928) (lf 7674512144379207122956) (lf 131956429430928) (lf 131956429430928)) (lf 13872496543863466164312)) (node (node (lf 1140957193) (lf 9150404799263056248856) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 12214681654) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 7969885235038023893014) (lf 66526426865689) (lf 66526426865689)) (lf 3424565)) (node (node (lf 118209782161559) (lf 8855256896282189807644) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575931) (lf 9150666036628746534988) (lf 4362575931) (lf 4362575931)) (node (lf 15638225093) (lf 7969903274725300846660) (lf 15638225093) (lf 15638225093)) (lf 3252619)) (node (node (lf 123158188458128) (lf 7527136367765052981292) (lf 123158188458128) (lf 123158188458128)) (node (lf 7047094343) (lf 7674476113383164837896) (lf 7047094343) (lf 7047094343)) (lf 1941709) (lf 94567328989228))) (node (node (node (lf 319495) (lf 1117010364661170262) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 9150593965840568942644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486509076) (lf 7969759128750899150860) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195139)) (node (node (lf 1204243) (lf 8265096191712208519192) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 131953878499386) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905638552) (lf 7969759141945038684196) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227975)) (node (node (lf 84122774184073) (lf 105563585773596) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691405487) (lf 14227947604) (lf 106115691405487) (lf 106115691405487)) (lf 108203214782563847118798918) (lf 136348770959367)) (node (node (lf 1315075282931302404) (lf 9150539918246993887276) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12101532535098593280008) (lf 8559964864919107715080) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 62129856913457) (lf 98965375500340))) (node (node (node (lf 1155211) (lf 131950724382826) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 8265006136212335362102) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 8781397857995132813332) (lf 119311441748167) (lf 119311441748167)) (lf 3162391)) (node (node (lf 86321931657363) (lf 1080947480969691160) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 8265105220901695832128) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810589) (lf 7453376409769309945894) (lf 1810589) (lf 1810589)) (lf 3490133)) (node (node (lf 837755303000948874) (lf 131951865233436) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13356277955) (lf 9150666047623862812768) (lf 13356277955) (lf 13356277955)) (lf 9076843046387410583718) (lf 1080947482513244184)) (node (node (lf 10846928735012479320070) (lf 136350985551916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 7674701293364533772296) (lf 114912724082885) (lf 114912724082885)) (lf 974965) (lf 1008906381418037302)))) (node (node (node (node (lf 1597573) (lf 105562445267008) (lf 1597573) (lf 1597573)) (node (lf 15637717129) (lf 7822284277342989189172) (lf 15637717129) (lf 15637717129)) (node (lf 1712209) (lf 8781623031379431981064) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 253963) (lf 7896017195049270280216) (lf 253963) (lf 253963)) (node (lf 12953460909) (lf 8486466144289054965814) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603545) (lf 7305676347593705472022) (lf 48934106603545) (lf 48934106603545)) (lf 3326247)) (node (node (lf 7822230220957885309060) (lf 8264952078723155656732) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638710399019) (lf 116561923440716) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321425) (lf 7969885257028256448574) (lf 15101321425) (lf 15101321425)) (lf 3285391)) (node (node (lf 15100780697) (lf 8855256905078282829868) (lf 15100780697) (lf 15100780697)) (node (lf 6912925767) (lf 765696606900404250) (lf 6912925767) (lf 6912925767)) (lf 109412288176133265261609034) (lf 10470121500))) (node (node (node (lf 9463472261) (lf 116557561544788) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 8265096207105371308084) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745107) (lf 8781316788803793485836) (lf 1745107) (lf 1745107)) (lf 16712122584)) (node (node (lf 5435957257) (lf 7527136356769936703512) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 7822284280641524072506) (lf 12148170915) (lf 12148170915)) (node (lf 8120901657) (lf 7969930271034297679894) (lf 8120901657) (lf 8120901657)) (lf 3277113)) (node (node (lf 7896026202252887867526) (lf 7822257242551085383708) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 963886875604074580) (lf 4362575925) (lf 4362575925)) (node (lf 15637979301) (lf 8560199086184591867974) (lf 15637979301) (lf 15637979301)) (lf 3473785)) (node (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 7047012361) (lf 7010429355525432049672) (lf 7047012361) (lf 7047012361)) (lf 62129856929895) (lf 819754097288069172))) (node (node (node (lf 1368199) (lf 1035951068926492768) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 7674701295563557027852) (lf 121510330671253) (lf 121510330671253)) (lf 3514795)) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (node (lf 99517749035156) (lf 8486421113790339317824) (lf 99517749035156) (lf 99517749035156)) (node (lf 1117015867454554264) (lf 7674701308757696561188) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3457353)) (node (node (lf 14563877013) (lf 8855392004271011168284) (lf 14563877013) (lf 14563877013)) (node (lf 105565935583406) (lf 1008923971389489238) (lf 105565935583406) (lf 105565935583406)) (lf 135805324288199) (lf 810731505138958360)) (node (node (lf 1351843) (lf 1008900881645305900) (lf 1351843) (lf 1351843)) (node (lf 12175328513094859710474) (lf 7010510420318724866056) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 13577312605488510992432) (lf 1116991672963498036))) (node (node (node (lf 42333143932933) (lf 16107266160) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226795) (lf 105565330604086) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415303) (lf 7674728321559367811092) (lf 135804250415303) (lf 135804250415303)) (lf 3293463)) (node (node (lf 117108525670547) (lf 136349643374616) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 9150548936441364922432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 8781559997477323096102) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 10478020865789331144716) (lf 7084360466799689891884) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624729795) (lf 1117019159479009382) (lf 13624729795) (lf 13624729795)) (lf 66528037642343) (lf 10201686040)) (node (node (lf 12282290339) (lf 7822239241346715402292) (lf 12282290339) (lf 12282290339)) (node (lf 114912724033677) (lf 7305793433487435923464) (lf 114912724033677) (lf 114912724033677)) (lf 679987) (lf 1080963975187660854))))))
set_option maxRecDepth 524288 in
private def p25860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ea098c055026104b602a812c825f0154097412980aa04a21edc07507b50f7e03a83de85af185416b44558c26115222bc61308ad114e309845287c301d41f043238c8e0c8a193c647064d0c96323832488a3184c22846ff8e7a1bfa374c74b0e911b4e3a586e88d131d2c34446938e6e1a4a335c7430cd51b1636986c48d731b4c35c468f8da61a3a385c70d0e151bde38686f68ddb1c3437646e18e1a1b82346c70d0d191c6e396871a8e231cb438846eb8e5a1baa36fc72d0dbd1c563aa87148e1f1d5438746cf8d9e1c8a389c6cf0e251c0e38187208e031c7c38046bf8e3e1afa348c7450d21193e3a9864e8e9f1d4432747498e92193a39ac74f0c9d180639a86009cbb0c840c8826b069d378e02b8de29bf7036402a8dfa9ba7189c6e94daf80f636ba72dc0cf086d36060698d80813301dc04c409580ee02526b2c05f1ac90f9603e83e4841b017c106424580f6091211fc07b047d090603d8240848701ec12143a780c20e9a09dc05d0275050602e8140828701740a1409380ee024a048c0770121025e03b8096827f017409f413d80ba04f20bbc07902ed0ea603083a88c77189431d4e5986fe363a72bc0451b0d357e02f8d5e9cab00fc061806a9c830a1c05946a18d4208e26f9c5b70ca5055602e81551be51aa639686a88d5b017472046a38d5a1a8a729c02300620e9a728c525086d393e28e81b09c9b14740d943ab80c20eaa725c50d1c93111427646cd8e061b32399c0bd0e65391e17486688dcf1b3c3734e45826603aa721c0451ae538be02b8e2e8ce3032c03540a78ce2029a720c159027538fe06680b29c7b03540594e3b853a02ca71cc0791b2938de15080b29c6b14742484e3381a238a26f6c3751bd91b2e36580a69bc709a46f146d58daa1b8e3a286e29c6301ec13a80b29c5f0b940fe4e2d855202ca715c0d1036137f615685f48257029c6fe812a9c53017c13b80b29c4f03440594e2585d619a2711c2eb1c2937d605a80b29be3143c28346758cea029a6f6c59d07c119ae33580a69bcb37940fc4733829219a234ec74b0e66180233fc05300760192334c0530cce1c0c34e81f7001e00146f8466780a6199c33f86688d9737b40fd46578e3e1b2a00ac015014e37d432b4e2184f6174270fc05d08fa04f236dc6cf0db519b633680a69bef0c840538df702d1387613d85ec846f0c8411b4e1b80e608da70cc64f0e721d2c3a4465f8cbe1bda39dc73d0e7519ce33980a68de31d2c3784d9982060b72350c6a11b320a326eec0c51bb91d1e3a3864e9c17030c7054e17837e15540fe46998e6e1a62331c7370cc5385602a80a71bfa04c2360c7550d8137860698525036d0a4635186ad052135a66f082908e6318043278d690e611d363a6864e9c0b01cc02b81bf1c0a08e434b8e138e8a1a8a6f6cded0d31384602b8e049c1f165c2f74e0d83ca095a705c077007e0242704c05d016519be33780a68daf1cdc36b4e078d3a1c0c36c4e05837e07e2701c37508de0e826cac0d3016519ee0a48dde8cb301046ca465580aa02f40a480a70cd619bc32a86590cc219ec334c065000604a2041c083051a19a4356c7450d59380603e80b28d631ac40534dff8e6e19ea6fec67b1bdb1cdc33746b18ce2364c094465b8cb61ac26eec0770312377233bc7430ced377e03280a71bbe1982343c71f0d0d1a566f686949bf7063c094406b80b601aa6fcc7430d291a0e3a286829bef1a0c6fac7450cd937ae0538deb0ce537ce06d813a8cfb19f438f869a9be304a40328def8cee37b63a186609bd707dc6f4c65b0d39379e14182fe8e2f1d2c38b4de58d3a029c32d86729bc706fc0fb4de1814e1aac6efc7430cd5377602380909bb7166431e472b8bbe197632e872a9bb3107c2004dd783d20b6a6d6c4b9084e16146d64dd589fe11826e9c4c30c7d07360e581cd0c1d197e32f87409ba304dc17f4dcf8c32160c31b46b58e721d2c35a4dcd82063702238c61f073e11c26e0c2bb05b9145e32785171b821d226e5c6290c7d37260e280349b8f189c265863e9b8b0af416e4dc38de237063a587069b7f10f42628dbd8a0204142314dbb857a36e608582dc9b6f13d4329468b8d161bce39e86f28b1f163c6dac6250c7918ee2c7863a9b671bbc37dc7550df536c61978331059208fa35bc73d0d6d36be13e823e9b5b18dc289873b0e7a1c226d5c5430ca211826d4c613093610ec2284da7803600c41cd4da5865e0ccc6d1c07b038609fc11f4da1890e120c0754d9f89f606c26cecd9d182e0edc6064d9d9b2e306c1dd8c0a9b370a4434a8d998e861aaa363c7430d8d365e1e683b518210e9603083a70c560e926cac05b019605740354d938e3e19f26c8c3a70abf15642af860e838f0af416d41c5838a071c3074d8f80c20e926c6c27b0165362e27d84069b13032c0ac81b09b0f032c02d816300d536160af84de9b07036c08b4d818a3e10da6bfc0d10561124e13d85ce891b124c302848c9afb148c3294d7b83d2152a6bcc48f091a18ac6bbc06106ee0e9a6bac05b074d35ce02d80cf00d535c622384490c1a35be16d8d6d83e6078401a4d6b8a06194a6b4c7550e8d359e27d86529acb15b46af4d638882110c01a4d618b5a0a2c2f04d5f839209f41064d5d894e12e457b4d5b894e12e454e46378c2218da6acc423084e2c9a6abc39f07a9) (q (ReplayFast.packedGroup 6 0x1dae3b5830d0fe120c62d488308f2f01f403c84f30f2d333e21d849f08a511ce3118127093e03c42398db308a531e635c86f88f2f10fc2764435886a00a409d81430f2e132c44147978052050c21a879698971cd432e85dc973f191c03d8079064e2e7c73042598b6a0962395c72b0e691e5e76e8882886b3d1479a8f530f2e1e7c21a8c4b199e055463c4ccf8f3e0cf4308864702aa3d7443d8f550c9e1b1419382310f79312e3cb834b1896332e156836e98f300a40a1807d00f231e2625cf3518961e5a21ac7971ea63cd421a8f6318973d44404443580ee3d4c328807b04b23d9403d807d015e1734014814300ee01e42228e9309ea13bc7ab843508fa333c6258ccb19a633442ce83eb10613d9601481431e6a3d147a987970f3e01f403c815518f33d5c63c844508fa13ba7abc07d1d2613cc4358f33895e212238ac7150b411e5e7a98f451e6a3d5c79986510c2201dc03d87970f020a7c12c47978f120ae40e887969ec7194403b807b054e09620e8c64706760742799cf571ea63cd405783631e653d862d285ab10613d7e3d085a90fad3d767ae88770b5a1eda7aec5a50b521ee2799cf331eba0dbc14f82ad1ebe0c1c7a587a49ebf1f6c2d687a09ebb3ccc19e86110c8e00a409d814303561d3c3858f5d060e1f8a7aec07d00f21fdc22284ef09e614147a085149eb7191c0e84f5983c6096a7abcf450052050c054807d1d2606d27aac2b305720adc16e87c09ea700a47a3814298f301dc03d832118ae05ec63c4f51869a20a27a7c57d1e9b07a41144f4b8b521ff27a4c437080d3d1e03e80791c913d167a1807700f219440aa818c9e8713dc3294f418fe212bc3fb4f3f900a209479ec3030fbd3cee32f84529e730c0c3e14eb19d621d3279bcedf08a13cd63f28029028604ec6e38811060e1f0c799c1551d8939ae09b843d08c235dc24841d18b5208c473541cf839e074430746d580e6098433943e188260dd41d086d507c13cc628e850c886b035421a4f2f882e0dd42aa83a09e5b03640954f2b84de06643374f29820e0b820a5c14b025d144628885069e4f0cac0bb4f258bd610ca78ec05d1e393c8e1f583e918613c8632e873e9e3f30e40a58c229e3b01842464f1b81a6031461b4c7784c6099c63b4f198ada083278bc70b0e9d170e2ce85c29e2b01ec13f80b29e2713dc0c6412b80aa04aa788c24b037e386a787c05100693c362998f0b8c5a183a784c261051a1a8c70d423984c206f412482389e0f17641494f0588f20ea2781c32b04fe0d6a780c18b0ca53bfe1aa82c306593bf650d8345136924fe49f8343157d3bee21d849908a53be627c86529def13e42304ef58c523aa2779c44509d1047e06e81768233047c00d81188d171a2c2294ef183de0b6a777c43f08c13bb61bf83a69dd716e43294ee98b6217d2773c7350cba1782772c37907353b8e2ca86429dc3182c2a44edf8dee1d3a76ec6270c7d3b6e279843f08c53b6615e83329daf10fc2334ed583de0b7a769c2bd05bd3b460f782e09d9f0e4c2334ecd844a0a142e84ecb8c5e1252764c62f05f93b1e15685ee9d8b07a4170437b8c1215142a1805106f60e6a761c43d08c53b061c985489d7f18bc09b82fc9d7b13c43294ebb8d1a1d3a75cc52f0a853ade3178137098a123a75ac17309d13ace29880349d631bcc2294e9583de071a3a3c5311d291c5638a87469d5f10fc2734e2d853238b2756c1a301653aae2d886529d53165431e4ea79c3218da38cc73b0e313a9614f836e9d47015c36c86d71bd219bc00581f89d4301d420b866a9d3f13d427646018e221802666c04b01250d4e19083529927324c0c78e9e99273a84649819719993a860ca81910332325274fc193032232a201fc03f01253a7607186ac9d37038c0bb4e99815a173274bc2b10bca08a274ac52f00693a4e22284f10a16139a6f5c0dd030605da148c249037a0a422b4c07100ae09bc0c88dea8ac7158c2b4860e9d2314043294e8f87060e043074df780e609ac6fb4e8d9bca0e6a745c43d08c13a2615d82da9d0f140c6f94e8585d2378a741c311103d3a061728de28bd317a43294e7f89fe194a73ec321032205a273dc35f06c20b0c1994e3d84f238f273cc5b31ad539de08b811f01be0b6a73ac0cd00d539ce028839a9ce315341d34e6f827a00c46c74e6d803601aa735ce61064539a61bb8d8e9ccf098c2a885d70b810c5e18b8de29bf70ba46fd4d8b8b6e362a732c4871b1d398e2f386529cc31b043a34e5f86ee11e46c74e1786ee0e6a6cdc2630aa2175c6cd81f89c0b11bc098475386ee0eaa352c7530d49380e06d813a862f1a6c35f83168523098414882388d4301cc12481bd0d4137b602186709bcb0df41bd860e9b3f01946f78dfa9b3b1d3c38585129b2f034c2184d91871611423aac04300d51d4e34c8de2860304f431782fa85f30be430383008ea318d418c46a184c21a82041c06f01051d2e02b8de48d97015c365474980c236423a2c04100d508de03982368e8701d46f64509883a142239ec0591c2d1cde20a8e028e5b15f46ce47238a06367a390c0611c791c7e1348e048e1b0f3c6cb406580a601922d0c6450b41167e322859e82d301c40b441f780ae07da11cc073047105ae038816a82db01c40b643dd80ea0f721d0c059074107f602b81fc83f3015c0fc41fb80ae) (ReplayFast.packedGroup 6 0x32e665c84a90976212a65cc76f09421db23fcc06100ba10f42484723896a12ec41d47058c4e14322e7c7050c7e1c1439180ab0c4a18a4321859b086e173c65c87f89a03111424847239dba1432382c7230e0933060fe867d02611c8e286847b1bb51c163918705015633042188e7f19fb02ac21b85b30861330602e805b19811c8e02d8705028a017426b86270c7a3304055843708621c8c7314cc19982052460c45cf8a9a02c4055806100be10dc2e78d011a8a15546aa47058b321c1265cc05f00ba3642382c77d0996134424b8c471b6a32e438287f89973132c2868cb90c7a1894439839f10b132e6030805f00ba32e41748cfc988f18a431e4759988e1d623b9c773073e1db2772c5b903de398677082da9c8f017c02e82bb05fd1c163fa87f30e0a1fba6fec52d0aed1c1621d84710a261bec3824d919a020ba46604d8b81e63bea677c2630e9533a60a48e4699a306ec667c27103f1222644588890622221a664c0ad0ba132a61b382929947063c06c8130993b0e1c3074c9584d207f2635c195026131561c383e498a70c4452647598eb21da407a875c988f311c3c180f30f1d311e07880ef0f95310e02e813d005202ca620c6190c6d2e7e21e8b958c5e183a42fc44509ce3bb424a483f869220fa42ec5450a860144772483f8b5e020439a86eb07e920c6317848a90570b0408082de8b3f16fc295859e8ffb133c76d404b809602623fbc17b00ee01ec3fb829f04a91fde0f2817a8fe305ec239c07700f616e47ac432789a218fa0bdc81510120c9c0bd81a508e61e7a3ebc23110f51eae03e80771b1511ce3cb84f10d8a01f403c84eb09da2174424850508721814239863f09a61dfa3c8c0f1199d1e3667482e9193905ee0bd88828c4713fc6f9432782f6220c19386231bb51dd621185dc8c47189c42e4327864e1dd4311469d8d3a311c1f48c428d3b0fac1f68cb28c470c9c404846b0c4610d405783630a1a067434e4623815e00ac10686231b691a7603d80790d3a1e34190877f024e328a3c6cca905d233ba34ecc9505d23322311c0af0056164c106432788d62024323807d00f21e5c3fb863d0c7e125c19384eb09da141421c860d0d3a188c3da87810f5e1eac3c6833d0c261edc2128d9c8c4718f431f869d015201dc03d84310c461e4441e882b010210844188c548c471a743c4833b0c8e1f5c311469d815201f403b85b70b2a3d22311c613092e188c15c86470b16217c23886fd0d3a14ac43043278f2e01dc016801900f613d41cd83270f6a1e5441e882f07160204629823110c11e362ca87b8864f13d423587f70c7e125c3cb88090c8e0c9c3c087af0f560cf4309843b0f6e1d3c37b8d90864f13d423587f70c7e125c3cb86230572191c21a80a900ee01ec19d87890f1a1fc430687d70f2220fc0408231172a0c9a3ebc6131dbe1f5a3c6c4f50f120cec3cb86471056184c3a786f70f1a3bea3f8c07900fa13bc28284f50f120cec31f87970c8e01dc03d87f10f2202043fe8b95106308c441f47fd892e1d3c38584210a251fc627a87890c7e125c014802b0c2610ec398874f0a521bdc3078efb059a03b43f847f780fa01e4302850d09dd1fc627a878900fa01e416e860d09de14143b5478d8c8e0cec30984f50f121d3c385878d01ea3d4c3e447d78876126477d845101da0b743eb80f507161e323ebc38b0f911dae78b85148d8b131c76e417b82f62022227c4fb19a105ee3cb87bd089e10d4362879f10f608c42d482b90676184403b8029003201ec0e88b9f10d60b9c620817b18d61d6e0d581168d8b06740d287f7061a1dc2227c7bd089e1b143b5875b033a113c3cf475b8fae0c343ad47d780ee01e4280818d02220c34183875e8ed71b143eb819d0ed612bc7ab870b0a2a141403e8079061a0c1c3af84eb03163b123ebc6c50f2212bc7ab870b0fae12bc03e80790a2a141427547d78f2212bc7ab870b0c3a0cec30886470ca213d43c685af0dd21ce431b857d0a32107c2128dfd0f351e262d788308d8b143c19d86110c8e3d2c3c486c51e821d3c38585150eeb141427b807d00f213aa362c07700f214040c6819d02221d8c18987c0889f113c36287970fe11b1622787bd086a143c30880a900ee01ec3ba86c5107d1dd618683070ffa1f5c3ba8ca182163b123fec50f0c2202a403b807b0d8b12e4193444f8f7a10d422743278676191c2d48e61064d113e2578f570dee113c0bc807d00ee00a400c807b00f21b1416780f5023a114c21c83070ffa08c474f8c2b01021fb2362c4af0676184432386c50afa328430e86370e721ba42cb8f5c994318447a5858d0dd21fec39c8dce8d8b12bc7ab86f7067618443238f630c9e1b1465087c11d8a07a407682db08ae182c1c48546994301f403d850f0c2202a403b8079064e1f5c7aa81e90ca20b6c30684ec864f0ae40bc833b0462074419382e7188232840bd8c6b02be06c27aac7d71eaa07a47b2c60b05b53d8e2d185af1eba3d7c41882ad1af6194c1fd85f49eaf0cec308864700fa01e43a0874f0b463d2c2d785a90c3a20c431b83070afa3d543048e9e9eab1f5c0f485449ea701f403c80ed05ba1454306850509dd33462d98cd08f6f169c3db4f5183ca095212cc07700f60a9c12c4f4589f213047614f35882e1714381867299a7193c347817e99a301f403b8429080d))) (q (ReplayFast.packedGroup 6 0xc145455063860e2a0a830c53103be151282fc5b10a5a16242a1505d8c322cba82dc62b0c1d416624b8462a0af0b0c314860ea0ab0b0c19a5023a04624041a0891aa0a70cfc1a38345120d41462948542a09f03b416b504d945a0c54454504b860e268a824c2d10e61411e1888b08a08b02040c0504381e222a2293c4fb0a4d0e1e2d88db7070d410639f87110aad40fe30c8a049d67152c2a283971d6540461aa8cca9c3b38742fa4e218b2e17d2043ce210be9009627a901102e63ea427486090c1a3694197854904fe0e5c11f8087004a3c5281ec2c30c5a0bfa81dc1d50a8940e626586270c8135562ca8d549e6f184c79b419b9dfe0d548194087810e066c0c650378622264a293c4290a4d40d621485ec9c770abc71d50339b5e3e8a818c6b705ad40be1838a9a8093012404c502d86222b6a815c6070c793ea627b8fa8993b0c1c55b4385870a32721c3c38707c940a618889c4a04f165c2f650258b52169c4c0502386920d0c4bf5021867e0d144dc501f883e17d280ec2c306aa0cba1f9c0810e9e1bb41f94387870e0de4803c5970a853fee1cd85489fdf3fbc522900715e53fbe7fd8feea0370c0c55550198546383280bc61b160140561818a8aa02714b42c48544a02311340ba84e8925b0c1c496500f86aa0dba806cedf08ad402e07a8eb09e1b0b0c786500986fe0f92803c303153120c6418848ca00b0c4c46250038b3e1c642bf50018c6e3ffe30d861d15453fce454830d14153f4607d8e4496233fcc588482381ba04523e2c7c51fa2208c18387e69ffb0cfc19c8ac291830c4418988c09ff70c441838a729ff30c4c18888ca9fef2c6418788fe9feb0a7c12e4ff3861e23e27f8c30b14493fbe50f830b13fd3f8e7f18a228337066c08d448b8c56122a7f6c311162515fe2bf8c409fd7161431b4fe98a5a16342b84fe786222bb27f2c0d3086d3f8e1858a029fc30d1c19f89549fbb24941a18a2a8b17162c2968fdc9fbf109c78b4fdd8c4a15c27edc347067e255a7ecc0f501e622327ebc03505961cb6224860e8e1b1cb43864fd586222bba7e9c4af08ad0a96152825c9fa30c4418188029f9f0e7c2ab4fcd8c6e186c5284fc38b4a3f0a53dc31114f53f2e1888afa9f93249c1a18a2c83e30e5c0f885489f8f18443098a449f8b0c44575494f868e0cfc4a74fb19f62283419e891a9f87109c7734fc189422cfa7dfc2a706dd3ef60e4827d04893eee06e811c9f7328a4504830b14c53ede07a87ef908a0c1c3f74fb586720d1c19f893c94f70c1c53d4fb38c3a282a50ac6470c8a28523e2c7c50fba0c2c3df4fb186860cdc48c4faf8616282a7b4c64514c137de0c88df6810702e40414ca984ca32a2783c0c11e0d3cae02b8f2a8a23103c2884e6b898a39aa1a9c26b06a51cce13187329ea7107c7a94f4b877e3d2a7b3cf671ed13c9606a8f24846f09ac11b474388261d0a284c1990a111cf6136873c8e6f016439b4fa589e63e922cfc5a50b3d3c661428f188edf130c3b747b78b5e1eda7d6c64710293eae2c883a69d6b0f9401983851d6a090a7d4c17309d218341994fa78c2a191c19c87349f4b05cc7c64fa385860bea418c83102a9164e2c98db49f43182c2bb469583f61a540324f9f8c1a0bfa7cec0c9012d3e6e14085ca9f3306ec0fb4c95837e32524a6c04d023924fe49f8337067a253244cc315062222627cbc9d30b5a2d4a7cac347069226327c9c4f908c53e4630f861b170d05460a88bbc9ec718bc31683aa9ea70ee47bc472d9ea61cb2386cf5318361c3460e4f539ec63d4a7c7c67d025d030e0dd826f03ed00fe061803e9f1b10fc2744f8b8c1e37947c4c53500693e1e45c88a9060e23fa7c2c33306c53e0e2ad83a69b5f07246d74f8184de0b9436541cd80fa017417b82f1039a183c1c380349eff07041064c73837607dc0ec86910d2d212e5e3814918e5127e24f84a509562d2a41dc04500d520de425883b094620da425c4af093a212a667c555199d3df627f8466887310e424a4f7b837633ba1fcc02707f20f9278bcf170a313c0e1718f029ef33de41e283cb1a8d3de669883d11a693dde013801709ea116c1cd440789ea101a60ac027002e13e460a4f758a863dce30484669ee3137c26e84ff087a119a7b7c06100b63dbc5ff8c0b078630427b7cf4b180e0eb460d4f6d875a2f4a7a5c3b71e95197e32f86368af315e41ea46e1804e005c1cd815f0dc13dae3068607092919ae05e82630cd604ac330800300c93da67b48d3307a634d27b4c3c9079635227b3c3b3077e0ef469e4f63877a0ee41df8d509eb306fc3a54e1184d238427abc0ab07fa16c42194e6b8c5e39aa60ac4fb0735004600883a08dc31174370845d1ea92ede60a83ed176d3d5601380170b6e0e6a7a9cf53079e0f446a44f539a860f4c6a34f4b8762300a796c52d0a893b3e304860309211b8601180171ad6045a2bcc6e10e8115d62bc86030ae9398e27f8ec29b2310f427f8ece8feb063c79647059cc61fd22e7c5cf0b3218f43828d909e8316c42a14e7f828e2f3a5e0c06117820ee41e28c7a9783018402d8bc3075a2f02731c4270ffd3646030805b1842352c1e88c0e98430ee41db8c209aab189c31e4cb988761142391c7230c4e32e23b7c6270ff11c8e3b78cb90ff21c8a3b7c76f19721fe425687689a03018402e8d010a19) (q (ReplayFast.packedGroup 6 0x447e16382faa23b13dc27351158842445288dc05d06be0be288cc4b3148d445e30c8b66a22b0e2c2568d38a197432c57a5113a1561f82886c357016532ce2538b00937726ec4c148d9a21a2362657ccb3096a32ba46ac4b3097e2352888c4a7097e2242887c4a715d1443625a849b11c92cfe315857291b32cfc25488d899672d0c25488dc995f126c4744bcd99662f341dc8caea21704ec24850178c6e0c4480b51098c362dba883c61d1575441627e8652a20702b41b04ff79fee299a880c6070c7d29ee11587550449289e13c8360940f289c1858311140d289e53d8a26a1ff0c4453250fd8c363a9a87dc64516ad43e6578830b152d3f3e2df8fcea1ef2bd45238303153543d61878a44a1e7134c31f50f18a02118a877c30f11d93e26315860f0a663e22876c4a7149143ae18a88a0a1d30e3423350b38c563e2a4ddc31113753ebe7d78307062229fa4e5c9cb2165432e1888a46a0e7299c58c83031579405680a8ae4a08f18bc6e8501ba036295a80ad0151471130e261864093eb27d48394fc581da075416f4d37820a13442314c6180c202ca28bce8f075511ee1c58d391a6e0fac63040259d0e411c23d80250a2e05cc86584f70a1a189c6e384450c1e13b41658fc4a08f05cc82348db861a236a873c72f0a2537661ec8dd8a12b07a42a35075857a375a825c4470c1d1cae145872aa08f0af46d281c6a05b18f4321862709ad3f161f2801f02360632397c70b0e5d35861cd85468e4b0a2c2ef470f8e1e1c924e9c4231ac1145e28b8a6713a611ec0b98e871f8a145c0128505205a407484a8a64a05b14147e389c921663da45238fd5895e1daa4e9ca590a2f3a1c23d8fc5004a14144e98b7b0a2e0d144fb4517a042185428b49d388f605cc4e980250a0a40747438fc51faa40b41a2904aa05b05cc80e8615139211ec81784af205a19143b5502d82e6407464e4fd582e6274c80e908693a718544e990751faa3a1c23d8fc5004a4084282851793de2e3c59d84250a2d40863228b8c9fab274c5bd4fc589ee3aaa589c61b0cbe36a2573c38b1b51274e23d80250a0a3a1c4e99047095e3f144e489cb06222c4c5738b170716191486f8dac804b05cc27b802509d53f160b990cb09ee439a4e9c61502e6432c27b847b13a640847e290e71faa191439a865d205a276457a8b5b084216146b050e78b62165c8734fc588f63f12873c85d06f613b2812c52d0a8d2c6e2d89012950f16c42a54a35946a16bc2d3899c946b2a1c2d4899493a728d42d785a713a528d658d85a9138d26268128a35131106360c680c50129439600e80330735438e0228226a1c30e2c82e50df8bf63cda785c52d1e1543762cb81eb0a95436e1c78548a1b341d451583411319435e25a90c49f2f3e5c2d285a913a943562d68ea6a1a7187430c8a92a1a314c40ef8548a19f12e45a650cd895a2aaa6bcc1551af1432e305853120e1432625c8aea947f28fc52b84ad148928fe25c84b3147d431e2598a90a18b23b425688dc9e9301dc03e80a91e91430e21d8f36a17701e401090ae967b2cf425684b9217542f6164832c893f2cf425684b911ba127c5a14b3d967a12cc85e4b3d967a129c5a550c19b1e15d285fc05d00b6059285ec49b16c142ee2508b42a16b187430c8ab2a11f016c02f822a88f711ec280843f02e6429c27650798c221ba22d0c52b0b7e16827d2c61d1d4d22ce230907908cd11ee4598501087e3e940b9846108ce1414088850d211e11ec85090710c160b0c80390b514b142e62bb8571216f08142e650b594ca299c84ad095141542ce5168341131d42c62c28a54946b16bc51a50af865e0cc403d82c8a15b01e403d8330a14702a40db48e1897e129c47042c985920b2c01a509f80f201dc0c6507fa0fe22bc1878a76a11309d411f507f86060c1446249f5867e41fa459c501087e3e940b9850509da14342358dbf214e423c2308467092e11ec07f810f214241c430582c3200e428c459909f11fd22ce4f88797215600d41f188b30c8a42241a289f51346425630e8daca113422484a50ab860e201a854c803060a1de2459c307062622ca803c5b1200d429e1c990a586f20f9283bc30720ed428e477831316f5428616485310c1d27c64f885a90b4a27d284fc305157942762be8db4a1370c4c44b50898c2a18cc8449099884a3c5a84bc3131f0d425618988d293970cfc1a289c4939327242d385a90b4a272a842d0850b5216944f949ef93de169c2d489cc93df27bc2d78b32a12716a42d2899ea12318b4103852d0b1a15ca7d1c3551f4527862d285a913c1423e21e84c308c1423680d8307062229da845cd8f0aed40a681489f6a1132aec5c78b6f061a36fc47e5087860e2ab283bc313115d40ce14285cc9f530b0c83b4eb586aa3bfc317903287e3109404083f0804b13dc7d48eb50b6e0092842cb890b5a27ba4f8c9f117152cc601a82c91f1527b6210883e9393272459885af13d927c62d689f0939316ac2d689c8a107187455b50818c323a9a464c313119141fe1a289bca0fb2ab41818b08a0f70d144895079820a137283bd033065941d619f8345138514d631685350c1d406e80d8b0691470c544515073930a0d04511507186660cbc837c27f047d41b61858d5a9f5f3ebc516506b85862e7a834c4971d4f18447535067879a0f1c1dd8d30a0cb) (ReplayFast.packedGroup 6 0xd1c07a8efb0df21a3c0be8181016e2ef42378bc2816f018402e80b7007231d4637839f0b2621ca63ac06100be11bc63a82e91b3d1296013886900ba016c65b8165235e46dc3be84a5109546de31f8854a35f017402d8165235e1db425e884aa35f017402d81650946212c3be4cb7996e1f8401391af0efa0c4c18288811b96201a8d7c4f30a1a10fc27480ab00be008c0828177036a0c9c7d190ab110132de3f0850d004e017c02e8023002e047408d819d0306062c41384e90606183417f8806804f32dc4408027104e18a43f08303100d32de013882706221f82013c0270fc232dc8d783130ef946be85580231eee0d540ce8176804f46bc2868605004e13a427784f507c93dde02f805d05f13dbe1fc846699fb0c1c1898760864b0adc19c832499f721a426c88471df603d40ce879c996f32dc3f04ced85ce33b265bccb7110233ec31c806100b63ddc3298cfd1eaa3dbc7bc8f531e9646b61d98d3a9eef180c3288f770a8533ee314880700ba016c0118017060a46b43be4cb7a35e2204434806100be01743148625100e0c14439877d10b20e7c25084d119f60ba465b51b589e6194a8d9c023002e46b28d7c627235e22028d8c0f508ad46be3f0862f215546b60b2819d023946ae3038dd69c8f18bc72351a983d2088a8d3c05f00ba45c6305860305fd437627984e69fc30aec6eb4fdb8b32311a79dcf3b0c6d21962da82a70bdd2116049825c893311ac41b8845093221927e4cfdb1f913f767f08fdc9e0f099c783435383220d4a399c2e90e65131e31384c69a6f140469b50538b624372811d053204507c62dd81f09d8316dc76050f389e245c2777c4f31ddd3cd631490f29d2f01d479a46b180aa1ac2370c27b1d2d101622e86e0880710143288402a34b0b9406151a384ca19cc32d8ca89e5f15547978e0703f5199634d866500ca00140fc47f580e21fd2320c0431b91131e2638640a34307bc12e519f809e0e6a8cec14323370b0416e51998b62165c2a25051899e3e4a1b5c34105160daa398c647067a1ba2168c74d0de6114c79b82d1071241443984b33896612e45a342a5854a2e242d58b32854b16942d38b36852f097412d82970489021604282a482e316c42cb817103d23d928a9c07700fa10227b3cf67180a454c60e5197827246261d38490a2f718b4103916b82720bfa8a1d139228542ee09982fea02701e403e916a9cf7181430380ea9cf316c41cb90dc82e339e40b847c580f201ec0578e7b217505c62d8859702e207941519013231105c68b181708bdb14b485941718b62165c2f6885d231e41848bd80250f8a1e5c0b851698ef6209418787de8ebf0c54188875ea16718b4103908a8f8b44f43e2485d8a5e0e442a145ed8b62165c830837b0bda417c809852d230607ac42e9105073600b48c38da7004a0b34859911d8a1a4472846cb7109362d722f6d1630b62165c2f691689fc742347f145ed8b62165c157829d0bd9465601680b2a327152c2a2852f07354646022822d045209dc1578017003202ca8c7c5b1073243723b8c4b9097e1dc28c6c2f9041e15148c5c60b0c060bf20e9c53103be07fc0e95189a20a45a28bbc4f722ed15ae2b5860ea30f005c013839aa30b080c2e851838b2e16c4809852d040e45f40f58e16a3030d7c897517f86be3b228bec62d0aed433686390cca2f70ab40d0914ea1af0e6486b51798a02427c08290a2a2ef3d1c0b8c171006917b621885d10bd945568aa8b1898b714c462d51758586411a825c62f2095445e07b8e4485333e4488b41f384b6097414c824481fb07cc07e5173866e25f2887c4b3221d45c62858ef2a2df160c52f51638b6244127fdc39f16e12b56323864515a9341e1c8844108cd336e2d785a915c11cb6315872c99af01e403d833298b716c47fd4c5780fa458a626cc4d1a0e316c1268cda989b3134124824f18ad3136626824b19ad45b689c8b94a18309d41204b95888a2e5259fcb3f218145ae72584eaa2d3453c66485eea2cf33248a74bd58386090a425c84b029e051c5ea516581c604ea8b1c37900692b1625c84b3158926ae1a283391355458619d8339131d3fee00e80331ff5457e13f8244a2bb183416e515b88ce3d1423486050c1a110c6b184cf038204f417f51598c121522863c4b9218d3f1e30a8fc69a03340478e5157850e1742688c39f1a21354e6a989f6a2ab2b641a68abc86030c0417c5153876230320b8c4f7089a05c48a8c3e509d9453e21885f481fb35b489f80fca29b18b489c860ea2970ddc89f48e1897223828a4c43f2239451e17f80e70c1d4516056835e9aa72e341188ad881fb03f416e4d4b9a9630846a951438c5e1cb27b2cf650a89450607e8034a27f0afc1608034a1af0e4486b5139858a44e289ec05f0162446a89dc9e3095a275a89cc2c700692f5e5eb846f182119ae02b866aa1af044489b50c5884214625a5d0d7218a12ec5a5513790560b7c15f8034a26b211c24c8858a26718bc22482c70c1d44c651f8311225944ae89590cf8966433a897c13705f1413608182e09fef44bc8268ff6a25f233458c831314594136188904ca19b433454c512da1922bcc2568b06a19312cc864512b96ba12b45bd5129a16a18da893c4231aad22f61a688bca24b013c1cd811b05763792891ca7f062a22e2890c4211671037e06f80e10c1d)))) (q (q (ReplayFast.packedGroup 6 0xc543b14757861a0c2c3b3458b89ee02bc2bb81a5005a00643e2835f00f201f4276860d0c0a00a47a3813d05f915de27b90128a9f0c1440243db805a363a00ac883002a00b484e83a682d716ec6b5401582d63f8400a40639db21fc200ac0af02d60f6c015820d002a018c7a743db8afa36d444143358c0e182c2b84333853e478a198c207045508d604083f482d7220c2be816b105215f40b580d9046a1f8a06cc0af00f601e406c83610661036603d807901b2415211ac57d02d602bc1af82350c523bd42bb887f0b0221d211ac303101108ce2be83bf1ef105ae057807b00f2311c31e92030c0e3e1206cc0af17c902e62db8f4880ff1f5c40a406d8b6233ea00ac57d002a311c44140158afa0054036852d23c202e403f852d015e01ec03c90ad1f0a181c15690b8817314b405c91e102f502e629691e100ff02bc05482b1163607a46da8f3e80db02e40368cf7002a01fc05785d10a9e1fec2c5406d802a01b42be807f00f601e406c8c0920560cd206cc0af06c201b62be8015017201fc03d807902f601b419940b98b7201dc03d80b880ff01dc03d807f0b7202e60f2825a80ff02bc015820d00f615f410d807f23723b6440288790f76204421a8cf702f608c4412834d0f1901fe05780a90afa01fc15885b10a8a180c31e8f3e80ff01ec03c817b00fe0cca00ac0af00f601e42be80151f0a01fe303863d110501b62a7860717a1005603e807700da01ec03c8f510fca21b43ab880510f220946098435102221ec1a68bd917d62ebc5fa8bef179608cc11a80b908260dd40c780d907b6029c00a868700fe05aa609cf51104a304c4024c09904a2014057802b10e20834604881118273b6479e4c0990f60d342a98bde90db1f942be8db510ea153e05785d1005608342a78c088ff71fec2a7886c90f701ec03c8bed18262f6a2a7c5530a9d1f9685792070fca202443d8fa10f7921ee1a6887b00ee01ec1188c511a0a093c66a830303d21f8a3f2d2070afa42b43f291b91e71481e4148f5180ee01ec8568f5102f542be43c8805015e0084016801900f600ac03c9203104a3e843dd9207041a084458d887d215e0a2c408834d04623412903d203100a15f4112882503d23cf27d0c07700f63d4267bc0af02f60d6a5f4c6071f412f961af8bdd8586335a5e8c63d10e1153e05785d1015e00ac106807d17ca01ec5e88be90a9e21b23fdc435015e00ac106807b0ba21fec5e8855310e92f465ee859d17d11fee057802b041a01f45fa8bd117ca33dc17587faa40b10f42608490a40742b4752817a8aef081c2bb860b05f53b6603d80791db1304e1908bf29813304c2a88be28b1701ec5f6807d1812304c2ce88790b1621b2759c5b71d650b360198031059948062db8542a3ff078c8264f7389fe0e4c7b98ec0a3fb19142d386e8a3f700c422581771d3d47e601a8175215d47de12d91f5818e024a8f9c3490dd105ce0b9901ca3e3198403251ef87fe33328f6ca4906222bda3e8c3110fa120de41b885492c325840798924a3d70a74101822a9c1f16fc707859ea3d30a8412e4ee788463b9a8f3c4791cb147963238ea6918b0c4446251e383ca16e412e51e183ca16e42a251df819606c28eec4230bc1476e27f839308c1450e8a18034a04f16c48134fcf8b023f3a02cc05300aa01645e74fd1887e0b0c0ba8fd0a3b310f48ebc62f026e124275bc43d1d6d47567a284f90982474e02784609f3704dc0b245e58bca3e6a8e8c5b70a9513a606e80e109d1473e2808466a39b09bc0fd4d41840e089267fc6130dd133de6a08cf70a9e33fa6a0c5530aa235028e5c2870b9942961fb90a48bd3194c1fe85e901aa10ca637c3b918dd47261c880349e1306f41248f0899db0ba467641b7819606da8e3c0e3027947161bf83aaa3870034009874a98ab315427690a50a8d367e2d88d9e9b1714b46c551c19caa088a8dfc0db027d29c68df8a71062227f28dfc30b060e28728dec10b05c146ee7c69139208d46e60f4902b05b546de0f491af8b623d9288dd13f006a03e416e4f8d8a660e8c2bb437d8b6207a48308d7b0a8a0b7c1be804f01f200d262ac60918aa13b27b7c60d0c0e123a766c60705b5383e1f485dc8c03081c31685730b9a09ec1ac836e8aaf18042ab42d188760b42702c6271bb515e62bc86369b3f0ab47074d8b8b1a151267dc2ad1636165c76685ee996f164c2cc8c4718eb357c1124bbd80a2315a1edc3750826016403a818f0cea1b9c1ed48138ac235da3f3c0cf0ecb016c05946dd80f609f405946c3832e3812252c4f31f19116637886dc82fb05f4182830f0fcd05f63b083030ec902de42c80b7094a009c058805f00ba1f84188830702fa186c319849700be017402d90ab1f460be4409864706720db4115857d0c6e3a9c39c85a30de2194c2798cfa82fb1f9c0be911a816f02dc42a80271bb50c9618287f2816f1f8405b830508b202dc013850d100e21a40a280ab00be017417f81b10c1a13dc27383250ca61b0c3798d8b1ede211a22cc0b7028a12942868023002e045408d850108b2060c2744873860a200a05bc77d094a057c05b432580be017417c82ff0696183416184e91026059c19240b78efa02dc440417d85860bfa05bc05d094a009c434805f0b9e134442387e1016e209c181880705fe0b0c89e40b780c2017402d819d0f3a) (q (ReplayFast.packedGroup 6 0x1f6a36cc6a7186d0dce065883b1862205c0218c2710320dcc2aa86d91bd23342410cc3f102e032c0ac883b18621a9c61b821f1ae6309c00d822104321ab46168c2918ee0b8c1b98e071f31205e23588171846056409e801b0fb735cc3ed8c3690330864614456988d6205c2b48c22902f11ac065846d08de30e461d81631cae147472784d70a023b5a2b4c0cb02b204f48e381411886006c61282e304f60a1c14082851ae630b46178c2b185230dc06081bf0ad12056142876581961d92353c7db0e05170e2ce82390d4e1b3c2e1480f9cb230ca404c0731eb1201678a8c2a900307ec3658df9000247c23ebc21f187a0ec41dd87d68e3f092438f47f18826103461a8c3700fa1f9a320c3f7186109062de857d0512190412080c1186e147c3f88d970b6617ba320c5d70aa2098c3208c25031e308c24381591cdd19063208c2b1c221a7c36785c10b3a1fee2728c348c83016c0658f148483175c2a881b900e601c40058c2b184a366c195827f048e09020dcc26300ae1d2c6b481b9037e091c8378c2a85df0dfc03085d70aa216f400a8f15185606fc7088d9b0d3609246c98c2720120fdc61883cb1756363c3aa82ef074a11ac22281451846190417480d70259176e030855b187a00542ed8d95016630dc06583d117551cce3998c228bb7156c61e856d1852153414382810b8e30bc6158e110d321abc6c08c370bb632a23f8c0c11b0230da3f6cc231e3e3892381c3b91755171638185c48fb70eb41da87d79862395c61c471d8a361432288c1bf0a22333c6194511837e09c40fc8de30a9a0b8c6ba80310d59141e13984111b1e0e9c23584870902153461d8c390332171428887010e390bbe61f80cf1b1e35d423584870902153461d8c39083a0bbc61782730332171438e87010a0e143c21b84310c76398c0ac87bc85df363c24287d70e920bbc07286ac8faf30fc067805d1e2a30ac1368d8f090e30ec20e8481187235d42a68c3d002a02cc1418c29037e07e434f86cf0b82167461a900907ee1f4e1e38c3086e715541b9841b07411f3623584871f5630ec21b841d033237c224ace3509291f2615785f5019e08b23e1c7c3180a0ee469c47c3875a0ecc60b47bd969612cc25f84b911ad1e6e3cd87bd06260c3c57247bd943a0c5451c47b98f3e0cec1a08a0c869b2c34567834d156511fe23f84770c1d1ede45c88bd11991ed67bf822c8f5f1e1446f47a1a2723b223cfc33f068a0ce44d2479b91a2226c18888be8f2b3c8c63f478d8f1a321c1f68c368f1b0fbc1f48c348f17013c08e45c384da170a3c4c3431e2d148e2918d968f0b3f6482189268f03404c059476381d205da37cca9b15920d3457a46a995962a8c1a68b008d170ee41d68c068d130f0c6a1457798320efc6a2418b9ebe062c2d48e828a2b10f482d44078f920c4440b42b98fae1f32010c1110041094e3b187c306761e820c0c5cd21210086280909e802b1e5c0108473002901fe081909e802b15dc010807f0a2a005203fc103100900563de879f0572101c3ab80211db23eb400a861100fa01e439a874f0d521a3427884ed0c1a20d4040807f04a63f140c042b98572162e05481b48573101c3ab80211db20ae47d68577002a15f403187b71b9a03b428a858b03561a24308874f0d1a1e7c82288348d1318443d787b5202612bc78b8651203d162e15682b980423b6400a861108e6162c7f085851042203c40088770f720cdc15c834d1eb5145676c878d0f160cec3c044078fe213d403c807d09da18243028e49002a02bc016857d1b1e17342b885830b0a21ba0c5c3110f5100860108577080e067c0c59012880f008401480190f2e0472010c0150c2201f403c8797080e00843cd87db0eae201437c868b088a13bc282879f0a2a1f343e98f691fa9145603e8079088a13bc2828797002a1a2479985148d131d5c3cb80150c22218441e882f0f6a19143ca45158a2a1c1c3f68689106a1f943de46f98df20d1c3c446f98f0a0d243d0468b802a1e5c203879b00421f6c40287fb0d1602a40da87570fc61e5c3cf86f910911fb63cb88488df3184403d80f50df220b41838efb0fda1bdc77f8fad0e9d1be603e80f50df23bec22987b30bfa1e5675d87e48df31be437b86f10d1e1d3c3838181173a0fac28c468b8fa620f4426882f0f2a1ed421d80f50d161f923edc0a904b220223cdc02109d713c47554021880e15dc00a84eb0fb600840d583111041008641988770b4e19143cb88430c22218c257802110a610ec1888821033a1e6c1a3900a804320cc43b85a70c8a008403e802d003200ac03c844522ee13bc3cd8505068e1daa404c1b5100b01dc03c8f128ff71fec24e84af10991fee41c84a3107913ae2c28014880f1fc403c807d09ea13ac03b8d810b6e101a3f8c4f5089e404a3f4c4250a311f961a2808101ea06023ebc31110311f1621d849d08a51d9e2db87668f6f370403147a78b623be23c6ced906920cf423987a68f130d143c0476789fe0e4c8a9476386720d143d3475f8ebe1d9c18987c68eaf1e243db89ce8b173f840314577815215dc0d884f11dd602a42bb81af036213c403c807d09d600a4879813d09da18143068cd702f61e5c304851f1c9e006408b82ff0f5600542be8029027a162c108877f097e212a2c5c02d003235822bbc58b002a15dc0d287570fd2) (ReplayFast.packedGroup 6 0x30c20ebc061002a02cc78a825f050609e46158c29185a06fc2e281f9017a1a7c36783d11cce30dc2ce82ef186904be0688e088183085c616401184320edc61e4003819603040978003186608443538c370022075c61c852523a210c20fac2e71845075e0978211184e000c61981f5018230f43538c37002a032c02d81d70a0d00460978215185a084461380031866395c18c8c3902b2308c236801083eb04bc10180031866030461e86a7186e00543f341d788da004461682771b29000e0978003042a30b2001c0cb018230f400a812f0006075c61f831f185e175c1b3812f0422309c18f8c2f04ca030461e80150196016c05986dd040630ac74e8249037a309414786a3046d075e1428e088297147c2864003825e0c7c6178c23032a052c61f8273042a000c61686bb05ce0d9c3638350800704bc18f8c2f018230f410a8c2d05ce0d9c0018c39029a1d420a5c12f018230f400a8814825f032c61481f5025e30e40b1814b186608e46c387551856007c01b8c27037e0e9c2a68e110d2e1a440eb8249051a30b20a5c12f1872395c61880c1076230f2097c0c1187a1f4c0608c3d025e0f3461b412f818230f409783bb186504be0fa831902b2308c0a28045092e30a40608c3d002a08e46bb8e6918561534235812f1c2220f4616814b0e4107d661480c1187a005402d8c3f0aa207d472b804518720c640a2815918460ba441c83bb0d3630cc6c98d771cd20ddc3158b3f08d61824305812d01ae3e2a18cc0450ce107d60608c3d186207d41e38c3883eb30fc0fa8c31018230f461485510196058c18c8c2719a20f0c34f8c370e2614942c384310c663dc218cc1631bd907d661880c1187a174c2ea8c37078e30e42928e5a825f06fc13180c1187a0054065805b028a056461182e903ee02cc34d82870d7e30bc1b38750818304bc619857b018230ba097c8190196087c61381f5185e088461682e5234a0d9c34d8d930d7e0c6461f8f83003e01ac6c38159187204bc6114319843e309c0fa8c2f234a1a6c35f8d93044230b41b382e50632308c001812f18710c66065821f184e07d461791a50d321abc1108c2d06ce3c1c61b869b0e020564737806b003e1f32097cc2f029a065418c84a7025d030610c80c1185115ee18f81f5185115a661e801501650c7e10c831f18790dce6ca8c36863f016c0658015050602ca146ce5704360884812426f9dda30d2061c3cb074e0ddc6184003832a09941b38003175602f40a486670d9a0d42001c1950196058c035801f00061b2414640039bfe000c2358d8e800701840ca812f18d605140a48003001e2eac0658755184e09bc36486930d32030c6148215185a075c12486dd185509be0a48bab019605143aa8c27032a0a346168215185209bc639830f06a10a3613288168183087c61391a50d321abc34b8e13044230b41b3826f03760dcc61f80c1185608e6140807b0ec903061b9821f184e15f45c88b93049208e470d828f051a0c7c2d280c1189507d6065821f184e06ec0fa805b1e2a30ac1348221185a09542bd824903ee1a5c34d8e131b26386c18e863b18660dcc61f82870fe202cc2b48079003233dc3d98c2500d604dc424463b80b6032c78a8c2b043e309c1108c2d04d206ec0fa857b03ee1a5c70982390c7630fc2ce8c350b1a3bb231dc287232a3e0a2e2c0150aa2390461f457b85c6032c61482e90a0f308c35681591cd9120e61f85d9082203042a6825f08d6120c6118055032a07f4614827d1856171436a41fd832a0154175800b0cde385434c800f03f9002e004800b1981120e1d18506848301cc0df8cee838b30fc05684110836107420b8c37186630ec61a8479187211e48048e630a1610dc31d912a829715342358c29037e30e4611814b185e0a1c31581971876071430484830af5071661181971876063c61280a30a9a11ac0df8c39029630bc13c8c2d050e30fc31580b1015e12441d184e5186a167438f8c27038a00d40748749187a09041e98baa8297097c056819505d607f434d8d93025e052c0a2806b175521ee1e78baa90df308c1798c2e90c321840658baa90c315b4430486d837a09a40fc47db8276308a195c46b08de1f6a0e4c28303920cac12248638cee218c17182f31846052409748639aca357c430cc330aba214e1df8c3c9093328c611484399d230a241ec69b1b260ba4097483984e20ba40fd482f80b638fa407c3b9077a30dc28d8c388ab70ee478d426b80e609ac337409d82b22eac04e8c390ab60ef4619455b826e0ea40ac809d18722eac2ad8c3f082e203c61a455b8ab61c761e98c3c813b05645d58137013a30dc2068c330d2b39a4052c3c5186102760ac8bab013a029409b81450d2a30cc20c871d18751a561718e690752363c618854d0c5a3a3c01e82f10d2a30a2407c137107230ec4078133105e0ef461c48398832203a41ace8f1b1d20be0ad8e1e905b3794787482980be19fc0328c27006e070401e80351bca30c2412c6a71e351f6e0a18c228023004461487db077a2eaa410cc2f102f0d9c1a847db84320eec61e4011829a098c17480111f3230fc34d8df91b261984651812d025e3094001809b032a01e40328c2f0d4e2eac14387e7186d0dce2de88171042308c1108c2d06e6051440c801184ce106c2aa82e903f61a6c34f8d930db60044096437386e6))) (q (q (ReplayFast.packedGroup 6 0x4c61182eb02d1015e02b8c3f014e30a40098c23031e097c014827b0b8a20bc6748baa82d304bc05e802f04720bdc0b4851f185508e60968c33004600a4136412f80ae30fc0538c290026308c0c7825f01ae0a1c1408c2f18560c84097816c80af029c61480131846063c0968c3304be155420d83a500ae30b405e834f05d608e46174057874a04b461980a71852004c611818f01ae09d413c8c2b185e0c8417580570e790e962e280131846029c61482e9069f04b4619841b0026308c0c7825f00e2029c61485550d95029e01480a7016a02f47148c2c814f059c05383a50026308c1a7827d050630ac61782e705ed0d3e0098167014e00bc1a743a5825a30cc009802f083630fc142834f841a0b1c075c44d01d507de0098c23031e01c412f8655063d029e0608c37014e0a0c2b540c1825a004461940a7814e30f40fb80bd018107de61780a7187a157461f8135025a30cc20d82f7185605a418e8fbc82d304b46198013184601c40c780d704be38542368c3908de30ec358814500aa19cc366866d0d060d3c0fb816885ef04b46198013184601c40c780d704be38542368c3908de30ec358814500aa19cc366866d0d0639f472e81f782f20d9472640a7985e059c0968c330026008c014857d03ee0a14053826d881a0bda053c013025a059c2be81f7050a1714611818f00e230cc02a825f01ae029c6c9813504d907de73d83350ae21824075412d825a07dc09a8c2e83ef394c0fb8c29040a04b417180310036008c0148363059211342ad435380260ba4611423984f209fc6168c2b017a20220fbc01318460ba409641f5900a30ba0dfc0131846008c0148e3d01aa30bc71482eb185106461748c28825b0c7c0c88c2d0062363c224846b074e004c61180d7025a11e461d81970262364c0a480bd0a9a004c611825f0cca30a42ad856d01d230fc612841d0fe904b60c88c2d017a00c41d3854d1b1e11241d2801304be30e42478f1f025a364c3328c290ac21c72096c0131846035c23584791e3e04b20c8c0131846035c018819104ee09e413a8c29185e30ac6c783a708d6153463581938cfa32520c8c0230052389a09ac01303e904be3428699037e039e17581f6802704bc0098c3f050a30a41438c2f050230ac740812f002630fc0718c25050e30bc1408c2b0642064406b805780ae1a5a009c12f002630b413c827504ee30bc6158c2901ce1a5c09a854d05ca325209ac0e70d2e04bc0098c2d04ee30a413c8c2f04ea30ac7298c3305ca1cf2073c0e3184a04bc0098c2d04f230bc13a8c2b0642064406b80578d0605b2009c0571866004c614812f006208141d34057802630a40018bab00a6038c612812f050630bc13e8c2b064202f40c8807104be106c339865b06ce02f478482390a0d004e05e8191025e038c612807104be00c40c98c3b083a004c5d58057186639c405e8809185609fc7c08c2e80af02f42aa8f7b0fae309a009c19100ae038c612807104be19bc36b86731bd2039c6198555199e1b2c009800505c60e846ef846b028a0502073c0e701ca00c409a87491cde30f424081b987a630e209ac031026a363a0c9c0310326106c7328c328327015c05e8191025e038c612807101ce039412f80310ce637a40c98c2f0322038c6128071006239942ea4193815a09fc61581bf0a22333c5d581b91865064609780ad01c6309407380e50062008c01480a30326064461d8c2f1c82000c61f8bab037230cc1dc83b3101e30dc618843104e30fdc74f41b983ae121c61e855f075504be0718c25006215bc619812f0326399461d412f8052008c0598f1b081630fc0978c2d0bb2104405a8353185e09c461480e3184a01c40dc856f186600c4738440b86a630bc07380e522ae158c2bd435386a61a1c0718c250696039401785870322035c190816c86a70d4c2e280e3184a06441388c2900ae01c407380e504be00c405385cb187618ec206840b186630d42438563238918ee014802305ed172e20c8c330ac60e9a2e2c023005237d21a9c023005237d41a945878b0e30aa1a9cc3f01c630940c882711852015c038825f0b8a172c339866f1bd21b5c1a9846b1ca630cc2aa83a1002638ba1a9c271185200c41a98555075630ca2eacc330aaa3e022e5c0e501c6107420d8417187630cc61a8da1238917162a6835381c630941a5827118520394017858718560b941a94587865e09121a9cc950d36195c1a9427184e215ee619856f8db215ae01180291b290bde78d80b280230044381427184e2039407382f70c1e04e40188567075509c607380e5005e08341388c330ab7159c2b7860e8a3f0c741224271804600a40598271175600440678c368a0f30f4249c213184d09c601480230ab602ca136c6c3026230ec235826988da143428e8c3884bf09a412f8023005209c461f826d04ce30ac6168e371b5d09c6134825f004600a401780b304e209146158261185a218415785ca84e300a412f802304d200c400d82c9089a17442b2856a84d3097c0118029005e30a4138826304d230fc6168c2b047e38b42e643bb8776085c61443bb8a9a15542498c3e86a30bac7c791cc817f02fc18f41cf839e091205ec0bd063f000c5d5423984ce08e2177cc311aee30ca147c3a918650a3627c846684e7106c20e8417186630ec8f38c348473175c14942379cd2) (ReplayFast.packedGroup 6 0x103c20e8c37187e0f4c09a40078016001c05180bf01d211ac09e809d0285001e0018bab00160ef461c800705c6035c003801103210156171800b028a048c3ed400782621a9c61b8003175600340088c2904c60efc09a8c3f076630c400380551e5e04b202ac145001611ac092809a800f004461486a7186e04bc0018bab001a098c0fd8df90cc21a7c36d8131017a0ef461c800b00ca001c1d0846b031e308c0cb8054831f056c09e4131802230a43538c37025e00341318003175602f400580bf01d211ac0a1813d05c60514400412f8aaa04c2074c12f0826106461a80e9187504be3538c37001a00446148263017a04bc0c781318aa604d461f40e98d4e30dc0018bab0766203c3208430817f00340088c29000604c204dc13d184500460018bab002230dc0958011186e000c5d5809b1026029204dc011186e000c5d583d118790046008827d18560a1461f800d017a000c5d580bf187a175c04d8c270522167461a90a5079630c204dc0bf187a07040018bab002202bc02f800b079630c4028803506ee026a05fc01104fa30ac1418c2f050a30fc00680bf186615847768c350b3a084c61580bd184e0d9c35040bf817e03a4096d0a5186903a6008827d18560a1461f80bf0836003429f8c270b86174c09640bf8006097c5d5401180be380461a80bf002230ca05fc05f016600b400a8c3d0ac20e9a008c011186e017c00680bf18761b740598c2b002a04d461f859d01d2000c5d5880f086d03a600a8c3d185602f42e98291092502fe0088c37001a000c5d5800b077e0ef461e8135187230fc05f81f7032e035e611815b027502fe1338375082601d405e80031756014c005866f0ce61b5c36680bf0e6e0e84611832b05e60b8c41040bf84ce02f403a80031756014c33a86e71d421aac3308213184e19fc02bc14504ce14946f083650526174c2df842f07ce0f72008c05f0ad200442b08238801b035c61b8c2d01d201840068057187a087410b8c27185202fc3308df910da38c461540bf80062eac05f800b0cfe0f3c0a28149046e30e206bcc2d00ae30f40018bab0bd6030421b852518720f2406b425f876630c2074cc3300ae03a461e85eb025b000c0968baa81d31b64619400d80ae000c5d580e91852097c6198555187e04d4006425f84d2015c61e854d04fe30dc7928d771dda097a13fc003175609b62a6827e84d31534134829b04da08e4619426d80ae0ab41dd8c3c846f08dc611426984d230dc0018bab0a9a09b4619827f9aee0292136c6510006015c61e821d01d230a42a68555187e1b842f2825a84d3015c61e85eb0181097e2db840884730184059802d074d03a60748057802a09a402b80150aa2154c61f8c3304f6318202bc05700062eac030809a80af08e461f80150afa000c12f826d185215d471880b31856015c13c80731c2230bc34c800317560f2c1e98c311872397c1398f2b187509b600a8e2884d7051409d42699c6630a212fc0031756026c00180c3175508e600a8d8c846f120409e41f7832e066443741bf9e0a06e61e78c388327308c0ca87ec82df0ef41e482ee82db30ac7938c24826b04d461e41698a7e088a09ac1350bc63a6209ac1351872000c5d583c9077a30c461983771f0504d62f18e5082631ccc5d5412d886e0ef42928c3881af17a461840c1886613ec21b40579756015c04dc3bf1865015e5d580bd185a09dc614827b187e154413a8c2b1c221a6c3808279185e015c04d815b0371026e005813d08d6121c2848c3a80af308c05e8c2d04ee30a413d8c3f0aa209e4617809b02920d4423583cb046d004e016807d002a30d461e84131f0630ca005c12d1866015c612800b0832104c3fd8c3a80231a9c619400b825a30cc005856e801b0ee461b400b80220034614800b1876015c61280131846097c06b84e5186a01d40608131187e0a1c61781951c4504c60608057184a002c61d84e5186a00440068c29025a30cc0098c2304be15540fe83e1185e167413f8c2a818300440058c3b0026308c06b809b017e02f461b8c2d037e09ec13a8131187e30ac33c86e3018101567988c3a801b003413e8c2b00e6097c13b8c2d017a004c6118055050630bc0ca86750dce0a1461f800b1876030602b8c25025a30cc272874318690036060800c82570ee46194011801630ec235812d1866004c1348c22801b008c01483728017015c612800d001630a4141812d1866008c0088e39186d00360058c29001a02f461682770b8903a610b8c3c801b30bc0968c3301ae004c61181350d861a0436d8dff001630a40cb846f00ae3094074805504be00bc70a826b001a30ac1d0827d0a9a0834764885a80170d4c0b48c2d025a30cc0958c3f0aaa05b40098c23032e11bc12f80d70b8a002c70a416d825a30cc0098c2301ae09d413c8c2b185e0bac0c986c2825705a461680131846065c0968c3308de015c612825f01ae09ec2e2816d025638540a282e305d630bc1b680d106b605bc0d7416d80ae3094017807302da30aa0b4c169063d063e2aa812e82d302f40b4416d82ea09120b4c0131846097c0cb8ce8825f3a8c8e183a080af00a40978023016604b46198057014f103478d4057814e30bc02b8c2d025e02f40098c23031e01c402a825f01ae19b4341816905c60d8c18e816c82d3015c0fb8c2c814f015c61680a71852)) (q (ReplayFast.packedGroup 6 0x8320fed10105b507ee266864283f30d541618ebe83ef002c2b941f588fa05020ebc6451f8507260e48907066e24120e4c341067624f20e2c0612295070e309900c8383300c1f58c00837f1a7465841b9803a00bc08b4199815a06ba0cbc0c5012d06560ac82f8832708c4032419184060d64897416f894e0e7c8208dce82db13e408584630c1a11042218d6d05bd05463a381ef0079052e0628047012504d632882ad1c4101ce0f7807282632c24097c31114b101ce3288073025b3b8416f40b58c56081c6e8912f026e45d4306860b092245141d180b3229a09e403380b5044504ae7f1901a825312bc75341258e8e151a091c4250bb9038e1aa901d01c60bf2074c43d088242ca073c5b5054e17d206bd13f05bd03462a3860b05bd030e1ca8f7c817f17ec2fc8eb0817b14cc1d18570816b01340218164814f16ec12e40a581e23ac2051c031003e0452001c00318ba313c1248c5881430284638814f17a502860a381491789027e302860d05f902763e183c51819015602f80548137165c1be4091887a476a03ac4c51d8501ce1c8839908be44da038c3490b5e0fca032c5a50b41015e2df85810bb9014e0ea904e807b16e42a440378a0222ca008c33b1421003e0f6811305bd003606480908017182c30182fa801316e40f28d8a800f212c0a6815302a1001605b80271a01000e0018d09049a3372001c24f04963362000c0071e36000c5d580d1185a04ac0008265185e09846158267187e098c61480a1001a308c00380b50152000c5d5800b0ada359417682f50a2e0524235882910c61982000c00d1846001c05a8003175600040518f1b1086001461980031756103c2088c3b187e15b40df4005814e001a000c00d1846000c5d58149002200240008c29000a001c05a80031756014c6ef8037007a00ec04e8c30800b01cc0388c2b03923092000c0031756003461181490012003c00080570cc1000600380b500062eac03280110002001202bcdf90cee00346118007001606847428dfb02d9003e004800f000a0046003800d18463c6c0cb8c3b00062eac1e28c310d4e0f3c6198e5f187100160088c2d001a308c00380b500062eac029866f1bbe19ac34c800508d607e41cf854d051d003e0068c23000e02d40018bab00e601c404f8c2b184a3c0c3344009800e02d40018bab00a600346118c2f032a002433786991bfe026c618807518520bac36580e700ae153400783b918d630cc235875280eb000c5d5809b186201d401b803b013b309c0e08007015602a40018bab001600d41bb821310a630ca03ac00d184630bc0ca80031756014c00380b50cf6002600380ab001601cc03a8c2b186a002461381c3177a026c6184009985e000c5d5800d184605240018bab001200346118195000e02d417381291bde19fa04dc0071e36000c1e28baa80af3c6c0034055838220b2006c00d000e000c5d580551866120461c83cf1e3501564128006801b002c0c78007001a3c6a009c4a3095e2ba2006c00d187100460688006801b000c43d4007801a015461b80071866000c34a8baa801b003402a8c37000e30cc0018bab0022308c0cb8c3b08f206e2008c055186e001c6198003175612040dc400d80aa30dc0018bab014a001c6198377002230ac03d8055186e001c6198061001a0e9c78a80b31b1e30bc14084828023015461b8013000e30cc00680111852098c0018bab017a09b440440558026001c6198061001a0044614826300062eac05e8055026a005405982811856015c404854d0185015e02a80071866018409a801501660a1c04e4055800e30cc0308003175600340088c29017a015c04e8f151856035c2a68d77186200f404d86e50cc61a6403280551bc5026e0038c3301ae15341d38371013630d461f806100ae027478a8c2b0b3a02fc61e801307ba0f9c21984310bce35f206bc09b186a30fc0038c3300c2015c04e8f15185616740088c29002600341318e110d2e1a7c37186cf0b82174c21983e707bd015e04d8c3500ea001c619801300c200340088c2904c602f402b880901ae07d202bc00d002230a413180bd013630d403a80031756014c00986750dce30fc75086ab000e30cc2a68d77074e05bc6188371187200f402b8dde81af004c00680111852098c0018bab017a014c005874b0d96001417182eb1bbe09ac61140bf813630d461f80071866004c00680111852098c0018bab017a014c2eb855103ae3a5c04ecc2f032a06646118c3b090e052a04dc00718663bb42a68011000e30cc0068c3f013630bc0098c2904c6000c5d580bd1cb211ac0fe8c23090230e438e809b185e001c6198e590026003405e80111852098c23581fd1846120461c837f00062eac04e86650e021f3204ec00302a62eaa04dc00718660dfc009806100062eac0068011185202f478a8c2b1b1e3bb42a690a5048230c41e48c390902479c61181971875004e0038c330026026c61f841704dd026e0038c3300c2004c61f8417186a38040e28e58802700340088c2904c602f40018bab013602740c98c2f000e30cc03080131c8102760038c3300c209cc61f809d1876103c20a8c37186a380477685c71ca102761398c3f000e30cc00680bd08f2176c1d4409b800e30cc0018bab0016027404d813c813b001c61980031756002c04e8143013712042438c391876) (ReplayFast.packedGroup 6 0x3d920b4c1690873017c02d8f4c82d31a6c0b480c10162135421c836d1eed10e635d86ab2156009c43480c101621efc156861d08721f62355c0b1033a1aac7db87e08d771fbc3e5469d8d3602c402e805b02d246ca060c0c1211d05a628480b6818305a40558597086603046f943678b6e359a0b4c05f00b605a435d86bf0d8608ac1118ec5016206ac27c805f00ba1a7429f836708cd1b0e02d80b1035613e402f805d1d8a1b0c11582230a7e119c1b38cfd0f7d1afe35d80b100be016c0118017034a1a6c11181e902291aee0b4805f00b61aec35f8509087a08ac11180ab036214fc8e746bf8d763b1405b46bb910205a435d85090d7e1df418987e08d870c34183875c8d7f1424055811103611aee0b486b1815602dc088810b03611ab60588023002e06943ad416982d2017c02d91a90d5910e625c806100ba16146d68f3b0a0a10e2356c0b10046005c08e819d023505a60b480b100b6067402f822b044614fc35381e90d591abe30e88068d5b1f8442380f50f391aae3c383070f0505a6355806100be016c26f81688d57018402f805b0d5605a604e81690e191aae34d80b1034a1aac3ac86a71eaa305432946ab8162018402e82dd0c1a181c0d5849509b51a9e030805b1782320463f83b317891a4e17286928a1313142848eda8933126441b46a380c201747b546a1833a02c234fc05d07660ee40a7869f08ba3d5c638469f80c2017402d852517991a7685487dc8d3706ac05846998c1a3e4a34bc4f31dad10762df841c8d2b142c42f40a7811e029a284c10b0a111a2e088915d239d02c634580b120ea44f2058c0b1104e220418588068d1702c441387e106222202058c05f00ba02c41b391a720ae44f22e5c06100be017434a40b18b3202c20bec4cd0ede02da058c0b106c2018402f805d02fa1a2c2e58693077e1a566768ca48d27017c02e805b17be0ba45e5468b80c2017c02e805b0d160b9c1728bc9077e325a0bec3e10f7e05f4321903909a602da345c05f00ba0b9c1728c9a8b97017c02e85cb19e11a262d285bf0bb91a1e488834713151a1630d861d0fe5105e20b8c1b235a351a341c10b1da111960858dc1217e018c08582e11b721834232805105821a0c8e444179ea6105c6084683857e36e2340c5b7072613fc7ba466b868e19aa33fc6030a8d19f628084688cf716ac3ba46799a5e348c2ce8d0c8cef42847eb467584ba36ba339c079016519c604080008cdf16dc79643b187621a22336cd3d1a920eb46a8466ba36203d427246698c5e1244767860d0cc5199e27c84688ccb358c2334663a096450a226c60f089711342258034837f1a740df8c4507de32f2330c0e11299196e4a6878b0a910c9e31483268caf195c19f83471295195e50e83431239195619e83391249190625f84a711cd18ee2f485f18926232c1898a2889270c4424945eb885a17c22f4c8fb162a0c3c53145e78c8e2b622f2cd5f0445178e1888a528bb705240a38bbe8bb331b40a78bca81d705d4075432986521d8a2ebc36f034e39022eac57f0e3201922e5c2e919550bce1798236891f111424745c5a136263a2e1c9a1131a0c1444a44e381aa10da270c4e3023e138423145c1a3b6182476045a1884a17822c3c5a7038501d621e8075098a103422f837708c103260f282a3150e106c064825c8af716942d38a368af3169453045718f0a1ebc4b180ef148d156e44c855a8adf0e9c7674569813e0a0c1b341bd815e44e42b441bb837a06ec675456b9b4e1e2a2b4c62f1bce1e822b1c0af06bd157e21e8ef68abb15744b080f101de29122aec8dd111603d4453455b94320c3c45d4555a1de295a2a9ccff0e0e108425685188aa3184c30a8a1e8a9b22242a68925062a246a2a6c88906260c3c4aa4535885217d2299c59923c1149e28585268a3f085c7de82548a2f1874546451194e24052284c0270ff1141e1888b0489cb31e416b44c39452124e18a88a482ef05dc87944878a32370c8d844838c0e18340e7447d8972280a237c17709d911b62c2857888bf03ec0848034886342b46d8441d8b5a1c92069c0d31c81038e16380e284c7098c788441b8b62388220bc3b70d1510561f191fa85ef13e417b40bd8c5602f20b0c1610e89104e12387b8882313fc87441b782b206da206c4c523b1102e3158f8c853318cc14c43f789e63aba0a5c18902950fce21e91d487c316648dc40c9819247ba1efc4f922b50f766d39124877b0b1c8a341f38b6a07ca1ddc75f22d1097e12f8cae874b16e480c43a1858a14d21cac0c519990dd621e90dc86e701346e44371822a04640278eee86cf18147cf409d813a1f0c1de83b5075e300a04ec09d06ce0f241e08c0a86cf34c41e78bfe813b0274699435b8c06182c28b4353821601d21a8d0df02510d3e2dc8e908657189c26141238b56048a190c52d21710c7e3098eb085ef133423142f5899e36f2177c52d1d81029630980a485db134c14042eb869216b43a642a79af23bda149cdb308e90a468c1905e851f18cc0b842818b32190a13fc1df024909f62538ea6813b02746a142738b720a7c706426f9f7209bc53e8311157109be1818307162909b61838ab084d73ebc8394269970e2e3c2df8b8c84cb18ac248426195ea03d44ab425f894e2352127c5251b2d092e296905a8493013c22e8da70235090611182378506))))) (q (q (q (ReplayFast.packedGroup 6 0x102c13280bc85ff2c6c316801520be01442be86931b2e083c7744055802a417c58d8051071e0fe4296857d0c5a3c2c8998055090a0bfa178c8c706262892043c2f10b6610a404346db868e03d418f46d98622228a36bc311149515961888a5e839307242b2833d0692269236ad1c705f1111e52f831311e90d661ac8015088d1b3e21f84f308de037427646cd887e183a365c21d0d09173e08985ce8acb0d0c0e442f18b6640d2132c56d0aca09941788b9488c7474c23144858c1212148be437386e6119a364c05121c51b1e1a1876a8a0f141c52a46c398a62bf235fd0ff162d173e080803483ef18b413c827b03ed139616390ba88a710ec07a84e508a5111e0d380b2857b111c34d4117857a0b6c0f38da51b8a037408b4425884a20fa255c4ab0b9d1aee1568ec70be616cc6cb416d899e05b229ac5b30a690a9e21e82a68abf13042af42a79e8a1304153448f8a16123a358c3d91d251abe08587fc89d30a7c8e08ff487df0a6c059437189d20dc2150c295054202ca1f4c0ad050a01ac1134007837e05240038bb707d20fbc5da46ad983a0524662467d88ce19f421e84dc8d4f081c20586848d4b08a411280451ce91a8e088915c81d31824074466583720b7a063c0c7012d001600286648ce700143394669800a19a2226c0050899112e002844a8cc7001433145d7800a175a33bc0050ced01d6002807486e700141b9445f800a117a0dec0050379034e00280d28d43001471d416d800a05b2039c00500e50496002812481af001406b4151800a054204dc00501351a7e0028eac8d3700147c440b5800a02d2349c00523751a2e00287a08d0b00148a6463f800a47e231cc0050e8d18a600287808b9f001485e437d800a0df22e5c00522351426002917689df001462b43df800a0f7a271c00522d903f600280fc895700148864499800a44fa202c00521ad0fe6002913885930014164438d800a2cc2192c0051d650bde0028e3084ff001478a4263800a35c2059c005016500d60028034843b00146b141c1a01213ba08ec2bb1069029625b80a48237187409440c18b76023c12d40b7869644ba058c1e3053e0b8432c822c81570264025804708cd01862628eda80bf00146b7405d800a09fa02dc38d1ba9009e3528262804700140869140802f3fac2c28f210cf5001e0e08bb0800b03040028027000e0b840fe84cd0d59001e01380c10d8a009c06084e30c0a005c011869b0162017c0d2811505ee017402d80070ed21d64312862900c2046c3b9849b1905017e060800500be016c31c8228804f0304013800505b6173c28286a303fa0b84055815f080a135c34581b0804f009c2714005823a12ac00280b702360304362876f02fb1664816411b8eda0c943e740b7818218a42714005816e030400280ab0956017408d805b02fa001c08881b10c8618fc302849882fb001406084cd0b9e141405b84ab02fa1404345865307f245220bec0ab0361046e255877c816f001423584ab016203040118017016e05f431f8605034a04547c94005823a11ac25580050182018402e805b0046005c05b811b043a1d6427186250a12001c3b98c828a13148429286a71eaa194a271cddb018112ae060869b1b8e047405b4465876633d208ec3e10181001605880c1092e047443485cf0a0a3c7400284ab08ca44d2255c4970e46030208ec4970162030401180170d36190c31f86050c0e069408e82dd022e126629f8ef682d314ac7e7411d8162125c0d280c10c7e181476e869b00ba016c0118017022a0bdc003876909361db2060c0b102d2069408e877d018202c415684e3093222040b4805f00ba016c189830d06da0be43df87050222028224cc11d0932137c06080b1055a138c0b4806100b602747aa8d6b230d12660b4821d834a02c20b4c11d02d208743bc41698d7e07a408e80b10d7e05a4723821d0ec2187406082ad0eee018402e8023002e0b8416d81170c0e1a8c90285051b5a21a210ec169023a008c00b86bf043a045c21e80ab00c201740d891ab09290876055805d00b60b740038e4f0d4505a610e805d00be02c4060816906da1aea10ec1690fba04743bc80c10162017c02e836d05f221ca0b4cec51fc204743be8169023a02ac0d8830d0fe612ac06080b1055a1ffc14f87a30b5a1a1414485851fd61cfc32e85e108460d9c3f54169823a008c00b811701620304030805f00ba1de442a8803024e1ac425484f90ca60db40b4821d05ca326434f8c96843b05a402e85cb0d3e329a0b4c05f00ba016c3498bc8823b1a6c284888102d215f406080b1055a0a7c10e86c30d42126408e86c6893302c434d8509092e126423280b6823b1abc39c8611023a042c05b411d8046005c42087ad0f1e04742d681c70e62202a361c0c102d20874058829f055a1a6c28488810afa1a8443484af0d5e1ce4378873b0d8603b4363c2e1016d1b0e25786110d3a3bec42887b105d61e4a357c6370c362162284c69b0a12211c44081690afa21a425786bf0d421abc31b87390de202c430880c10d86109c156821d0f320b840e380ed101a115c39883890b463982361c88102d215f425786af0c6e1d0438580c10a261414351821d05b51abe72386ae8d7f220406080b106da017402f86bb85f2444a34ec5f90bfa3cea21cc43b063d05a6440816908721a72355c1ef0b72) (q (ReplayFast.packedGroup 6 0x160c2c283fb001609b43919163026a1c8c2c183fb0ce23f9a09ac7230b060fec0058307026919c62d8857d055a35f477441359266266c07a83110b6229e432981ab09f604d408c8a851f3a19c2391c58307f6002c3908723060e2a4a391c5b1060e2a94557899b0c8a16a42a9865309ea2a12390c6e10dc91c7e3678eda8e3b1c741a0833f13151c764e0834514511c1629680948bff07a482643fb8bfe0dcc1fd858500161c1455d4373802a0dcc76287199bae1c4e1c882bf0b9d1c161838a64846708cc7a58bff0786302a358c2ad1b2e3ba22ffc0090bfe0fec2c2852d0afa1c1484a81e91e5a16dc6d3800b152e2754358904d11b51ac62c2857d03d23cb42db8b1d0a5a42541c4800b152e2d4c322861112be20fc210830b16921ac457847058bfe0fec2c2800b152e0c1c52145ff8bfe07a42ff857d204a0fec00a82db05c23b3402781c506411ac62be902505c2013c3ad42ff838e0b8435882fe8cdf07a433745ff8bfe0fec00586330b0a09ba358c6470c8a2b42343c119000118d632285528bff18d41fd858500161a1c35883fb0b0a1b240ea852d001615f43828a650e260c1c2ff8ab5133e24dc2d486da8e0b0e241c5920115120c1c51b46878afa409479685b70b460fec2c286c90d0e002c358ca65060e0c4c0ce88b48d0f16141c486b108871a1c221834912451ac62c2800b0c223cdc2ff843b0e0a1c4c51b8a4d0aa61ac452a4713860e19ac49b47058b0a1c143088f370e2610ec52686b1931628dc49186b100e11c4e16a81c28e0b161430881c305aa262c51b892313da42c2380c5fd08a10fee58d81e907f61c02381c31113111c060058fae8a4729d41888a0088a70d1c229446f89e211ba1fdd05f0b62194c09a83fb0a451b9e1a4834512311b8e3238645135d198613d822a8af70e3c90044e58af6298223dc52d1bfa0ddc84542278dce089a224c6470c8a2b021f4c6e316fa169c5964255889219d208ec5b704a902561c9920080171c1404a800b0afa3f8423d83e90bda0e4408e447b8b0a1c0a1b9c1e906e504762be80150a5a424407490b31b56150c74c83a1003e1944059800504f60472221c2cf068a1a1a219cb950a62142217ac4430b8d00de17a8036823b058419840958b0a1c1400587011fc218cc00586610e0a13940a284b70e0615f4316852d040e42440048dfd1d3242cc72c84db003e0ddc08e9201146e0254219847a89cb161427247058b0a0c4c272c00b09ca002c00a90911d3202cc8e5909104f615f400588fd040e0be40acc15906611c0e2c18a5a8e033f8452146e78b4a16b44f346e5930e0cec1a48a13004a2482371c5a50b562caa370c34506720d1c4d6802512191b763228b808d9319145c54685868a0ce434380251361198600583e90b0a13962c18b8487d300542be852d040e4244205913309ca171c1f485cc8b8f07ac0ef803487d309ec81286c907d113961039091239644ba1ffc21d04110e5e2dc91a086e700542be854701a214bc29885ce853b18644f5422796fa16a44f4421591820852104c45f20a1015600d839904120e5a005c0550f4e002a104c57d10ba00542a186090c060dca005c57d0b62002c70e902707fe1742005c05507fe13942be85b1044e07ac14e85ef0412455c2e882030016369c17c813d02b208aa005c00b0a85082621680150afa082409b806b0ae747ac059422780aa0ffc27285b10afa152c8c98045053a17bc8c282268a3718cc7fb429d853a0abc00a80b287ff15f4316905f0a5a081c148838f07fe422a272c57d010d082631785b108520dec104851b1d960e9c6bb8eb887ff2c6c82f80510a5a00542714215913a0c5450f420b8c5a171c10585728027004c57b849d15d501562d8821500aa15f48308015057607a46bd854505be14bc2e7919e841316c41bd848509223d041bb84e480ab082402a821507fe160c36c86608ceb18bc8cb46618b060bc21ffc5b10afa0df61568d970be9082610480150afa0aec1be420980aa08541ff8209062245ba272c5b11e8239cc2a243ff8b6215f415681a7229d0e5e00a857d0a9615141cc863886b33d0422d8652842b01543198171042a06cc73c857d055a367c774842b00d647ac2e842ff81da070a12ac0150afa152c1c78324842b18cc0b885b1002a15f417f85b309aa1a141c7839720c200d40998255042a09c60b280690369085631981710afa095410a86cb1dd1085610a86330b6216cc3428397071e00542be817107f20df47dd866104e109561ac8cca842b1a141cb838f002a15f42d89061006a18cc17f805502e21514036860309ca1b7410a85b10afa16cc7748633167a13541ff867504aa31342c189ea8dbb08b4365c2af0369039e43280e701a63efa342c5b1002a15f48e885430c06414c31c84e50406083c13285f48b6700542be885d07261a042a1853108bd02462628090890b14bc2b742ff80aa005417f838f072e0fe482382031d7e09948ab902685ff04dc31780550b6200542be91d10a86182c82382fd0406083c13291570be5099621580b28413160c58640558b6200542be862d20be2c6c296805100aa082413282908413217484582090d95099613280558c660152132d05f0a5a15f41c790b2817b0fec7554055a0be2c6c028852d0b6200542be805505fe02f442e843d0d0902f61cd837b09be) (ReplayFast.packedGroup 6 0x9f613e8307144109f602a80130dce1f143e690230c8a187413e47c58dce002430e8633060e09bc39b8a210b7e05be295816e8dcf1b9c2c280730fb21f1a3c3c7c5071203b43c3803c8fb307a404d8793003200b4227839a8dcf1b9c3e3c0730026191430e8055060e28843e380c90f62408c3e5827c8f63165c35085348dcf01cc2e7c6af0b0901ce009861d0b0a015437380731aba191430886370e720b040f481c70392173c2d487cd0f531ea404d42c18de211cc0f78ee5038e0b6c170838905820afc0768107006a115c1c7893f23fa2b6a039c6e70026191430e858500aa042c6dd800f00e607242e7409b813607a4305919883db07bc0f68ed301da03e47e987ad871205423c3c60b1da912661c9869680e7003c2d487cb0f52030a007c07308e607bc0078ed51a0e0e6424c46e78026187402a86330c223574183891b0c6e1ce439f86f10e221e1c4bf87dd00123fbc3d686e68f0f19143c347ad8c6616c42cb90610e721f1c2c286111f9221748fe845f0d0214423bcc7ad21f2175457640138b0a067c00941038cbe2b9a009c6450c3a161402a86330f62004c18387d90c6e1ce439f86f10e22040c3bc81290b5217fc3eec7dd12fd1de62ff8fee820718743d8801300aa18dc39f87110e721bc418385850c66040c3bc91ff0fbb28846d481e500120e243c986e68fb3161431985ff02551de62ff841282073fbc0818dc51da21de23d8cd5d060e01542c2861d0fb2140408286330c6e1ce468380210f8e1ec41c98f7305ea00da3d8c6450c66184437481710f611f6e21f91508fb3187402a86370e7e1c44319830702e2008420980090dcd1f5e25388ce8187030c16e42ef83aa0bba3e9c49905b516d61d184df2215120e2108a36821f043c07f8638855316d405682a90906095a3e7c00903ca16e438a434386860cfc48b47bf81021efa3e6c5a90b4a27023e5c5a90f87169c4db47bf88460fd23dcc4270d111ece2db8d8a8f6316943d7c5a715c51eb655f823113711e8e2df81228f43169c544479f95422a7c20e89988f3b191437487998b52169c4ca427784ee08323c9c597150d1e3e1a1833712511e2e1a1834112051e1e2d491f28cf716fc33d471584ae09746af91c08dcf288451281691451003e4158151007a182c00744138826408a064c59701911216296848483ef09dc0fb43258af60c92349c33b0dcd15ee297857a8823110420845f78c8a1c521a8c4af06a1160e317869282df160c0b740bf8bee02fa02bc5a500ad18fe856863e8f071e0c89d43f18b5e0fc2039c47300e50546239815082d3187c0b447858b1a1c123c1c4b3097227423c0c58d0a5a07a484a877d9d8a013c73b413fa37e466c09f46a38d460d2419d89428d4726bc19e890e8a2b14b428a402182221a8c8e781e900411de63bc89b906762afa3bcc341066e26a23bbc58d20491dd608886a321e11dce495834913251016534833d1255008601084048ecb12fc3b2466f8b1a19ba3b7c76f137e0d244a8476f86820d0c487476d8eda2b0419e89508edb0d0c19b89428a3f12fc25388e4811316ec04491e8808f011c020851f0445096e12e825b0ed70a5412246a587ca1b3a102c58d0a5a07a484a8f2d0b6e1a948de8ecd05c2467c1bb858d1bfa08147f48b1b0b991a962c681e91fc22c6c29690950ed63b146eb80631d9a013c0e286a5216e3fa23b5cfe10b09173e2e78ea68ed312cc25f88de8ecb129c4614225a18208922c2c5852245030e30684110185173e8368d5c81870afc2e780c309310c5e68b83171a05029675385fb0c3a22e454d80a5127512f624c84bc80bf110402f476383ca0a7c1164413804a104a342c0250d0a1d8650b833b13151d7e3af8945067624423afc33d069226c23aec6470c8a29aa0f0c1e107f512f62e5802f00bd079e0f38f2885ff0bfc480833b123112de25b84af097a22b23adca03095e27fa3acc0f50f891d4649b830712451d2e7da8fb083b700740ed884483db07b40838ed28e931ed411547478c3a40fa153c619054d12de45784b715211d0e1838a5e8e7b1cf4486833d13591cf61a4833b12811cde39b83071fe11cde53c831114090b2e0ba907081d70b2c07547338dae2be2392c2ad045a08ac7bf828306dd1c8e1a489b4891b111477984e71d3640242464665a2c23bf2086c10d06760ce44bd410d93220d144fc40fd81fa0b6c170810d093116ce2d98341066e26422d9ca690676264a2c2c30b061a2332209c79f082645cc4bf43fb857e199217fc349067a25f2136c645156d089e3228974823b40dc4bd405580aa15f435585b307f616142c18055023a002c55885ff061a23c208ec5850b66160c1fd8055023a0dcc5a7411d8b0a16cc2c183fb13d225bc02a8227023a2cb41a481e909660e2c17f411d83d209b408e45b380aa15f48db42a78c36187454f4135826a2a12136c2c11bad082628582a680ab0fec8b785830b0a0fec005826d051e015209ac30b15bd015639183fb026a16cc18385b109f201542be885d0b06002c00a9061043a082418988b08b6704d41fd83070afa16c442e85830016184400a8933154a2abc4cd918f20c219141898035116203ec2d98a85084220fc1c48696826b0fec00585850b0604d41368a5a826b04d41fd800b0afa0a8c0f28c7507491c8e2be80c98b6a032209ac3fb22de))) (q (q (ReplayFast.packedGroup 6 0x41c0e380d7072e095c04980ad039d0eb61d68be6850f0a1c1b143ad97c20eb45f1441d883a0f141dc8cf2883b119467c44179fca0ea404e4237845608dc1b7440585c2010473b43b3982e05345e942338466105a1b9c3c5076632d2120c24106dd0d4e0a7814918dd0d46027805105c109f6213827c8687353469f859d1a250c7e3aa806b02260b82185c30b09761284474430b91da12a45b042a988422cda13ed0e70bc108d616d82dd009a360a0e1c43b038507c66508b5520420c7a0e1c647067a0c7a0b7c16f095a126c5af416f9f822d1a0b6c423071608d20a8cb890b020dcc3c08b7e801f3b9422e800e826b3b940f7877c808f0a7c7688e9503c6011c73b412d8c5e132409b848e823b18e41fc8b9e82072e144f589d3165d03e621f87db06f213b205fc6190c362be204dc61b02dd018605f8ea6802701840098ab680c3004c03085850c8a01543088faf05be040c06b80f921261ba404d410385be3ebc00980550c22040c07c879d01371c9c39c809b00c204d40098055040a04742598a73132e1074549411d89662a5a081c01300c204b416f8faf026a19140f78ee5038e0b841c4816d01da2a6c25981c28187142c74984450915026e102912880c301843bc8103026a1914009858500aa18440a882a904fa03e404d830b0dd23a9c39380c3023a07c2185c585020604d43ec806084fb040c0a8813500c216140f780d71dca0b8416d81c721ca369c083860d09de11ba0f8c4a7151d05460a88103826a0184322801300aa18cc08185231fde186c24e830b03e209f40f9844f0f610c2e030819f0b0907ce8498ea6820704d400980550c66148c7f785110c361274081413580c216143578fae825b16943d0411d893a08143cf40c394e6127453a40918ece3dcc76080fb021218e2030c1350026161431980910186433408e8585026a024406b801300c2191402a809b1d4e04b430c82051549026e2d490930f4a026a096c5b70c8a0d4475383890bf60c7c07681e9025904762c281350122035c00980610186191402a8997218e16a41a98ea6812304d4009864500aa18cc048812b0cae3fbc0f9827d061616a408e430b9d4e0d4430c83890e6e14b4160c58d240109f631986450582002413787370b4a42020f9c6330256104c160800904de1cdc2bf84271e42015a048c135002619142c280550c6602440f9812b0a46186c2518ea70b52169413782c1023907ce1c981f3020a1a5a09ac0130c660c2c866827d0616004c32280550c220d0c23987990e9e3a9c37b85fb026a2a44541848d08a104d602a8013061609f41a1864508e61e647538619080a12341028134891b191402a8ea707160d4a239c05500260c2c13e83430c8a07bc77282e1071203b42398a910b0e2a0a239cee5071211cc32280130b0a10142d285a701362a22202c0551d4e0d441a9c20521a50d0e3228633025629c47f785a707160d4213ec0130b0a09f4030c06101f23a540b64061a3fe018213ec30b00260154209834306a629c4004827d0e6e1ca439d8c4086a70d0c3ad84af067e29ca1a1ca77067e280a185c58519423eba154c205054d09f631982c1001209bc3d1873683e703e434181f1868627ec1a3892a82db1e3c20240f98f161dca030c0250b65004e185806103e203e4009861d0b0a015440f89bf03e61dbc0b680c315de1ec483a8b0f089212cc86a416d81f2004c0f9876f137e207c03081f10c3a161402a8cdb02da41d457784490f0d07c618581f081871d9c06141f183e203e400981f30ede018430e858500aa207c4df8b0320ea11240618aef025216b404d8b0e8187042c06141f1861603e400981f30ede187402a89bf1606336c0f8907500c107ce2c285ff00c107c622481ed89723a9a07cc58501f2035c03040f9861603e4009858503da01840f7868315de07c457d84c90dcd07c630e8055093a197c13e41ed81f2004c570861d0b0a0154581806103de1a0c57784af0c6e1ce437881f103da3b54224876d0c160afc83c803d0b562c3c1548ccd03e50726257851881f316148ff8061940e004e18580131f5e1614030835301f2191416f87ad091a1f3457a81c90c3a01543c3448d85be03e43d681c90b0a004c0308faf06a6187402a848d2192191475385a90f511eb683a8fae85bf3ebc0a8c5ff0b0903e62c280611f5e035e23981ef01ae041c07c8151071e1f4a06bc1ef0b760b7c06b860b21b507c6076810701f21eb422b40d783de11cc16f80d70c1607c21a9c4ff06a51e1e2598ea68a4f109c39f865d0d1112362648526858300240f282a385460e942cb8c7480c3161400980610582067c26484f10a161234749850b088a40244188dc485830c2c1604779870e3a4a373c4f10a16071c246448ba012122a160c3071459018618582c10c6644b42c28013058212e4319812b0216018232bc633025612bc7f742c18616191430e805505821f2c37386571d4e41d40e446e78b0a17fc32bc2c10f96187402a84130c8a3a9a160c5850cae1a0c2e7861d00aa184431b82c10e71195e322861d00aa18cc373861d00aa18dc3a0870b0b9e195c862894f14451b9e75385a70a21173e2dc8f4280270c2c009427d83de1e1c65c40738966129c51e40138c3a004c03986e704fa173c0f481c70b0a443c102864500aa184431b873905821f343bc81c919fd) (ReplayFast.packedGroup 6 0x2e841598879102207443dd405f801e0184357801f06ba0f840f482e105b6181c30582bf0026090c8aa81350b92017a09ac7770b1a467c1bb90b880c30f840304107845a09dc114406183d20b6c305919902f60b6c15f800f05c2041c030801f06ba04d48aa8b8f048606bc33781c5171a09a42e485cb1a1e1eec1188810835f10bc04c8d5919be349462f8d0b049a1e0a080c10113ad066623c81c082f7003c0af82e0826b007c00940619942003a011c69d00c1003e0119075003e003c05481ae82032d540e88ac6801f003c09a8ec507c2003c0dc801f06ba07a473b877d20a61ddc2e480130486455402fc2691aa6343a007c05f1de2078c76881c7001e017e0bd819900be1a6416e405f833205ec27c810100be1c6423041c39a4a2fe41dc8d1e80bf183402f41999d8a05ec27c801f08ba066475581e90eee35fc16d81c30445071e305860d0e2605420bdc01f036505be26b8d5509bd05768448daf045504fe20a84f5202600d2068c36f041e0be2023c75500d60104170401f803e1964762401f9fc2011c0d28047003e07bc2dc80d0803f0f8400f4113884e2a2200fc15d008e03f4019801f04c600840ce8113027e07a4120413f808e05740d083ee822700c431585b480c7055424a40479fc207a409f801f02de018c16d86070c1a0b840238155022612520b7c29b027e06b40b7411382f6013416c81dd022615642b3822a82f708b42b08222827f3f841f0817b027d070e15f820c82f70aac14d816f80c602ca09fc13f03d2011a09fc13f1d8a07a400f862b05b608b4111860d0ac236140aa8490827f3b146508dd7057e0b64111813f0286083209fcdd705b2163411640438e1a385c01dc03b00860f4c1e383cd1805044e39682bd0069032e20c840f181502e63c6879518f900ee021803b07920f0460d403b980e0f3c69d40239bda00ea00fc0b90046007c170819d1bd902e632c802387c2008c00f81a509aa328426e40238196007c01181130a0606941c780b901f9044e011801f0eea044c06581a506a20782089c01f004614ec29f80d19e020b82011cfe10226007c772815d03d2151c06885310a5e008a089c01f034a032c2c684168087010c08983c3078a3072089cc1707963542065c01f033a032c2d885950042441481640cb82e2007e00f8ca10226032c18f4113803e044c0f48e8905b60b840ae8713027e044c0f48e8902ba06b40b783ef044505be0f482db0c16071c744816f06de0a0c1b1416f842e151a08bc2e9179a0dcc08b415d9db205ea09fc01f03d20b6c17081131d12071c0bd871303d20b6c305860d003e04fc0a8c4610ca2152209fc01f19420f8426e41179eda2f3a089c01f022613e47754113803e07bc2dc82db057e181c30681c719420a5c08982570286073a089c2db05c2044c3058ec123e9039e470830a81a713fc204401f83d2007c01dc65905c1007e01d81e907f63a2400f82ad045a164412040439a7a34e41e88c048077007c021803b047e086c0ae81ab06de37046e2806301a60a1c2f940d381a61aea01dc043003e46bc021803b05b2375a01dc2dd0c0e18f40d584d5007502c612c80e6808f0b6c15f82408087165c00f403b9b82010a00fc01f03b2007c0f4823e803f00ec00f804711b202c408b86a307c2136c0a88ba9027e239447c823521f9011e0d5801f007605bc1f081e91d120b6c0e382e1045a08a415f80ed053e0a6c106820512e62da45aa8ad3210a070a00fc03b0afa07a474481f111b2011c00f83e106ce272415d42e3883a0eb200fc1e905c207c473b801f0efa135c3c08e61075616dc153c42f013907c60d581f083fb0a9c75341f183d23a2403181e7097a0b8407681c70afa00ec0b782e303fa071417286a303e10b9616d86070c1a0a7c049c5b901250b8e1f084d48577045c15d8b8c82a301540a8413f827e1ab215dc6a315aa029211ac8f70b5a224a0f8c9c915aa08d45b48b55087607c211ad0831d4d010e8ce81648077010c01d81d99bda101201dc03b00860764102823503d21df211ac63304be136c1d48f6683c30e6c21783770e19076601d86330086097c0f0820503d23b147f08047022e39dc0278e610b6e090402a861122521ce439f865d03b106ee65c89da828702b40d84043807606ec11a823f028a01543198365059e010c10881ab167a135468181e30576018c25e8031028634ac32c82e51b8a2f5418b41439a06368c0a1831705d2331215dc211028a0d9416782e31b820c5c0ab8da305f108d60dd8235047f05741704235843e06ee0f482e1020e071c744803b00aa18cc30881ab167a06ec1028063097a44a439c873f0cba07141b781d98c8a0a2414f89c90dd21cf43af85bf0bbd07162db838f1cc106ee0f482db057e3a2401d836d040a090201dc03b03d20b6c170860b037639dc0278546837707a417082db0c16071c744803b020e1aac2a38f6502f607142db815d05c206ac0af842f0e1904fe09f82bb046900ee1f0857d03d20b6c74482e1056600ec73b84db04be04fc0208781037617241348cc70292307a0ddc64511f623a446e88f30c3e10ec1cf86130a5616fc2ab403b83d23a2416d82bf05c20f842c6803b02ba090201dc365059e051418d86bd0d220b6c15f82e10536088410b829f047e057c0d58b3d04d217246738c1f037600ec0ec409385c2)) (q (ReplayFast.packedGroup 6 0xe63b08038802300444c240838106262c2d78a36814b0d1c1a28902810716ac2d689808007004c00185b91fea09cc004829f00c1000e009806d000500e65308a4314aa2824322811a800700e40018083096640ba041c0390006003c88c40399392000c0078055014a020c22180c3139200e41838ab5152e18d455440c394c2290c51b863514a9020e04180f902463a9c18385fb15361b6c49d40a59392003c02a82091392000c0078055010603e409180a51d4e42d47ff84c90185048e183826c81f33da47d98ea68107020c06fc347068a2452041cfb30c6e08344934003802601b4001808301be048c007830701f1048e25c8aa881f312e452a40df801e000c24b809b0025020e0018013001e098c128800f0006125c02a80131392098c06f86110f2e13cc21f8edb1dde118c076839101f21a940b381750592020c183826d1ab62adc374869b0e4e09042df8689024608f2041c6111ed229840f086e90c9e1cd434d87270d1e1c6c11380830b3e1a241f5817e84c7125c04dc4f9087e3b6c7778463214e03e436781750135096625f8259068e0d144424259911e0d24443425184a212e48314251897228c206fc4b901be242c1a2891e81bf0d2406f4241844e0c1c25c8aa4844f12e452940039392003c02a80030413110c36491071d4d000e00189c9001e015410482270a2e18da113c2770e722724131804a8413003c02a8611041244a431b87770bf2187411f8389127610944d142098c221ce41048241044e1ba2120c915068a249a104c7390412083639d86110419082630886e903fb09b41838f6881bf0d1c4c2408394c2247c3dc8920800701540078003220e1b24221804193923a9a01cc3071511000e27c89c900260d940078055008214b42c6877707120e6406f90011ffe1ce439f873b0da61b7c32e843f18aa00e4001804b8c221ba43228b3480071e5c3bb83990722012c1c4858d00aa005c21185bd08da17841ce82890aea08046d78035000605d43718ea6807300e4131895c8073184400b842307ea17841eb82510072099c106808281bf3d1431580df013706ac08a4041802627241b2800f00aa42d489487390e7e1c5c388865d0412010413d828704b101063198055001e27241048631087e13e404d81fd07123bbc34b84cf01461a943ed90a102ea0454020805522521cfc32e8013084609042f0409b84122cd404d8a85060e28ca04dc5bf013628bc1838a8083fb44a439f86df03fa191436e912716d50a1e1438297068a24244868169121d0a5e5308e0f12410a1e1a4834714c2383c4c3427b84c609de496891c84c70d241a3898084b318dc39f865d0dbe1ce4369801708460f5c2f083f50072099c1288083068e2984344898684830a24120424d8de21b4c30886e90bfa11444ec89630f7e2c7a11fd08714b108f62118b28846b18cc84b8ff2841b19241758347131d078625c90ec837707841068cb9037501ce887831100e506ee0dd8b20843711440fa420d8b5a115c65c890901ea260a102c7010dd106ee0f085af037507d657a8b5b13b2274c58f41f1847a12aa0f7cb950a5e10ca0f4c1e90e4625220f4c33b067a24520f3c9bd0b522c0a0f1c639089907860f08b1d0b5e27520f0c5ad0b56271a0e7c1cf139a16ac4f941dd899a372a07ec5ad01f9003e7f0800e83b3109c211895883a30e7c1a141cf8b5e16b459b41c7897221320b0c2af02c1071636a832e8383083c10985ee82f71a246ec9002801b00342004161999217aa088c6a10be503f61a0872a80ff165c8c940478eaa086c0234063892e3a2c0734047885a17d2010d16503ea1292007c00f00fe13f47559075001e01fc01080fd033e02a400f82df0222011c1f084350b920d748aa826900c61dea010c3e1004104062ed85d880c732b40a48bfc804300cc08885c9001e007c16f807f04d200840f485ff05c20b6c30682b30c0e05841ae82df22aa23fc5d0810100c612d426d8d2c82c307a417085b90312096a031c2df22aa0d745d0810111fe12d469680630cb214941bb817a822341d46eb858d0b26003c00f816101fa02bc16f85cd022105862c6860b02c20ddc84a41618b1a0cd48198be880ff41d403f4111802a01f403d835d10f2455433c407f801e007c03f800f02c204440b8416182c20e0c1bb81c5212905860e2801f06ba003c16f8161038e00841f085ff22aa09a40e041c7866a375a0e2c161001e16341f0801f05be0d748aa8269004217fc0e0c4df0f7a34b20b0c00f003e058403fc0fd09ee01fc8514161801e07040198f19038a05c47718ea90b36181c31282dd199217440b08660838b003c0e08381038a17241d1911c838b01f41bf80fc8383003c74381c082233b8c75486071b320b74088816e83830f8400785ff001e05c40e041c384f60ac20e0c00f03821dd43de842f03863a6402341c3803e0d740e1801322a90706007802109bd045e04e821f0125003e83a800e81af15dc1e88c21181d024e06b9067012634ec1da8d3481af19b41d88d39076e34ca049c3c1075e351a02fc11705c5003e007805f03ce078c06b85b9026a3bc415f86070c1a1dac04941b997f606be69383b91a4105ee5fe8d1b078a34a209ad1f704ad018601f85e480bf017c0f48597235d017e007801f06ba079c02f801307c207a433781c504d2455416d85c9097a) (ReplayFast.packedGroup 6 0x1b3485081e30a5e0e64120ceef0d2e117c26e422199b61f0c4df409b898a026a10dc4f91cd60902022ca29143a449c512403f91ce22444e988ce8067003c008803f043200cc05f805500e60112025cfcb14c101167e48ea7009643ea01fc0c9008900ce02280110006003c02a80c90066086c10a803f021d086e0078011008a032402a84b300650866272831104321ebc58742198b56169457040339f9200cc865804b840a438402540338c2213941f4831118821ce40198b0f23fa2b8a102c611023a1ce431b85f921bd04763788204807f16e4104803d0a8a43942b5811d02a200fc12d420d84c228b2022c04500220596007851a817f186c30c86d7017d04962b28b0c808b0044007902300aa01140878125139205942fc861920ba2d442a98b7282cb272431b804b1d4e1ce412686c8824b0114106410f8c6644c2022c011001e000c02a8045021e18bc09b817e808b1e4c007856b024a16c462d807f0b2e0114114837b05e60594290851d070e139a092c011001e000c02a8633024a043c10c9131021e272481186111d7e0b0c56a80571d4e1c9c30c810382062c32087c073021e0a644e49023009718dc39c8ea700960e2c87d42198c5e04dc26481a9225e027c1018239092104963c98011001e408c00180550c220e2409289c9021e04dc75f809f0586099c56a84971d4e1ba43a685fb0e4e1bcc10d4125824a083600885b10b2e06ee3658250824b003c1c4801100060154092810f026e132404f826682a304dc2648164824b466430586030a6e4644746411da2ea132410c8f9a821f01cc14c86370e7e197439c86f12046086c2fe81bb1d4d018e304810f239d015e4e4823d0dd100ce2d285ab166900460198497002218cc0d28003219e14040ce8056802300cc0318011097212fc47740c5873202761c8811c802300cc031809d0022125c00182ad018a026c07c40ff8e3e3b6c77783790d49026e21e840d026e0e9c242839102a1018e04e8033092e003c04d4011813a00442808033092e000c319819d034a015e3b888e100c63b0c1cc839101fe0472008c00304ae027401984970006003c106801111c2046c27981248023003c019820d04b2027424b80030c22088456a8263222200442d7806d023619043748727084612fc253851f00ae238a131c11b0481088627c901d087e3e4c2318822841b02740198497000606ac807820d01f312e407c420d881a402438f409d806618cc895803303561da2019c09d053e00ca0c7ca6506722b5a019c633006605c404e8003018a18cc019817113920274144800f00aa18440d280250cca2b54110403380662c6c001809d018b424414d85cc8067027414f80c51392063c0198003001e015414381e985860d547d481c50c062e7a0e2c2c306aa3bfc6d781c483b31ad4061418f801e000c04e803303560a2402a80c51392063c11e8ad503d23a9c75b86190a0a2dcc13e8b84831f0a244e483551f52185c31b87390e7e19740c7804b1d4e4774364418f8e7e19744e48443041a07642f04033813a0a7c007805500662b540c781ab001e00cc11e809d051201543088ad5018a2724110cea70e6a186482e865d16e616845c2418f818a272413b40c5855a0272019c09d00060b0c1aa8bdd1dfe42246d7802f0066316c87280c504420be47d4862f1ec60c040c781ab054d0276001809d023716346a0409d813a098c1a7863304c605c40d2802515aa272400780550c22067408d42638006098c12bc5b904ba00fc12b900f1f7a088a143cad504ed09ee2798e6a824b10f47618463024909067a283f3087a1304092c0a30cea045204ec003013a04942dc825704ba067472a8185044640747de41258c6602740b889c90482009400780550c22067456a811b81861ce439f865d0dd2009408d8684818b007401790e50249027612080030c66031426a82630b72095c12e803f04f610bc1ca803d06b6027213dcc5b1f7e09b61aa915e84c703141208003001e015413189c904da07a656a829903d21a4c753426d85860d5477f8daf038a065411140c58482000c062826d0b72095c12e8fbd007e088a136c055001e000c12080c504c609b213bc61103d2030c3498e1884a308b48c980450a9507a60f4825084db2b544e48611047a3a9c30c905d16e642645c242679aee475a131c5b10b2e1f248a74251853a3a9a062c2c306aa3ad42dc825d1d7e03140d84241834a000c00780551d7a168c2dc900f15aa08f40bb82991d4d08f606f82fe82ef18bc0bb813902fd089e7de915f05f5082609b84c9090905fe278869481f3129c5b140c39882111a008c4bf0fad000e00182df002216e40018009053e067438a4039853e06743e740118006003c319817f0022030c0b88227004a04343ae8a350c2200e2061c17f002218cc866861102fe000c012800f002204343ae8a3501f200e63a7870b157608fc3f48a8c8023000c0bf800f00aa18cc1868307007205c41048025060e187430886370e7200440128a1513121a143744039801e05fc0018025060e262430e82df00aa18cc0368039147e004650a89891d4e18dc00880c30e821c2c3f4422788fa356c6df84b920ed08260f08dbf097222820bfc0030247069416f411b82360ce41a289ab0dc226bc3d189a68237298400880c30f461b9207cc28f0005030e4c0833b141d)))) (q (q (ReplayFast.packedGroup 6 0x165c830918f10ba00d47e885e7087e0fe4785817113de06dc21082f4868310fc2d8859710ba463c1fc8f0b066900de21f85b700b60e4c26e90d10d2e00dc120810903850b862c685ec84e316c42cb9061231e217401a845f026609c206bc0d71a9507862bd845f0d0106de57286c712b5064e7ed8ff6830f024400b4131868239aa07cc1b706e604c452c85d301f20c4c1bd85d306e2061c4f28345001623bc0fc81e109662b145a282e10e36064c59941e196e62b3430c91e4830f174c1b8827b11dd03e62e9837101f2292452981e11b9e1cfc388818681f3174c07c837b93c216b44ef40f993ca0d1407c437985320de475340f98ba60dc400580f906f319145ba40f9853203e47534373836e0d967ed8b7a86c7163401e820703d6160a198c58d0a5a15ec85941c387c600320b4c58102d106de1b181b7038616b40ebc9c50622263a0e1c4b90016109c0e1862d0b1a14b4848803d040e45f42de81df03d60ef42ee80350e520e8c39d82968387002c25c89cb024a186413b41b786c6174c0eb858d2122081c74c91cb03860be40db833083af3f6c86c81d70c2a299a0ebcb870b022c644fb828b03ae2e321b1c5d306e23f6c1b18a6706ca297a1b8c58d0a5a18021b1c5d306c60dc44f8831306e619941a281f90b890dce25c8615084e0d9447a81f9159e191c78b43658972109c1b28dce86e3174c7ed90851fb6408430a89f7170e0d142c084270ba609a46254363884e0d8c00584b905320da631b83658e821c2c28c43639fb62e1c2c08b7102d22e3217ac5131b3a1c242fe86ff170e11c45b8405b80b6170417a91da86bb0d6c3a98542859b187c3648b8b0a560b92018c01b006204e4166868a86a3150c2a280510cc50d3e7ca907a8687275c07a8912868310f41d08074866f0cdc19c8a2a8337066c31781c4858f0b1c8b5433f81a610bc644433d89ae372a19dc0a308210cd615691671d8d0cbe88f813d05f10c7e2ad8ac28637293c474830f15fd0c5e4798b0b061e297218ac555160d0c2e5888a60860322544c6830f13850bfe46e90f515e50bee2648137074e027c8eb42f38caa28641a3894685e30bc44c6833b14310bc61a283391365082e09b82070b2240f4897917104160d7a175ca67067e2c620b4c1690f710b9621d904908710b8e21d86db12f10b867d38ac885bf0cfc1b48a570b4228e2154c68902d31c3c0b440d39ab20aa45bb400d89fe003406942dd9ff62e1a16cca57218a28e2162c4a310d50856162821485a70c4451d42cd837a0d7a15fc7d1103506160c285088577100c20340b5840e132489791750ac602d2153c77f06261f8a150c191034e13cc314429d827245fa14bd0171f990a3e7f68a60813f0d7c04f41ef8622254c57e875915e1027604e81ee84bb03d416b425b868e24d212ac2b508a50936260812d0a16040a10ac1ff208d07be8028a22816f080c05b40df81be249c1a4898e804703d40114185805a02ca08ec03104a900de6df803680bb007402e405b8882016a08dc685088500de69b803680bb00ac02e410389e60dc476d40f792ee1cc456b40cd859a0e12031c4b31625005e00b8009007d0116259838b040900fe0018011002e00f658d858d0236081c8488229019a070a019ca610622047200bc033007a0d3c0198011001e015431981030f36059430c81710be2011414b8637002e1cfc2df87110cba00fc08e4045806600f40088633001e040c1dd804500c6000c0b8824d02ca186402a855f054e03da08ec8c914c103de2af906b082603da04ec31121d501163198003006600f40818011001e0eec0b88055008a0a9c04e8296808b0e240b286190c661e6c31b873f0dbe1c4432e8185007e0a7408e8044807f0c4418a8493007e061e0b48a60830b0e6431983bb07220fe40f7411da24e3fe2081c03d006636fc008800f0206067c13e40f785763a9a01ec03d0022003c16e82e1007b0a3c008800f00aa18cc308803d042a1e6c0b287930c32086431b87390de20e2c08e845705a6298426185bf002d00f614780330006040c01e86090c1614c42dc8eeb01ee096c16c82bf030e445a07bc03d0c1618242dc8bdd0542097404580f70c71040e0198011001e01543088221030a0b7c209802505763a9c30c86e90e4e040a170c0330022003c0cf810e851f00cc2e7828e85bf067c019428f801e00441108389006601541478413004a043c15d8ea70c3208147f38a4085bb12cc10a428f8c66067c7fb4185851e00ca07bc0f7030a391204ec391073210f4260867501390b66015807704b50afe2dc803d0a6218e4045825a857b16b42d589b6808b011451041658db20bc2019c01100660592153c00f097e12e446288a0852f129c25f87650622227a126c6330f36020c2d58ff8806700cc0088003001e093414b8219054d0aee50a831108910a9e0078055013602fc13e8286853b012c57e8af90cf62b7214bc011001e000c019821b052e32cc18884a714a10a5e008824d0006003c10c803304360a2605f8055050f3f2413bcea70c8a3fb47b4424d80660044001800f00aa026c13b824d04c71d2c13e8ad504c509f66ae831103c1093631980030066026c13b8797049a180c8cc42778f4e00ca131c0bf1d4e0324110c7030441098630d8619109d0936161824c84b3456477b42579ec220ca126c43f1fa2) (q (ReplayFast.packedGroup 6 0x136408c849f03ca00442ae833e807f00c414f81e504e632dc26e850d020500f601885bb1b6d00c60188047025a00c403a8051008e00f431985970b6204440b890610f6200fc0f580870442020e039828880eb00c4023819f00a2011c01e800b006201d400b81eb03be021c03982970e721cfc378865d0146020c18882bd03dd028e81186110dd207d434e804505a60832043c4f9099e0ffc10e839108c101d60288047007a002c0188331017e01b403982970e721bc40eb80750b5a07bc5324075a04609da036c4cf00b5014601881ab008f00f428d8031007a0144156806d002e165c2d8841b008e10b42b9406d8062014415684290835014601881a500a200f4018801703d6077c225806d0c5e3a4c1b8817702fe3e8c07181cc80db00f4028801701a201b400586330c220dc412f80c30e722b5402b406d806200f4028800b049a07a41b8823d05322b5407f89c920d101461b38030807b014403a806d0b1a04a401e406d80da165c2d8906100ea00c47ed805102e2086c04380c70992019e104811d00cd01b60188fdb00a201d481090d901460854264820900da04747e380fd039e2c6437486d113ee3f6c0d48b8f016602dc1b5406780da04dc264865b02a2019c01a866906ee152410f854281fb085403684c90b6e03a47cd819f0cb503a62db8067006a15ec1c7821f0a9101d6074811101d201d40188fdb00a21ec45338b710b2e16c486c8b5d13de40847c88fc709360b42074c0e90c5a081c2c690910a5a0ef410391cb0b9a0be40fb8159027903a603a80511fb62e3c7ed8b8701d23f6c7e38b190b02408413480fc81d33f6c4fb40c78f360c042a681190aba031a051c051032501d601884f91d5600c40ee8a6700a200c40ee90d900ea18b4103858d007a14b423d80e9211607540f58f0b07be3bdc78682b301da133c18f82d706020c2c35982310d820c8c1a5832e80eb014401881dd21b201d4267805b033e065c0e7861516322e3c4bc8b8713ee0b7459d85810516020477383a9172d01d601881dd00a23fda036c4f900e9014601880a3023601442cb85b100da06ac0b087550ae5046e0d283710356066c0bb40a38062028c1568597083610b40598203035629ea063c0810002012670580c7009208b2068d01d06aa471c06840a3806206ac0188fdb06e2028c26d825f034a04642ae80f984d2172464840a3806206947ed8a67006203e40cb83711fb62e3c4fb8b7111fe2e1c4bc8b3b073e12a407784230102000405183ab18ca149463140f99fb60dc42db8393038a0cec86883ab04d217241218b71170e354c1cf8d1481ef009406f40eb8c6e1cfc32e817a80e3421430a8269006f2e346a9807f170d00c601b803101ee027400580eb06c601c40878b7313ea186413b812f03cd03ae07b8fdb01f200c401b85070b62165c4fa800b04fa04441ae91ed01d613546a48379073e178c0f340eb81ee3f6c018800b006e03e4283811102e216c42cb9061013a463c42e8041006a117c131813301d503de07b81310222046a07bc03701f22de201bc037006212e40058fdb01ee04e40b88051024a075c30c82870b520a3a09cc0f7006203e435f40f7806e03dc098c06d0b2e04c4094c1eb027103de01b8031001603e41b880f7004a063c5328b8515ae0c4c30c864711fa09ec5ad89f1025103de1b88037006212e4005861101f229945c28313188223f439c81f913e203da01bc037006212e40058fdb0222165c2d8817105320d7408d9023032a13545d48d491d4e06dc1cf8124836f012c2d489ba832b3f6c01b8111023600c400584b9053218dc3a0870b0b2e16c48308171231e217401a8195036e3f4413141b7a18a1e6a0cac04109ba016a08dc597055a367c2e88cc922ae080c8f5819514f501060f08531012900de018800b097203e488480370c5a081c2c6852d06e211ec38e9201043209da01bc0f9006212e47ed8037170a046c53284b90c222dbc5ad89f1059900de0059109006e1b2408d804080a3417c2c48b1b00a204e6103840b07f245ec2e341318b2e16c40368d9f026215ec19a413183d618bc2e383f90272455c17e403180620d92088c62d20be1624120407f8a5617da038c4f3026100c67ed8a671fb601c40de81b702e209c40d9820b02e209c41a785b10b2e418401882c322ea0d4475f82030a5e01fc83881750b8e06ea03fc26522ae0442018c17104e2408430a8031053a27bc3a686b7006216c42cb906102e218bc128807f03c60754159897904ba2d72128c1370b62165c0f5806704a247ac1af918c853b16c42cb90611cf204fa138c5b10b2e4184222862f00da367c0f582710a5a1a9a138d011066a455c2e8813f0406447a0dec0f91fb62e3c2cb81bd0c5a417c120c20708f506f67ed80f9171e05c44fb8b3d069e18540de9021048227bc3a782710d1a2d0c4b387e5164509c61718b5c84830b0c2d8859720c239e42bd82cb006906f62cb85b106ba41841218b7109aa2cf46a98d11170d01c621f8071036e165c2d8918f10ba41841fc803509c63c2c09c918b037a455c76382cb053906de07c80e79fb62e3a038c43f01f23f6c01b8071092e12840738dbd16da0d0413840719fb600dc30a80f9171e165c2d88171231e2174830834f006a09041c483411fee3f440db850507ee0f642f389f712f201c459d41b78b62) (ReplayFast.packedGroup 6 0x58c39240338b3602c2014c029096e2a642588aaa806302e40a381be805b003c7fb402b853e1f3a014c4b7116d00661e883b717e5005647a839f11d500465ea82248017003c00880190052005400580b5015e00b45ee82fa802b002c09b80af002a081c81e9180802b00c40058dc70056002c03d83a5082616c400a8033021e0ae40c58045040a101c1c484f522a500ce441800a8063002c05781810016371c015813711060ae45ee800b002a02bc054807d00f201b43148e9f09ee00c4203874b008900ae01683a7081900a6015811100320044014802b007e002c79a807b074a113c3ab8597015e17440b88083006500fe01487a7005500ce01683ab002a01f403d887910e2074442b402b801600b41708019002200a4015800b1e6a220c00a807d00ee01cc05f82bf057218dc39c873f0de21b7c573840709f616dc3d58409083e0e246ab87d506222072015c00b1e6a1d9c0cf800b0062005444180bf057e129c1434029803200a40058ef502e2162a014c0190022002c01682e10056002c7ed8015015201f403b843700520afc15c806307120e2c15d402b801600b4170800b0ece0c9c0154029805221c2015c00b0062005443a802904fa02fc8bc8286805321e442b887d02d2219a00cc011035600641038593001601e480e8029212200ac89791cb054205c414e829080570064103862d0b1a37f41ed800a803306ac7ed800b006604dc317807b04e601e480e80af0f2e17446cf819d003200a4016802b074e3f1c4418fad002a111409f849100ae125c39c8c4110e900ce0058fdb00f2407405785d11b3e01ec1398f5d04a63eb400a803304c23a9c16281c68067094c03887de8023003c00840319ec2095c2d388768023002c7ed82a71105002e007804b001600c40cf801100161b1401881a51fed00c6008800b006200242dc80330992085403340338066004400586c51fed00ce008800b006200fc03a400b8062011c0f2801702d600c4008804703ca005c01f86bf008e00c400881e5002e00fc004800b0066026c08781250c32031a019c09d0be2059401984b90a4e373a01fc1e50b720a7c199808d007e13a40288223042a18e4074403f86660234139862f03fe080c01f82450c720b0c5ca40478062004404280470112173c00481e51b8e034c2178fdd054a026c7e381370b7240842e48269163225e43748ce50e0e111404585490a9614bc2b7857d092e312c3c48b76811715ac646826705aa125c16c408982d6079404280890369011e0188011010a022c2dc800903ca18bc2178fdb0bd20c54023879b01a616042d591b51f8e0bfc3de84df222a338c5d183dd19120b545158fdf218a1cbc16f408b80620044042800903ca02247ed862309be06cc08e80a701820c9414a821704fe382417c408584e6027c047829f03ca09cc65b83330b7210bc06984e903fe080c051808501160612051c5b903ca13a410181ff053e09cc65b80a30f7a157426f81191911028e199862f007e03140a58696811f09cc047809f842a06440fc8244811f0ccc04681e5053e029c1398cb70b72002427481ff0406023c3de855d1cee137c07c408f866602340f2829f014e18bc6c8803f022901b62b4809e80a318bc16340118022012e0188ef502e20322008c011006207940368017012201440d58073001202fc005808f00961b0c39985a50baa08bc0608286811f00c40f28009002201440d5806d002e024403980bf0d7e079400b84fb0122002c0d585b9001218dc39c86f12196049465c838901d60a3a036c01100a23cd40368b8e80cb08bc032406d8022014479a8b710022014479a806d211a0044028806d014600c40d58f350b7200240f285490a522e342d2808e814700440288f35014616945c640a38022014479a81ab00da0e245ae902105d6430a036c011006201440d58f350b7200240f284cf00da0a9412c83990722021c1fc81d3047608bc0518b8714ce2e34134861500fd028e19b8ffd1431023e7e38b5d14ce3e4481082eb05c901467ed80310012079400880a3167a01440478b6d16822d94526800b002e1b0c620819d0e72259437891b1071202da047c08f001601447ed80a3167a00c40048b6305322d9c5b585270c6d023e0288fdb16e101467ed80a309aa2cf4018800903ca014400b842f01a6023c59b8b5916ee2e0c88a839f0ea6350a047c1e5002e023a028c0c300a2028c01880d1071202dc35f40d18016018c5ad40c381ce014601880a31fb62cf4061800b0c3618dc39c86f10012014421d8451071202dc0b580c7850e169414740c39fb600c4047c009011e2e1a05bc5b903ca152429786030c164344139833304da089c046863e81473f6c01881e50022024400b8b71006200447ed81e50122005c5c7803103ca004404880171fb600245c38fdb002200c40f28091002e023e5bd8169171901465a68b5102d22d5a008c0110062014427e8eea80a300c40f28051002e00447ed800900ea011c18d863b0f36160421182a9061501d62dc829f04e63a940d681db04d90146008803109f63baa023c165062d00fe13980e30489004601881e5007e005c7ed80090022011c18d85e9062a0c5c0b4830a808f07942dc827309d207fc1018173048900fe7ed80310022023c1998ff6802300440d9403d884e1d0438581c8802300c401e803f067a))) (q (q (ReplayFast.packedGroup 6 0x23fa019c0010a7e0a3200dca39124a02044c64019801e001a008c8a9000f001c182830d003601bc2c7859b0016018c39280331d52189c00c850f028a0ea40a08a61012a29440938a5f131e286c1cf8231193e36bc0084095806600948ef406f800e0c140378019000e0c14186801b0b26376c3138095013a298204ac007060a025204eca5f02d2294200cc1450032001c182830d0b32006a003c09d028a001a04ec1450b32000a04dc57914c9025e0568436812b007c532408b87fa10ba036c08b09f218cc04a802d000214fc00f806d0ccd0256005812281273a9c0058ffe811f0c0c001406d809a01b2046c8bb001601644554029868a00a202cc30700b101b603684688117170400b4089803e22a2042c00b04690176005907e80b71d9c02d40418ece0102017c02f00b901ee05781f080ef11dc0cc407583ca05ac00b403f8b1e00fa039c597016101c614f827303ca32da035c00b0255019e30a83450b5a1d3a024c00f010900ee2d5816c8063311c03940298b5e1d32010c1e50012002c151401b801e299a00cc0030002006418288ee803300040078a588007000c00580011559001e00582351579000e00c801f000e18f4301800306320222001c00b0036001c00180210052190c000902d0656093c6da800b0282028412483a90465008631e8603000240b432185b106b1001e00d801900021ac4001801b00ce0064000800b085e12ec0148007004200c401d8e03191100ee0a78319182d00c600591650002137426f824908b600e41cc8031031a06c2018c00b000202b415581a1027603948ef85150e910086000800b004200c472a803b0466120426e4031806234e463383ed1a9d00c6000800b09ba12041198e0300e23622010d0090126008426f4007800210bc0018067000e395418c865900624024049869709bd001e000842f0006019c3b180a101da001c1248048800f00042178003046640246ee800680cf002c4fe8313151501260058c8902aa196465f8149076500a62108112803700640018001001615ec743801b1be613fc08c807709be433404a809b0052323c7f283a719120edc64140298b6e1c1479681190136137c6478ded1fca2f1c1e88c88803716dc0018001001601ec04a8d9f055a39e42fa842b00d629ec392856d0e0a0464014809b02de320c5e383bf191d0066001800b011a0c3c0078a0a8007002c45c400180060064446800300020d9c46940018002006c016802b801600aa00dc0750003000c44b80010036000c47f400180320f9c024800f010207ec08c85710001006e319802d003e18cc0058f870007023c04584c70016000c00d854f0fbd006e04584c7005a06b404b806b0036019c04584c7011e000c01681ad0e8a3d1400c8e55013a025400580a301020ccc2e140978006022c263802d011e06b400c876306ce002c2e18095012e028c040809d013e3d140a681531c062eb2051c00b20ca28e204fc00b013a3d142608e0317720524624409d8aba1a1a001c08b098e00b404781ad003202540058313061a1f0425f80030ec625ec1b3809713fa020402a808f011600645dd8c69029e1304343400380d61d5400d80670005023e04584c7003e00b2045c08b003e023c04e809f060a299a04fc09d011e002c55e409d813a0c4c0058ff2813b007c0454095812a0c14186800f1249025600589390626003c48b408f8116006400581fb1b6a18f400f86030232023c04a8933126224bc48b839f01e60ea46428581126e0ab439290071c86106a04ac08f00162a8c0058db5011e2acc005808b1b6a007c00c81fb0232023c04d8643012a0e7c1d48c850b022aea04ac0b10032007c08c800b055a1c9429a8e55075202544ca8999132e266c1c5839f1cae31ea04dc0f101de27fa04ac2ad0a6a00040408a81150a0e7c3388c84811f0c14045801f14a207ec045801f060a291c182808b003e36d4047839f14bd023e21d81270032022c00f8643092e18f430b830508ea1bf43788791124d022e00c802d0c8607ec31e8625092e185c007808b001602341878a0a811b002c53f408b860a0c2448d8a1f1442289421d8791024e0e7c149406380c6002c505806f861228b2031c00b060a0c3c53f4019834a00b400c85250c85016600788a8803300640d2800b22060d8413c828314f5006631e86070c8607ec031800b034a006406c832d1abe1a7c0d1827514f500660d2808b0c7a190c0fd8063098e0ea4005814100b21edc00c4059834a022c31e864303f6018c26383a90016016405081010d520d341cf83531cfe2f0a02cc4c703f6190c24b863d00c60ea404581a31e6206940bc861701da06246f58c930016035c00c8059069900660dc80191a3a0efc5fb405984660e2402c800b0d521be421d839f08aa1bbc37d8475029204845eb8bb30196302c5ed858100de02ec8d18df717e20bdc5f6408b8c86395c31e8603011337b42a3405180a222d2042c00b04dd020e156841a80f7165403bc63d0c86180c313809509ad009e174802680eb18f4301853280e73dfc14281c0809f013c03c818301ba0e3408f407189be140433e406d82320454070846080cf15ec2e3832480c7189431584da80c3002c13540578016003c1354051914a0c0c465404b86862632023c34f1f2a249201cc00904e60ccc14f81e50072018201fcee30b36) (ReplayFast.packedGroup 6 0xb602185a9015a021c024864b0c9a00240164049815a0122059ccb908b2027a056c5a50085027e1cf858107a901f605b85811895013e3a7870b01da013c3f440798356031a032c5cf00b5013e21f84f320b100b603980830086169403f822f04e5009601680250032067c05f402d809e002c016805700da367c0328061855a026c2eb404f810600b41678061014a00b430a82cf008e01042d68017013e01d48958fde809b032c035402d801e00ca00ecbc519160efc64040179ba6005c262802a802f005c2798ec2802f374c015843d09e6007402680fb002e0e440ef85c709de01e4276401d803a0244068401d803a374c0168dd3003a042c030401d815a374c00c80bf098a00747b7843d09e6005c1c88607231206ac0278391018500766e984f3003202fc26281ab002e0e4407d810901a610f40d3824b01ae01f40598035003a1384061c3e50185035e2798017098a10f46bb883081a7374c6df802a815b002c701810901b613cc05685310c7201e406b40ad89e6002c0568e03002e0e4408480d3087a036403c867709120f941ba40d989e6002c0568e030212036c21e80d72142122425240d7802e10f427784ec81a7002c0488e0281a3374c01540ad9ba6034c068839307320b6c06c8dbf0172035c06e85b9026a00cc004822f0c2a02b403f40dd9ba6034c068839305b603646df80b901ae10f405a824b015e00cc30a803681b3002c70140d781a2002c21a80db073218e48cc40d381a2002c21a83990722036c7018157006a072c27986530a7608a2068c4f31ba6005c01540c389e6392a03ec07900fa392a03fc0bd00fe010a04cc0c3013101fe057807e819b00640ce80be8193173c01240c5834a031406482ed001e15c2064c1a5001e0324065c03301ea016a064c0c500d5031e000802a818b01bc04f40c3907e021204fc1ab0055004e038801280531854014408f800e023a028c031013d008e0058050803b007401140c186da289a028c00700a10286005907c8037185400d8b98808b01140504055a052015202fc2b7056a017a032c305017d004e00980648037004c00d40bf802623fa025c013009502f60098b86806f004c01b40bb80260bc2023c013008d02e600982f2816f004c06940b58026073a058c0130bcd02be0098268815b004c15240a98026354a052c0132041028e00990848143004c4f7409b8026220a04cc013164d024e009896a811b004c4eb4087802627ca042c01313c5020e0098b8e80f7004c59d407780262b6203ac01316f501b60098abc80d7004c5ae4063802626ca02fc01314d9016e009897880b3004c4ee405580262632022c01300e60a92021c0131719010600989f6807b004c5b840338026299a015c0130151009e31880cc8027002c009400180020a02011c0ad00f5005e2628e8a8003134c2cc80008027003c319801709d6004c24b84b9219e016c013806a802718cc00780170b2e016401180410026009e2d884eb0b2e0df2011c01700aa003c3198171004629840078055002e18cc0b88c9d004713ac01080130106107c0138307014a2a6c4d1893b0b52008a013ca591f660da200bc055001e07f400b802b00660114013803d00be026c753861d0085017e18380430b4a2aea021cea70bf642d454d8f370a5a0e24160403d94c2420c1838637152a2a9c01e8ab4804f003c0198055002e00ac0fe80130f0a009c85a805f0086298202fc0170f0a42d4009802709fe0e4c0078045006616dc02a805f060e299407580a280bf005c3c290b50026009c007803300aa00ac0fe81f2808b0d9c00b4043860e267486a8ab48067005c24b805b015d00ae1b3802b092e016c867402b80260284004807504e608bc019802b14ca0d1c3a8403394c20c1c12d402b8baa1d0c559402780c600aa00bc013001e18cc00b81e5004e00cc021802501be003c3198013002e009c02181e5085e27240fe805500ee0112021c4f9016a194a019c027002e077c0f281eb03aa004c02a800f000e18cc3fb821d0086017c0438033000222a4046806d01da163415b849703b20b5a02fc00f004e0154217805f00ef12e411f405f8026005c0f2804315aa2724022cfa51d4e024c85a9107010a2a342c684c508463542021c007021a08f4183819d1151009e00b81e51392015400780b1219e009c56a86651d4e18740224027802e079400780850026069c013829b06da19cc21840278026003c02a801703ca02c40128085034e10bc0f58099063a433c0ef863306de368c1ab8027008613540ad805f046e14b431580770641017e31980b109aa005c0f28025085e003c4e480550a72084c29f807700be011203bc077065211fa021c1eb0086163429f8239022d009e10f821102c636246348d191a06345c0138cc4816b14f40d580588163004c00781ab010902be00784b3205e4462022ca9b151a282c4d183450089023e04788a88153006447f409d885e18545d3809d14b10196004827300ca2e1a053c5970d5501660038058806300c415685b1055e13ac7a181b48063165427585b10bea00c4067914f0c7a180c05e9006806316c42ca8593045600c411640a394b2261c52d85ad00aa3da4390800b0e8e07b2050c0f70cc9027e02d84eb0b2e010426e409d884e120a044cdc701110256268828080df1334140406383ca061a02cc00300b2)) (q (ReplayFast.packedGroup 6 0xe00881e5001a004c00080030032002604b8008800700040088013001e1d5406780028023003400885450c060052008c001002616dc008400980121d22008c011085e005c0024019801e000e00180048013035400440078022109c5328abb06060072001c007000622a421380188007000c011401980060172004c00305610016002801b00320254004401b800a164c002800f0026006c00f830314ca006452f85811b8e1664528849b073e02cc6a3838907160d6c9008a3a803f00142c980050b32008424d846b003e002c559839f016616046a3838907160d6c9008a8c8043002c5518e050009007e00580131575006e0028013003a166400d401d80062c5a00dc00500060064013801b09962c042688af50876003c2a8849700162c3453f8a2d073e02cc2c082b51a8e0e241c5835b24022cd45d2802480330014001800f0032166404788cc802f109c89040158c7a0012008c00f0006028452c40098006003c00590f680070014001800102fa000c008801516b6001403880090002000c0088b4d00720d1c00a84271f2e43ec0144011800a0054005802100120a0424b85991bb6180c0088389002e00744bb8abb00622ce200ec0051b8e009c008875307121664140815f000200740158b7316c616041cf8c84803b00146e380090502125c21384870069005e0028dc7004e00443a983890b320a040af8163002a002c000800900060f9c21790e5020e075400b84230066007407a8034802f001400a800107ce10bc140815f02c62de40168421003900460028ddb0c0e01c42cc828102c600546e3800b0002009c0108009092e00bc008801f03aa0e2c0ae823706da0cb400b866b006e25b200fc005001600840048281092e166400f801112ba2c9454681d504a900e6001802112c500de4bb80358042109c4b48005004e00841408497016625c2019c005004200044b68003169a00ac00a8dc70016009c0048281092e115c33586f5056a1b7c54e8aa5013e2aa2018c2b50b6e40ec335402d804200240018b5b01ea25da015c0c5004200240018b4d01ea25b2014c0050006002430a8281092e3c5c5a640258c4216fc295839f0aad008600281a5000606740be4017856e0ad45374011800a19fc31e40098022002400ac0150009002600b80050b26003c00882ed14b2000c0048a46802f003c00180170716291a00bc00f1476009c0078003148e005c1c4801f800a376c2cc8024802f003c009800100122962000c0010009002600280090502125c0078a5114ca297c21380b2802b3bd401f4011801e0042004c005001e001c0444003800a16640028003050213440378e2b000a0a04268800300de050c2c98c4723be1d22001c0050a02000c006863d0c0a119c0378008800714043298005002e0a04268853b188e050422e806f1b6a1d4c0d0883b0e4a022c014802b06de083c0028281003e134400380031152005401083bf07a2320416a8ce08043008417381ae80570a0c06087b4802b001414084d10006007c0038017002a2f3c1738bf280530014140853b09a2068441d85410451009e2c98004804b180c900402199760ee4661401b85020012009c031000900362cc800580ae01e40024009802e060c28684a4800b00140058049001a00b400980090176006c019805f0726004c05180b10c2a193c35c869701da0bbc16b401b819a001401680090176004c21f84f30162002c024800d016a10bc05b80ab0036193c03d80830d7200cc02f802107121a5c0298776804300ac0144005800a0026004800c800b0324024802d0026011c0028605004202d401380a50e9e1bb403a808300f6010402d83f101020f6427984ed009e059c012402b8082016c0408b9b084900a604c8092804f00b4013402180261e140064005801a004c296858d004207ac0ef800510ba026c10e82c90c1d001600680130f0a032401081df03d607540168047001619442a080a5002600cc04d807b008201b40028029056a03b48184021801a16340098785002e362c3bb865107320e4423d8201087e026c01040278c2a00ca006c027001a0ab403c85b11b3e165c8b34027802600ec006c02b004e011403c800d015e172405e80c900861914016809d001600e4023807d0105009e03c800d002603241c98767012216dc24c90d103ca07ac07d81c3006900360168037002613fc00b83930ece02442db90d103ca07ac002810508be002c013800c806f01e405785c9005a011404e800b007202ec01b403b802e0142012c34919a5008601a817522a1004e02b8013003e00ca009c057007a00ec012806300aa0b3c03080b90c2a008402180b10e6a1c6c009402580960d1c03280248097015c01280a50c2a01540108058804b029401e804d00c218541678021008e02140128edf009500f6052806100b600f402a80670dee01ac02680f51df601d201ec24700e6009401e4073807601da026c07900ad00ee030861500420ce432380550c9e1ae439a86eb056e0c7416785d3010e01ac026805b00820b5c0ea803b015201ec3d9807e80b31cd438d807280970184167808d00963bec02c408780423e9c38d805700aa01ce009804280c3006405f819d00ad015602b8083009300646cf8061017d00b600f80568043010c2d4802d009201cc010805480e7029c0204049808616a401680730081) (ReplayFast.packedGroup 1 0x16009c001800900d2004c0008007086e0012003c0010026003c0034009802600040078009000e0012004c01103ca003400980010011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25860 : (runProg 6 (evenMask 217) (s25860,get4 s25860 0) p25860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h94 h100 h103 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25860 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4360,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z947 84),Z5318,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1971,Z6857,Z1971,Z1971⟩,(R u57 Z2948 57)⟩,⟨⟨Z267,(R (R Z4730 u63 63) u127 127),Z267,Z267⟩,⟨(R u71 Z1171 71),Z5455,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2224,Z7153,Z2224,Z2224⟩,Z3430⟩,⟨⟨Z476,Z4921,Z476,Z476⟩,⟨(R Z1392 u92 92),(R (R Z5624 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2393 126),Z7624,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3754⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5197,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u65 Z1700 65),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u36 Z2672 36),Z4056⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1015 84),Z5343,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z2041 36),Z6881,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z314 7),Z4792,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1220 84),Z5478,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u36 Z2247 36),Z7234,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3517⟩,⟨⟨Z497,Z4947,Z497,Z497⟩,⟨Z1461,Z5722,Z1461,Z1461⟩,⟨(R u80 Z2493 80),Z7780,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3824⟩,⟨⟨(R u80 Z798 80),Z5220,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1791,Z6597,Z1791,Z1791⟩,Z2741,Z4192⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1073 u117 117),Z5377,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2117 121),Z6905,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u7 Z344 7),Z4828,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R Z5517 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,Z7284,Z2269,Z2269⟩,Z3589⟩,⟨⟨(R Z544 u79 79),Z4974,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1515 62),Z5758,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u114 Z2605 114),Z7822,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3863⟩,⟨⟨(R u65 Z840 65),Z5244,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1829 36),Z6740,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2848,Z4256⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),Z7012,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3351⟩,⟨⟨(R u65 Z422 65),Z4869,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5604 u117 117),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u109 Z2325 109),Z7547,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3658⟩,⟨⟨Z587,Z5019,Z587,Z587⟩,⟨(R (R Z1604 u79 79) u127 127),Z5800,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2649,Z3990⟩,⟨⟨(R u114 Z899 114),Z5295,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1897 u45 45),Z6810,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z2904 u64 64),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4368 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5324,Z958,Z958⟩,⟨Z1975,Z6863,Z1975,Z1975⟩,(R u121 Z2961 121)⟩,⟨⟨Z289,Z4738,Z289,Z289⟩,⟨Z1182,Z5461,Z1182,Z1182⟩,⟨Z2234,Z7163,Z2234,Z2234⟩,Z3452⟩,⟨⟨Z481,Z4928,Z481,Z481⟩,⟨(R u28 Z1400 28),(R (R Z5637 u63 63) u127 127),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2427 u45 45) u63 63),Z7641,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3760⟩,⟨⟨(R u80 Z689 80),(R Z5204 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,(R Z5869 u117 117),Z1712,Z1712⟩,(R u114 Z2693 114),Z4064⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4468 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5349,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2070,Z6888,Z2070,Z2070⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4798 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,Z5491,Z1224,Z1224⟩,⟨(R u36 Z2251 36),Z7262,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3531⟩,⟨⟨Z514,Z4952,Z514,Z514⟩,⟨Z1485,(R (R Z5737 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2507,Z7790,Z2507,Z2507⟩,Z3828⟩,⟨⟨(R u80 Z802 80),Z5225,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6695,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u62 Z2781 62),Z4204⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4588 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5383,Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z6913,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z364 71),(R Z4834 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2275,Z7329,Z2275,Z2275⟩,Z3609⟩,⟨⟨(R u28 Z554 28),(R (R Z4978 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1520 62),Z5771,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7828,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3874⟩,⟨⟨(R u65 Z849 65),(R Z5264 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1833 36),Z6751,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4272⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4670 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1141 7),Z5418,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),Z7032,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3373⟩,⟨⟨(R u65 Z430 65),Z4874,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1349 28),Z5608,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7569,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3672⟩,⟨⟨Z620,(R (R Z5028 u63 63) u127 127),Z620,Z620⟩,⟨(R u28 Z1617 28),(R Z5812 u117 117),(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2656,Z4010⟩,⟨⟨(R u114 (R u84 Z905 84) 114),Z5304,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1925,Z6817,Z1925,Z1925⟩,Z2920,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4416,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z5333,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),Z6867,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z294,Z4775,Z294,Z294⟩,⟨(R Z1205 u20 20),Z5466,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2239,Z7169,Z2239,Z2239⟩,Z3489⟩,⟨⟨Z485,Z4934,Z485,Z485⟩,⟨(R u28 Z1407 28),(R Z5648 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2459,Z7669,Z2459,Z2459⟩,Z3789⟩,⟨⟨(R u7 Z719 7),Z5208,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1746 114),Z6029,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u84 Z2699 84),Z4084⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4540 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5366,Z1032,Z1032⟩,⟨(R (R Z2078 u100 100) u103 103),Z6893,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z328 71),Z4808,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1232,Z5500,Z1232,Z1232⟩,⟨Z2255,Z7266,Z2255,Z2255⟩,Z3550⟩,⟨⟨Z519,Z4957,Z519,Z519⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5747 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7798,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3833⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5232,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u36 Z1821 36),Z6723,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u126 (R u114 Z2809 114) 126),Z4218⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1090,(R (R Z5389 u63 63) u127 127),Z1090,Z1090⟩,⟨(R Z2157 u46 46),Z6973,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4857,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u28 Z1291 28),(R Z5581 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2284,Z7388,Z2284,Z2284⟩,Z3615⟩,⟨⟨(R u28 Z562 28),(R Z4987 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1578 u63 63),(R (R Z5782 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2620,Z7844,Z2620,Z2620⟩,Z3878⟩,⟨⟨(R u65 Z856 65),Z5270,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1837 36),Z6758,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),Z4280⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4704,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5432,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z7048,Z2210,Z2210⟩,Z3386⟩,⟨⟨Z453,Z4895,Z453,Z453⟩,⟨Z1381,Z5614,Z1381,Z1381⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7603,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3708⟩,⟨⟨(R u109 Z632 109),(R (R Z5050 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1659,(R (R Z5816 u63 63) u127 127),Z1659,Z1659⟩,Z2660,Z4024⟩,⟨⟨(R u114 Z909 114),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1948 u46 46),Z6832,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z2928 u128 128),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1006 84),Z5338,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1995 7),Z6875,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z298,Z4785,Z298,Z298⟩,⟨Z1212,Z5471,Z1212,Z1212⟩,⟨Z2243,Z7223,Z2243,Z2243⟩,Z3501⟩,⟨⟨Z489,Z4938,Z489,Z489⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R Z5652 u63 63) u127 127),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7728,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3805⟩,⟨⟨(R u7 Z725 7),Z5213,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1758 114),Z6081,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u114 (R u84 Z2707 84) 114),Z4110⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4556,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5371,Z1046,Z1046⟩,⟨Z2083,Z6897,Z2083,Z2083⟩,Z3105⟩,⟨⟨(R u7 Z337 7),(R (R Z4812 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5506,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2259 36),Z7275,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3570⟩,⟨⟨Z535,Z4964,Z535,Z535⟩,⟨(R u62 Z1507 62),(R (R Z5751 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u114 Z2590 114),Z7808,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3859⟩,⟨⟨Z811,Z5237,Z811,Z811⟩,⟨(R u36 Z1825 36),Z6727,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 (R u114 Z2816 114) 126),Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4618 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5402 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2166,Z6980,Z2166,Z2166⟩,Z3322⟩,⟨⟨(R u1 Z398 1),(R Z4864 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z5586 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2291,Z7510,Z2291,Z2291⟩,Z3649⟩,⟨⟨(R u80 Z577 80),Z5005,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1584,Z5786,Z1584,Z1584⟩,Z2642,Z3974⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z5276 u63 63) u127 127),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1871,Z6770,Z1871,Z1871⟩,Z2888,Z4302⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5438,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,Z7114,Z2220,Z2220⟩,Z3424⟩,⟨⟨Z469,(R Z4899 u117 117),Z469,Z469⟩,⟨(R Z1388 u92 92),Z5620,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2386 126),Z7613,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3715⟩,⟨⟨Z652,(R (R Z5056 u63 63) u127 127),Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R Z5851 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2664,Z4042⟩,⟨⟨(R Z940 u20 20),Z5313,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,Z6852,Z1956,Z1956⟩,(R u57 Z2938 57),Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4362,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),Z5320,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1972,Z6858,Z1972,Z1972⟩,(R u121 Z2955 121)⟩,⟨⟨Z268,(R (R Z4732 u63 63) u127 127),Z268,Z268⟩,⟨(R u71 Z1172 71),Z5457,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2226,Z7154,Z2226,Z2226⟩,Z3443⟩,⟨⟨Z478,Z4922,Z478,Z478⟩,⟨(R u28 Z1395 28),(R Z5634 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2394 126),Z7628,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3756⟩,⟨⟨(R u80 Z679 80),Z5199,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1701 65),Z5866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u36 Z2674 36),Z4058⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5345,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u36 Z2042 36),Z6884,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z315 7),Z4794,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1221 84),(R (R Z5480 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2248,Z7235,Z2248,Z2248⟩,Z3519⟩,⟨⟨Z499,Z4949,Z499,Z499⟩,⟨Z1469,Z5723,Z1469,Z1469⟩,⟨(R u80 Z2495 80),Z7785,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3825⟩,⟨⟨(R u80 Z799 80),(R (R Z5221 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1805,Z6675,Z1805,Z1805⟩,Z2772,Z4194⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4580,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u117 117),Z5379,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2119 121),Z6909,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4829,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),Z5519,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2271,Z7285,Z2271,Z2271⟩,Z3593⟩,⟨⟨(R Z545 u79 79),(R Z4975 u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u62 Z1516 62),Z5759,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7823,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3866⟩,⟨⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1830 36),Z6741,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2849 u63 63),Z4260⟩⟩,⟨⟨⟨Z141,Z4664,Z141,Z141⟩,⟨(R u7 Z1135 7),Z5415,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u122 122),Z7017,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3353⟩,⟨⟨(R u65 Z424 65),Z4871,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z5605,Z1341,Z1341⟩,⟨(R u109 Z2334 109),Z7557,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3663⟩,⟨⟨(R u80 Z590 80),(R (R Z5020 u63 63) u127 127),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5801 u63 63) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2651,Z3992⟩,⟨⟨(R u84 Z901 84),Z5296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u109 Z1902 109),Z6811,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2910,(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4382,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R (R Z5326 u63 63) u127 127),Z961,Z961⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z290,Z4749,Z290,Z290⟩,⟨Z1197,Z5462,Z1197,Z1197⟩,⟨Z2236,Z7165,Z2236,Z2236⟩,Z3454⟩,⟨⟨Z482,Z4930,Z482,Z482⟩,⟨(R u28 Z1401 28),Z5645,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u109 Z2428 109),Z7655,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3762⟩,⟨⟨(R u80 Z691 80),Z5205,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u36 Z1723 36),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u114 Z2694 114),Z4068⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4516,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5350,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2072,Z6889,Z2072,Z2072⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z319 71),Z4799,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1225 84),Z5492,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2252,Z7263,Z2252,Z2252⟩,Z3545⟩,⟨⟨Z515,Z4953,Z515,Z515⟩,⟨Z1487,(R Z5743 u117 117),Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z7792,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3829⟩,⟨⟨(R u80 Z803 80),Z5228,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1817 u103 103),Z6713,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u62 Z2786 62),Z4212⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4594,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5385,Z1079,Z1079⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6928,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u62 Z3188 62)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4835,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1280 121),(R (R Z5558 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2278,Z7339,Z2278,Z2278⟩,Z3610⟩,⟨⟨Z555,Z4980,Z555,Z555⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨(R (R u114 Z2612 114) u122 122),Z7830,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3875⟩,⟨⟨(R u65 Z851 65),Z5265,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1834 36),Z6755,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2874 u103 103) u117 117),Z4274⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4672 u63 63) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1143 7),(R Z5427 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z7041,Z2189,Z2189⟩,Z3382⟩,⟨⟨Z436,(R (R Z4875 u63 63) u127 127),Z436,Z436⟩,⟨Z1358,Z5610,Z1358,Z1358⟩,⟨(R (R u109 Z2345 109) u125 125),Z7574,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3675⟩,⟨⟨(R Z621 u45 45),Z5040,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2657,Z4012⟩,⟨⟨(R u114 (R u84 Z906 84) 114),(R (R Z5306 u63 63) u127 127),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1928,Z6820,Z1928,Z1928⟩,Z2923,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4418 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1000 84),Z5335,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1990 7),Z6868,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z295,(R Z4780 u117 117),Z295,Z295⟩,⟨(R Z1207 u20 20),Z5468,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2240,Z7179,Z2240,Z2240⟩,Z3491⟩,⟨⟨Z486,Z4935,Z486,Z486⟩,⟨(R u28 Z1410 28),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7671,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3800⟩,⟨⟨(R u7 Z720 7),Z5209,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1755 114),Z6031,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u84 Z2701 84),Z4086⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4544,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z5368,Z1038,Z1038⟩,⟨(R (R Z2079 u100 100) u103 103),Z6894,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,Z3071⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4809 u117 117),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1235,(R (R Z5502 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u36 Z2256 36),Z7267,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3563⟩,⟨⟨Z522,Z4961,Z522,Z522⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5748 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z7799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5233,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u36 Z1822 36),Z6724,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 Z2812 126),Z4220⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4612,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,Z5398,Z1101,Z1101⟩,⟨(R Z2159 u46 46),Z6974,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4858 u63 63) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 Z1300 28),(R Z5582 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2287,Z7394,Z2287,Z2287⟩,Z3620⟩,⟨⟨(R u28 Z566 28),Z4988,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1579 u63 63),(R Z5783 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2623,Z7846,Z2623,Z2623⟩,Z3879⟩,⟨⟨Z859,(R Z5273 u117 117),Z859,Z859⟩,⟨(R u36 Z1838 36),Z6759,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2878,Z4288⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4706 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5433,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,Z7049,Z2212,Z2212⟩,Z3388⟩,⟨⟨Z456,Z4896,Z456,Z456⟩,⟨Z1384,Z5615,Z1384,Z1384⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7605,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3710⟩,⟨⟨(R u109 Z635 109),(R Z5052 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1663 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2661,Z4030⟩,⟨⟨(R u114 Z910 114),Z5310,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1949 u46 46),Z6849,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2929 u128 128),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),(R (R Z5339 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1996 7),Z6876,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z304 7),Z4788,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1213 84),(R (R Z5472 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u36 Z2244 36),Z7225,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3503⟩,⟨⟨Z490,Z4939,Z490,Z490⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5713 u117 117),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2485,Z7775,Z2485,Z2485⟩,Z3806⟩,⟨⟨(R u80 Z795 80),Z5217,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1760 u100 100),Z6083,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u84 Z2710 84),Z4112⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4562,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R (R Z5372 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z6898,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4824,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R (R Z5507 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2260 36),Z7276,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3581⟩,⟨⟨(R Z540 u79 79),(R (R Z4965 u63 63) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u62 Z1509 62),(R (R Z5752 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u114 Z2598 114),Z7810,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3860⟩,⟨⟨(R u1 Z814 1),Z5238,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1826 36),Z6729,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u126 Z2818 126),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4619 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),Z5409,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,Z6988,Z2173,Z2173⟩,Z3326⟩,⟨⟨(R u65 Z415 65),Z4865,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5598,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2292 u100 100),Z7518,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3651⟩,⟨⟨(R u80 Z579 80),Z5010,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1600 u79 79),(R (R Z5787 u63 63) u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,Z2645,Z3976⟩,⟨⟨(R u84 Z891 84),Z5282,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1893 u45 45),Z6772,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2897,Z4304⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5439 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2221,Z7145,Z2221,Z2221⟩,Z3425⟩,⟨⟨Z470,Z4901,Z470,Z470⟩,⟨(R Z1389 u92 92),(R Z5621 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2388 126),Z7614,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3716⟩,⟨⟨Z657,Z5193,Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2665,Z4044⟩,⟨⟨(R Z942 u20 20),Z5314,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1961,Z6854,Z1961,Z1961⟩,(R u57 Z2940 57),Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),Z5322,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1973,Z6859,Z1973,Z1973⟩,(R u121 Z2956 121)⟩,⟨⟨Z287,Z4734,Z287,Z287⟩,⟨(R u71 Z1174 71),Z5459,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,Z7156,Z2230,Z2230⟩,Z3445⟩,⟨⟨Z479,Z4923,Z479,Z479⟩,⟨(R u28 Z1397 28),Z5635,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2401,Z7634,Z2401,Z2401⟩,Z3758⟩,⟨⟨(R u80 Z680 80),Z5201,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1703 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u36 Z2683 36),Z4060⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5347,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2044,Z6885,Z2044,Z2044⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z316 7),Z4796,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,Z5489,Z1222,Z1222⟩,⟨Z2249,Z7258,Z2249,Z2249⟩,Z3521⟩,⟨⟨Z500,Z4950,Z500,Z500⟩,⟨Z1470,(R (R Z5724 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u80 Z2498 80),Z7787,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3826⟩,⟨⟨(R u80 Z800 80),Z5222,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6683,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u62 Z2774 62),Z4196⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u117 117),Z5380,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6911,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4831,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1276 121),Z5544,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2272,Z7288,Z2272,Z2272⟩,Z3596⟩,⟨⟨Z546,Z4976,Z546,Z546⟩,⟨(R u62 Z1518 62),Z5769,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7824,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R (R Z5246 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1831 36),Z6743,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2850 u63 63),Z4262⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4666,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),Z7018,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3355⟩,⟨⟨(R u65 Z427 65),(R Z4872 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1346 28),Z5606,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u109 Z2336 109),Z7560,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3665⟩,⟨⟨(R Z596 u92 92),Z5026,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1606,Z5808,Z1606,Z1606⟩,Z2652,Z3998⟩,⟨⟨(R u114 (R u84 Z903 84) 114),(R (R Z5297 u63 63) u127 127),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6812,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,Z2911,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4410,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,Z5327,Z969,Z969⟩,⟨(R u7 Z1984 7),Z6865,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z292,(R (R Z4750 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1203 u20 20),(R (R Z5463 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2237,Z7166,Z2237,Z2237⟩,Z3456⟩,⟨⟨Z483,Z4932,Z483,Z483⟩,⟨(R u28 Z1404 28),(R (R Z5646 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7658,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3763⟩,⟨⟨(R Z703 u94 94),Z5206,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1743,Z1743⟩,(R u114 (R u84 Z2696 84) 114),Z4080⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4520,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5351 u63 63) u127 127),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2076,Z6890,Z2076,Z2076⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z321 71),Z4803,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1226 84),(R (R Z5493 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u36 Z2253 36),Z7264,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3546⟩,⟨⟨Z517,Z4955,Z517,Z517⟩,⟨(R (R Z1495 u94 94) u125 125),Z5744,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7793,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3830⟩,⟨⟨(R u80 Z804 80),Z5230,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1819 36),Z6714,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 Z2787 62),Z4214⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5387,Z1082,Z1082⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6955,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z366 71),(R (R Z4837 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1282,(R (R Z5571 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2280,Z7367,Z2280,Z2280⟩,Z3611⟩,⟨⟨(R u28 Z556 28),Z4981,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1554,(R (R Z5773 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2613,Z7832,Z2613,Z2613⟩,Z3876⟩,⟨⟨(R u65 Z853 65),Z5266,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1835 36),Z6756,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),Z4276⟩⟩,⟨⟨⟨Z194,(R Z4696 u117 117),Z194,Z194⟩,⟨(R u7 Z1145 7),Z5429,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,Z7044,Z2198,Z2198⟩,Z3384⟩,⟨⟨Z440,Z4887,Z440,Z440⟩,⟨Z1378,Z5612,Z1378,Z1378⟩,⟨(R (R u109 Z2346 109) u125 125),Z7598,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3677⟩,⟨⟨(R Z625 u45 45),(R (R Z5041 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u80 Z1640 80),Z5814,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2658,Z4014⟩,⟨⟨Z907,(R Z5307 u117 117),Z907,Z907⟩,⟨Z1931,Z6822,Z1931,Z1931⟩,(R Z2925 u128 128),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4420 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R Z5336 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1992 7),Z6869,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z296,Z4782,Z296,Z296⟩,⟨(R u84 Z1209 84),(R Z5469 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2241,Z7185,Z2241,Z2241⟩,Z3498⟩,⟨⟨Z487,(R (R Z4936 u63 63) u127 127),Z487,Z487⟩,⟨(R u28 Z1413 28),Z5650,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7672,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3801⟩,⟨⟨(R u7 Z722 7),Z5211,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z6053,Z1756,Z1756⟩,(R u114 Z2703 114),Z4096⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4552 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R Z5369 u117 117),Z1041,Z1041⟩,⟨(R Z2080 u103 103),Z6895,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u28 Z3091 28)⟩,⟨⟨Z334,Z4810,Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5503 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2257 36),Z7273,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3564⟩,⟨⟨Z523,(R Z4962 u117 117),Z523,Z523⟩,⟨(R Z1499 u125 125),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2548 121),Z7801,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3839⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z5234 u63 63) u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u36 Z1823 36),Z6725,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z2813 126),Z4228⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),Z5400,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2160,Z6977,Z2160,Z2160⟩,Z3318⟩,⟨⟨(R u71 Z370 71),Z4859,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1302 28),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2289 u100 100),Z7503,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3644⟩,⟨⟨(R u80 Z573 80),Z4989,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1580,(R Z5784 u117 117),Z1580,Z1580⟩,⟨Z2632,Z7847,Z2632,Z2632⟩,Z3881⟩,⟨⟨Z864,Z5274,Z864,Z864⟩,⟨(R u36 Z1839 36),Z6760,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2884,Z4296⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4708 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z5434,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,Z7100,Z2213,Z2213⟩,Z3390⟩,⟨⟨Z459,(R (R Z4897 u63 63) u127 127),Z459,Z459⟩,⟨Z1385,(R (R Z5616 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7607,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3712⟩,⟨⟨(R u109 Z644 109),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2662,(R Z4036 u117 117)⟩,⟨⟨Z917,(R (R Z5311 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1950 u46 46),Z6850,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2930 u128 128),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1009 84),Z5341,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1997 7),Z6879,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z306 7),Z4789,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1215 84),Z5474,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2245,Z7229,Z2245,Z2245⟩,Z3505⟩,⟨⟨Z491,Z4941,Z491,Z491⟩,⟨Z1447,Z5714,Z1447,Z1447⟩,⟨(R u80 Z2487 80),Z7777,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3822⟩,⟨⟨(R u80 Z796 80),(R Z5218 u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1765,Z6147,Z1765,Z1765⟩,Z2735,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1060,Z5373,Z1060,Z1060⟩,⟨(R u121 Z2112 121),Z6899,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z4825 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2261,Z7278,Z2261,Z2261⟩,Z3582⟩,⟨⟨(R Z541 u79 79),Z4966,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 Z1510 62),Z5754,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u114 Z2599 114),Z7813,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3861⟩,⟨⟨(R u1 Z817 1),Z5240,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1827 36),Z6731,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2825,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4620 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),Z5410,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z6990,Z2177,Z2177⟩,Z3335⟩,⟨⟨(R u65 Z418 65),Z4866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5599,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2293 u100 100),Z7520,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3653⟩,⟨⟨(R u80 Z583 80),(R (R Z5011 u63 63) u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5788 u63 63) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z2646,Z3986⟩,⟨⟨(R u84 Z892 84),Z5283,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,Z6806,Z1894,Z1894⟩,(R Z2899 u64 64),Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4724,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5440,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2222,Z7146,Z2222,Z2222⟩,Z3427⟩,⟨⟨Z472,(R (R Z4902 u63 63) u127 127),Z472,Z472⟩,⟨(R Z1390 u92 92),Z5622,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2390 126),Z7615,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3718⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5194,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5863 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2666,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z943,Z5316,Z943,Z943⟩,⟨Z1962,Z6855,Z1962,Z1962⟩,(R u57 Z2943 57),(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4366 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R Z5323 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1974,Z6861,Z1974,Z1974⟩,(R u121 Z2957 121)⟩,⟨⟨Z288,Z4735,Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z5460 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z7158,Z2233,Z2233⟩,Z3446⟩,⟨⟨Z480,Z4924,Z480,Z480⟩,⟨(R u28 Z1398 28),Z5636,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2426 u63 63),Z7639,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3759⟩,⟨⟨Z687,Z5203,Z687,Z687⟩,⟨(R u65 Z1704 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2688 u20 20) u50 50),Z4062⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4466 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),(R Z5348 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u36 Z2047 36),Z6887,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z317 7),Z4797,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,(R Z5490 u117 117),Z1223,Z1223⟩,⟨(R u36 Z2250 36),Z7261,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3525⟩,⟨⟨Z503,(R (R Z4951 u63 63) u127 127),Z503,Z503⟩,⟨Z1472,Z5736,Z1472,Z1472⟩,⟨(R Z2501 u128 128),Z7789,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3827⟩,⟨⟨(R u80 Z801 80),Z5224,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6685,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u62 Z2780 62),Z4200⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4586 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5381 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z6912,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z363 71),Z4833,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5549,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,Z7289,Z2274,Z2274⟩,Z3606⟩,⟨⟨(R u28 Z549 28),Z4977,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1519 62),(R Z5770 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7825,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3873⟩,⟨⟨(R u65 Z847 65),Z5258,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1832 36),Z6744,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2858,Z4264⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4668,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1139 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),Z7027,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3357⟩,⟨⟨(R u65 Z428 65),Z4873,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1347 28),(R (R Z5607 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7563,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3670⟩,⟨⟨Z599,Z5027,Z599,Z599⟩,⟨(R u28 Z1611 28),(R (R Z5810 u63 63) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2655,Z4000⟩,⟨⟨(R u84 Z904 84),(R Z5303 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,Z6813,Z1924,Z1924⟩,Z2916,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),Z5329,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),Z6866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z293,Z4768,Z293,Z293⟩,⟨(R Z1204 u20 20),Z5464,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2238,Z7168,Z2238,Z2238⟩,Z3458⟩,⟨⟨Z484,(R Z4933 u117 117),Z484,Z484⟩,⟨(R u28 Z1406 28),(R Z5647 u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2454,Z7659,Z2454,Z2454⟩,Z3784⟩,⟨⟨(R u7 Z716 7),(R (R Z5207 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1744 114),(R (R Z5872 u63 63) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2697,Z4082⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5364,Z1023,Z1023⟩,⟨(R (R Z2077 u100 100) u103 103),Z6892,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z325 71),Z4806,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1227 84),(R Z5499 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2254,Z7265,Z2254,Z2254⟩,Z3547⟩,⟨⟨Z518,Z4956,Z518,Z518⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5746 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7796,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3831⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z5231 u117 117),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u36 Z1820 36),Z6722,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u62 Z2792 62),Z4216⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4604,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5388,Z1088,Z1088⟩,⟨Z2136,Z6957,Z2136,Z2136⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4850,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,(R (R Z5580 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2281,Z7384,Z2281,Z2281⟩,Z3613⟩,⟨⟨(R u28 Z560 28),Z4984,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1574,Z5780,Z1574,Z1574⟩,⟨Z2619,Z7833,Z2619,Z2619⟩,Z3877⟩,⟨⟨(R u65 Z854 65),(R (R Z5267 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1836 36),Z6757,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z2876 u103 103) u127 127),Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4700,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z7046,Z2207,Z2207⟩,Z3385⟩,⟨⟨Z452,(R (R Z4888 u63 63) u127 127),Z452,Z452⟩,⟨Z1379,(R Z5613 u117 117),Z1379,Z1379⟩,⟨(R (R u109 Z2347 109) u125 125),Z7602,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3707⟩,⟨⟨Z631,Z5048,Z631,Z631⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5815 u63 63) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2659,Z4022⟩,⟨⟨(R u114 Z908 114),(R Z5308 u117 117),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1937,Z6830,Z1937,Z1937⟩,(R Z2926 u128 128),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4428,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1003 84),Z5337,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1993 7),Z6874,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018⟩,⟨⟨Z297,(R (R Z4783 u63 63) u127 127),Z297,Z297⟩,⟨Z1210,Z5470,Z1210,Z1210⟩,⟨Z2242,Z7220,Z2242,Z2242⟩,Z3500⟩,⟨⟨Z488,Z4937,Z488,Z488⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5651 u63 63) u127 127),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7683,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3803⟩,⟨⟨(R u7 Z723 7),Z5212,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1757 114),Z6075,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u114 (R u84 Z2705 84) 114),(R Z4108 u117 117)⟩⟩,⟨⟨⟨Z35,Z4554,Z35,Z35⟩,⟨Z1044,Z5370,Z1044,Z1044⟩,⟨(R (R Z2081 u100 100) u103 103),Z6896,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z335 7),Z4811,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,Z7274,Z2258,Z2258⟩,Z3566⟩,⟨⟨Z529,Z4963,Z529,Z529⟩,⟨(R u62 Z1504 62),Z5750,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u114 Z2589 114),Z7804,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3854⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z5236,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u36 Z1824 36),Z6726,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u126 (R u114 Z2815 114) 126),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),Z5401,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2162 u46 46),Z6978,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3319⟩,⟨⟨Z387,Z4861,Z387,Z387⟩,⟨Z1313,(R (R Z5585 u63 63) u127 127),Z1313,Z1313⟩,⟨(R Z2290 u100 100),Z7508,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3645⟩,⟨⟨Z574,(R (R Z4990 u63 63) u127 127),Z574,Z574⟩,⟨Z1581,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1581,Z1581⟩,Z2634,Z3966⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5275,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1844 36),Z6762,(R u36 Z1844 36),(R u36 Z1844 36)⟩,Z2885,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4712 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5436,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2217,Z7106,Z2217,Z2217⟩,Z3422⟩,⟨⟨Z467,(R Z4898 u117 117),Z467,Z467⟩,⟨Z1387,Z5618,Z1387,Z1387⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7612,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3713⟩,⟨⟨(R Z646 u79 79),(R (R Z5055 u63 63) u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1689 65),Z5850,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2663,Z4038⟩,⟨⟨(R Z938 u20 20),(R (R Z5312 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,Z6851,Z1951,Z1951⟩,(R u57 Z2933 57),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4456 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1012 84),Z5342,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2030,Z6880,Z2030,Z2030⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z308 7),Z4790,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1219 84),Z5476,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2246,Z7231,Z2246,Z2246⟩,Z3506⟩,⟨⟨Z492,Z4945,Z492,Z492⟩,⟨Z1449,(R (R Z5716 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u80 Z2489 80),Z7778,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3823⟩,⟨⟨(R u80 Z797 80),Z5219,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u36 Z1773 36),Z6245,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2740,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4576 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),Z5375,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6900,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4827,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z5511,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2262 36),Z7283,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3585⟩,⟨⟨Z543,Z4969,Z543,Z543⟩,⟨(R u62 Z1513 62),(R Z5757 u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u114 Z2602 114),Z7821,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1828 36),Z6739,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2826,Z4254⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4656,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5411 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2180,Z7004,Z2180,Z2180⟩,Z3337⟩,⟨⟨(R u65 Z421 65),(R (R Z4867 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5603,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2294 u100 100),Z7534,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3656⟩,⟨⟨(R u80 Z585 80),Z5018,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5798 u117 117),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,Z2647,Z3988⟩,⟨⟨(R u114 (R u84 Z894 84) 114),(R Z5294 u117 117),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1895 u45 45),Z6809,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R Z2900 u64 64),Z4308⟩⟩,⟨⟨⟨Z265,(R (R Z4728 u63 63) u127 127),Z265,Z265⟩,⟨(R u71 Z1169 71),(R (R Z5442 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2223,Z7147,Z2223,Z2223⟩,Z3428⟩,⟨⟨Z473,(R (R Z4903 u63 63) u127 127),Z473,Z473⟩,⟨(R Z1391 u92 92),Z5623,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2391 126),Z7622,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3719⟩,⟨⟨(R Z677 u46 46),Z5195,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1698 65),(R Z5864 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2671,(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R u84 Z945 84),Z5317,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1963,Z6856,Z1963,Z1963⟩,(R u57 Z2947 57),Z4358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25860 ok25860)
