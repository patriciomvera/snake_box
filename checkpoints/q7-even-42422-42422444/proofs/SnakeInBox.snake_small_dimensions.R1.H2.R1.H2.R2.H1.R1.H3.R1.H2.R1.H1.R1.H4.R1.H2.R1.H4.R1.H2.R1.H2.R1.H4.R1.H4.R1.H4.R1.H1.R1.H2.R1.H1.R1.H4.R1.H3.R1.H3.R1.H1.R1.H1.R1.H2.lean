import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27310 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080971862) (lf 90117) (lf 90117)) (node (lf 125905424130211) (lf 7969687075554907602964) (lf 125905424130211) (lf 125905424130211)) (lf 5302214727) (lf 2023651)) (node (node (lf 253969) (lf 131953610621040) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 7010528444612839030810) (lf 1417261) (lf 1417261)) (lf 6510288983) (lf 3162443)) (node (node (lf 117110136283283) (lf 1035953270835429476) (lf 117110136283283) (lf 117110136283283)) (node (lf 135252682399894) (lf 7969876242132420296752) (lf 135252682399894) (lf 135252682399894)) (lf 7181492323) (lf 12215287947)) (node (node (lf 17594132414484) (lf 8781623031379431981064) (lf 17594132414484) (lf 17594132414484)) (lf 1035941177349128326) (lf 131957033582820) (lf 126455112728678))) (node (node (node (lf 1597579) (lf 131953610522736) (lf 1597579) (lf 1597579)) (node (lf 1324114368627269638) (lf 7231916391796985692180) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 8781650092566125297862) (lf 3252619)) (node (node (lf 1433739) (lf 981901279079645268) (lf 1433739) (lf 1433739)) (node (lf 96768634421388) (lf 7969849211738563002400) (lf 96768634421388) (lf 96768634421388)) (lf 51683154018330) (lf 12215058567)) (node (node (lf 87421443301523) (lf 1008922871206690900) (lf 87421443301523) (lf 87421443301523)) (node (lf 516155) (lf 7969885257028256448574) (lf 516155) (lf 516155)) (lf 125909316706469) (lf 128654941184106)) (node (node (lf 4228128799) (lf 8781316788803793485836) (lf 4228128799) (lf 4228128799)) (lf 7046995977) (lf 130857656139946) (lf 125356540624996))) (node (node (node (lf 1368199) (lf 1080990365681320038) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 7305631311597431685142) (lf 97318121824393) (lf 97318121824393)) (lf 1080987069898653840) (lf 3326223)) (node (node (lf 5435957257) (lf 1080983769416859738) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 8560226086891635212320) (lf 11745452199) (lf 11745452199)) (lf 6510338127) (lf 774704907143184412)) (node (node (lf 119307817394313) (lf 1026943867054456918) (lf 119307817394313) (lf 119307817394313)) (node (lf 5033746499) (lf 8560262135479863541828) (lf 5033746499) (lf 5033746499)) (lf 131407277777095) (lf 1053954472319729740)) (node (node (lf 14966579351) (lf 7674566187574735667212) (lf 14966579351) (lf 14966579351)) (lf 129207314784459) (lf 132507192058063) (lf 125354526933078))) (node (node (node (lf 1663115) (lf 8486457131592242069548) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 7674728322658879438870) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 119311307530437) (lf 3227943)) (node (node (lf 1543675923) (lf 1053944579600760890) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 7674638261661448142890) (lf 797232803100295312) (lf 797232803100295312)) (lf 53332622901328) (lf 11275427926)) (node (node (lf 120407060603027) (lf 7231979435594699227144) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 8781695132953935151192) (lf 117111747289283) (lf 117111747289283)) (lf 9076870068535266164902) (lf 1080983766665396314)) (node (node (lf 1008894837687255184) (lf 7969849200743446724620) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 42336164282380) (lf 62129789796400) (lf 981883685282988060)))) (node (node (node (node (lf 286731) (lf 126455918166118) (lf 286731) (lf 286731)) (node (lf 99517413531813) (lf 7010483405318030360596) (lf 99517413531813) (lf 99517413531813)) (lf 7449731143) (lf 16577781943)) (node (node (lf 385035) (lf 1026922981702271034) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 8560145018799807512602) (lf 26941055082509) (lf 26941055082509)) (lf 729173) (lf 3318163)) (node (node (lf 117110136348821) (lf 1080992565644099690) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 8781541988576371720240) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 116560313278548)) (node (node (lf 88521223397525) (lf 6051198665889813790732) (lf 88521223397525) (lf 88521223397525)) (lf 4765294601) (lf 1925227) (lf 954857689203769388))) (node (node (node (lf 873787397950750854) (lf 116559507538004) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 100617059377319) (lf 8560081965106489327636) (lf 100617059377319) (lf 100617059377319)) (lf 53331750395921) (lf 3260681)) (node (node (lf 1695879) (lf 1053958873117704276) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 7674728328156437577760) (lf 4228259887) (lf 4228259887)) (lf 122610245066907) (lf 116558434197588)) (node (node (lf 6715326495144419672198) (lf 8265123246295321624660) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015844192414) (lf 8191327250706466537534) (lf 105015844192414) (lf 105015844192414)) (lf 1044961022799544484) (lf 12214919254)) (node (node (lf 6375596059) (lf 7674521151578461880332) (lf 6375596059) (lf 6375596059)) (lf 7047159817) (lf 1957999) (lf 954875281389813836))) (node (node (node (lf 92919001391241) (lf 1008905284121002028) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289445) (lf 8560009908611962896406) (lf 128104984289445) (lf 128104984289445)) (lf 6107619411) (lf 3277079)) (node (node (lf 9731940489) (lf 1035953270701211748) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8781623044573571514400) (lf 16040452263) (lf 16040452263)) (lf 123710025195679) (lf 981870490002604060)) (node (node (lf 972861642219094152) (lf 1035953265466703958) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235326147) (lf 8560262136579375169606) (lf 15235326147) (lf 15235326147)) (lf 128108608413863) (lf 1035944471588290644)) (node (node (lf 10625756950164884652048) (lf 6494019602851450667020) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 8043708269824413548682) (lf 1080995317913796814) (lf 1035947771264024666))) (node (node (node (lf 80999653353768227677749252) (lf 8412697176895033917484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 8560226081394077073430) (lf 102815948431523) (lf 102815948431523)) (lf 118761551708356) (lf 3195179)) (node (node (lf 14161191059) (lf 116560447062100) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 8560145027595900534826) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15101321433) (lf 126455112622182)) (node (node (lf 120409073901723) (lf 8560145008904202862600) (lf 120409073901723) (lf 120409073901723)) (lf 116561924366530) (lf 7047274597) (lf 100066028355612)) (node (node (lf 2886000675) (lf 7969903243938975268876) (lf 2886000675) (lf 2886000675)) (lf 112713566560397) (lf 132507192074449) (lf 1053941279321047068)))) (node (node (node (node (lf 548899) (lf 112162401222732) (lf 548899) (lf 548899)) (node (lf 810742502202319010) (lf 7674566191972782178324) (lf 810742502202319010) (lf 810742502202319010)) (lf 14966989007) (lf 7449862207)) (node (node (lf 647215) (lf 954875283268862028) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 8781415878990712094752) (lf 97318390292645) (lf 97318390292645)) (lf 123159866671256) (lf 3252619)) (node (node (lf 954862087519248530) (lf 8265096220299510841420) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 32438948806682) (lf 8191327243009885143088) (lf 32438948806682) (lf 32438948806682)) (lf 15772442819) (lf 119858848161882)) (node (node (lf 720662262378037388) (lf 7010429357724455305228) (lf 720662262378037388) (lf 720662262378037388)) (lf 7047159879) (lf 60480320782378) (lf 12080840790))) (node (node (node (lf 1409392645) (lf 123156577386582) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 8781541973183208931348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 132506252353741) (lf 3244301)) (node (node (lf 7600842271574581133446) (lf 125356405981270) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 8781532972581023940640) (lf 7449468971) (lf 7449468971)) (lf 122060489244826) (lf 119856969113690)) (node (node (lf 88520954929301) (lf 8486529211176512684116) (lf 88520954929301) (lf 88520954929301)) (node (lf 516145) (lf 7969885260326791331908) (lf 516145) (lf 516145)) (lf 61029942616135) (lf 918836587893719098)) (node (node (lf 10805829787) (lf 7453178237092054122508) (lf 10805829787) (lf 10805829787)) (lf 99740291179273090748661770) (lf 7449960551) (lf 981901277200597076))) (node (node (node (lf 92369178402950) (lf 837769597792239660) (lf 92369178402950) (lf 92369178402950)) (node (lf 1044931881915957412) (lf 7231916392896497319958) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14698569923) (lf 3244315)) (node (node (lf 10805715081) (lf 1080990366486626406) (lf 10805715081) (lf 10805715081)) (node (lf 7583703085) (lf 8191327236412815376420) (lf 7583703085) (lf 7583703085)) (lf 1008928926708908190) (lf 1053928084040663068)) (node (node (lf 50031738724379) (lf 8486511200076538052698) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 8191327257303536304202) (lf 14161633475) (lf 14161633475)) (lf 135805726941383) (lf 125353654517846)) (node (node (lf 88521223381137) (lf 8781415867995595816972) (lf 88521223381137) (lf 88521223381137)) (lf 8634058124478159274122) (lf 1080995317645164718) (lf 98967322066972))) (node (node (node (lf 95118293082253) (lf 112162401321036) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361715875) (lf 8560289131788860375062) (lf 129204361715875) (lf 129204361715875)) (lf 52232775721031) (lf 3178801)) (node (node (lf 945840594210685075) (lf 1035944474742407252) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12148048020) (lf 8560262121186212380714) (lf 12148048020) (lf 12148048020)) (lf 15101272273) (lf 98967590330412)) (node (node (lf 8043618172539944263818) (lf 8560172030501967134728) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1630279) (lf 7584161893) (lf 12215189656)) (node (node (lf 11476983971) (lf 8560262104693537964044) (lf 11476983971) (lf 11476983971)) (lf 114362968260748) (lf 132507191877809) (lf 8486529180390187106332)))) (node (node (node (node (lf 1335431) (lf 123157517500512) (lf 1335431) (lf 1335431)) (node (lf 1026919682631073957) (lf 6494019607249497178132) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16040714443) (lf 1974497)) (node (node (lf 1302673) (lf 1026932877306921036) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 7969786161343779700768) (lf 792728653582860428) (lf 792728653582860428)) (lf 1794139) (lf 11275534475)) (node (node (lf 10256777031044682629126) (lf 8855419052257054507084) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155389082) (lf 7305793463174249873470) (lf 104466155389082) (lf 104466155389082)) (lf 57181383442468) (lf 126455917895782)) (node (node (lf 87971467526284) (lf 7674512144379207122956) (lf 87971467526284) (lf 87971467526284)) (lf 7047094341) (lf 131407411962027) (lf 131953476173936))) (node (node (node (lf 319495) (lf 1035947772337766490) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 8560262109091584475156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1080987069898670284) (lf 3211535)) (node (node (lf 3288473613) (lf 1008926175378800730) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 8781541979780278698016) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 128653062135914)) (node (node (lf 119307280507017) (lf 1026940568519524438) (lf 119307280507017) (lf 119307280507017)) (node (lf 4161142816) (lf 8191291225207982391364) (lf 4161142816) (lf 4161142816)) (lf 131407277777123) (lf 1035930178205564986)) (node (node (lf 10671579287) (lf 7010483400919983849484) (lf 10671579287) (lf 10671579287)) (lf 120410416455883) (lf 110620845065368920025317422) (lf 1053958871238656084))) (node (node (node (lf 614411) (lf 8633913990591875072044) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 8560081966206000955414) (lf 1400875) (lf 1400875)) (lf 48384216547396) (lf 3211553)) (node (node (lf 14027071633) (lf 981886985562701882) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849705) (lf 8560289140584953397286) (lf 132503030849705) (lf 132503030849705)) (lf 53332690018385) (lf 102265856811066)) (node (node (lf 87421711769747) (lf 8855473108646722584676) (lf 87421711769747) (lf 87421711769747)) (node (lf 5704884293) (lf 8560262142076933308496) (lf 5704884293) (lf 5704884293)) (lf 9076870068535266394310) (lf 1026940571136852058)) (node (node (lf 725166411895472272) (lf 7674638245168773726220) (lf 725166411895472272) (lf 725166411895472272)) (lf 42336231399437) (lf 62129856913457) (lf 100067639001116))) (node (node (node (lf 774704907479523466) (lf 123157517598816) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8633859947400709554314) (lf 7305631313796454940698) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1777753) (lf 3227975)) (node (node (lf 99516071190675) (lf 123157516910678) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322647) (lf 8191210149419573297200) (lf 135802505322647) (lf 135802505322647)) (lf 1013431976446263456) (lf 981879286095626284)) (node (node (lf 18143888236565) (lf 7969930263337716285448) (lf 18143888236565) (lf 18143888236565)) (lf 113263053914246) (lf 132506789404901) (lf 11275534422)) (node (node (lf 1351717) (lf 7010456383720266088468) (lf 1351717) (lf 1351717)) (lf 5436465227) (lf 16174948529) (lf 12215287976))))) (node (node (node (node (node (lf 155653) (lf 119858848399450) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 8559982885914686996500) (lf 99517413499043) (lf 99517413499043)) (lf 6375989323) (lf 2023635)) (node (node (lf 385041) (lf 954865387664212026) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 7969786158045244817434) (lf 26941055131685) (lf 26941055131685)) (lf 729175) (lf 3195211)) (node (node (lf 99516339658901) (lf 1053967669344944228) (lf 99516339658901) (lf 99516339658901)) (node (lf 135252212498582) (lf 7674737344151785357360) (lf 135252212498582) (lf 135252212498582)) (lf 15504023779) (lf 102266662117434)) (node (node (lf 17594132414476) (lf 5534689831825006821388) (lf 17594132414476) (lf 17594132414476)) (lf 5436399685) (lf 128108541542568) (lf 128654135984234))) (node (node (node (lf 1335443) (lf 954875282463555660) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 7305703368091958116372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1712209) (lf 3318163)) (node (node (lf 1695883) (lf 1008922876843917396) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8191210140623480274976) (lf 1433647) (lf 1433647)) (lf 50033282596890) (lf 12215058571)) (node (node (lf 100615582834835) (lf 1026937269984608340) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911309487) (lf 8560181067388035842110) (lf 105015911309487) (lf 105015911309487)) (lf 128108474179749) (lf 131953476034672)) (node (node (lf 6375612447) (lf 6493929530858903093260) (lf 6375612447) (lf 6375612447)) (lf 7047159889) (lf 130857655943338) (lf 131953610391664))) (node (node (node (lf 1630343) (lf 100067639132204) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 7674566193072293806102) (lf 128104984289447) (lf 128104984289447)) (lf 1728595) (lf 3162391)) (node (node (lf 3288604689) (lf 1026943872423198816) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 8781587015776552484896) (lf 12819226795) (lf 12819226795)) (lf 6510338079) (lf 98966516621340)) (node (node (lf 720660063086346376) (lf 1035951066443415638) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13356277955) (lf 7969930297422576746566) (lf 13356277955) (lf 13356277955)) (lf 131407277777063) (lf 116557292945492)) (node (node (lf 14966841503) (lf 7969714092754625363980) (lf 14966841503) (lf 14966841503)) (lf 129206509461699) (lf 132507192058031) (lf 126454038577238))) (node (node (node (lf 1155085) (lf 981879282807259180) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 8781532967083465801750) (lf 96218878664867) (lf 96218878664867)) (lf 119311307530389) (lf 3260711)) (node (node (lf 1812127763) (lf 954875283403079756) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 7969786166841337839658) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 53332622901280) (lf 119858042855514)) (node (node (lf 120409073885339) (lf 7305766411889671651336) (lf 120409073885339) (lf 120409073885339)) (lf 125907840311491) (lf 9076870067985174806694) (lf 1035953265466703883)) (node (node (lf 1335331) (lf 8560145011103226118156) (lf 1335331) (lf 1335331)) (lf 43985633050636) (lf 508967238012370992) (lf 1008905283047260188)))) (node (node (node (node (lf 548875) (lf 128654941421674) (lf 548875) (lf 548875)) (node (lf 125905692598437) (lf 7231844334202947633172) (lf 125905692598437) (lf 125905692598437)) (lf 7449862223) (lf 16577773750)) (node (node (lf 385031) (lf 1035930180957028410) (lf 385031) (lf 385031)) (node (lf 26391299309604) (lf 8191327230915257237530) (lf 26391299309604) (lf 26391299309604)) (lf 794713) (lf 3285391)) (node (node (lf 810733705035423890) (lf 954865381355978810) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34088820293674) (lf 7969903263730184568880) (lf 34088820293674) (lf 34088820293674)) (lf 15772475619) (lf 12080300039)) (node (node (lf 88521223397517) (lf 6124985642184786214924) (lf 88521223397517) (lf 88521223397517)) (lf 5973352519) (lf 61030076604459) (lf 94568201240620))) (node (node (node (lf 872488965) (lf 1008922876038611028) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 8781442893991406600212) (lf 127005875314855) (lf 127005875314855)) (lf 7584096337) (lf 3293449)) (node (node (lf 1433759) (lf 1080980470881976404) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 7969876233336327274528) (lf 7449485359) (lf 7449485359)) (lf 122610245001371) (lf 10201653334)) (node (node (lf 711652314142883974) (lf 8412724220483030745172) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015844126878) (lf 8560262132181328658494) (lf 105015844126878) (lf 105015844126878)) (lf 125909249589412) (lf 12214952022)) (node (node (lf 4228112407) (lf 6272586616372495335436) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 62129856929895) (lf 1008918476918358092))) (node (node (node (lf 756688309946753158) (lf 1026919682630516780) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104447385737) (lf 8781370837496880168982) (lf 128104447385737) (lf 128104447385737)) (lf 14698586323) (lf 3293463)) (node (node (lf 10805715085) (lf 1053967669210726500) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 7969759141945038684196) (lf 16040583343) (lf 16040583343)) (lf 123160269373646) (lf 1008892087766876188)) (node (node (lf 972865490711134344) (lf 1080989262411497558) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13624729795) (lf 8781623065464292442182) (lf 13624729795) (lf 13624729795)) (lf 131407143526599) (lf 1035944469373550603)) (node (node (lf 88521357631641) (lf 7010528436916257636364) (lf 88521357631641) (lf 88521357631641)) (lf 8634004080183119200394) (lf 1080995317913796782) (lf 1080987066072694880))) (node (node (node (lf 81000833945388945089052676) (lf 8486484153190006341676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 8781587010278994346006) (lf 129204227498147) (lf 129204227498147)) (lf 118761551708308) (lf 3244331)) (node (node (lf 10403111059) (lf 981901279213862996) (lf 10403111059) (lf 10403111059)) (node (lf 1080961228892078224) (lf 7674737340853250474026) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123710025179297) (lf 128654135877738)) (node (node (lf 120409073868947) (lf 7305793433487435923464) (lf 120409073868947) (lf 120409073868947)) (lf 125358017388738) (lf 7047274597) (lf 1026906487148806172)) (node (node (lf 11208532131) (lf 8560226075896518934540) (lf 11208532131) (lf 11208532131)) (lf 114912724033677) (lf 132507192074417) (lf 1080962877085319196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116560447733844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284316102818) (lf 7969714097152671875092) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 16040730831) (lf 901214)) (node (node (lf 81605370723245044590002182) (lf 112162266333260) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 7010555469509138186272) (lf 97318390292621) (lf 97318390292621)) (lf 14564360344) (lf 3187075)) (node (node (lf 954862087519273109) (lf 8855392030659290234956) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015911211163) (lf 8560262124484747264048) (lf 105015911211163) (lf 105015911211163)) (lf 15772442787) (lf 123157383012448)) (node (node (lf 87971467575444) (lf 7231790286609372577804) (lf 87971467575444) (lf 87971467575444)) (lf 5973270537) (lf 58830449360938) (lf 125356406407268))) (node (node (node (lf 4630618117) (lf 125355600674902) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 8191291198819703324692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 123709085556881) (lf 3260685)) (node (node (lf 1187857) (lf 126455917625430) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 7674737335355692335136) (lf 4228243495) (lf 4228243495)) (lf 122060489179290) (lf 123155503997024)) (node (node (lf 84122774184073) (lf 8855464092651374805076) (lf 84122774184073) (lf 84122774184073)) (node (lf 516129) (lf 8560181070686570725444) (lf 516129) (lf 516129)) (lf 61029942616103) (lf 981886982677020730)) (node (node (lf 10805829783) (lf 7969687071156861091852) (lf 10805829783) (lf 10805829783)) (lf 99740291233317385855918090) (lf 61030076833839) (lf 1008922874964869204))) (node (node (node (lf 106507) (lf 954863188104085548) (lf 106507) (lf 106507)) (node (lf 1044928033423917192) (lf 7305703369191469744150) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14698569875) (lf 3277083)) (node (node (lf 11879456905) (lf 1080992565509881962) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 8781623046772594769956) (lf 62125695672337) (lf 62125695672337)) (lf 123160269275294) (lf 94569275416620)) (node (node (lf 50031738740763) (lf 8855446081551400173658) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 8560262138778398425162) (lf 15235375299) (lf 15235375299)) (lf 135805726941351) (lf 126452897726550)) (node (node (lf 123705863938201) (lf 7010555458514021908492) (lf 123705863938201) (lf 123705863938201)) (lf 1679437) (lf 1076488969238724782) (lf 100066833694748))) (node (node (node (lf 112710479126669) (lf 116560447832148) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167055019) (lf 6272613645666841002010) (lf 129205167055019) (lf 129205167055019)) (lf 48934106488855) (lf 3211569)) (node (node (lf 1220629) (lf 1053958873251922004) (lf 1220629) (lf 1220629)) (node (lf 12148048020) (lf 8781623050071129653290) (lf 12148048020) (lf 12148048020)) (lf 123709622460577) (lf 98967590363180)) (node (node (lf 8043618171440365453450) (lf 7674737322161552801800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 6912925767) (lf 7584161893) (lf 102265856917562)) (node (node (lf 15235080355) (lf 8781623033578455236620) (lf 15235080355) (lf 15235080355)) (lf 112713499443340) (lf 16175145169) (lf 100067102228524)))) (node (node (node (node (lf 1597575) (lf 125356540756068) (lf 1597575) (lf 1597575)) (node (lf 1324083581831888902) (lf 7305676346494193844244) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 14966972615) (lf 1966304)) (node (node (lf 1433745) (lf 1035940076561678412) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 8191147090228696973344) (lf 96768634470564) (lf 96768634470564)) (lf 52232909840411) (lf 94568201674796)) (node (node (lf 1252047976952643590) (lf 8634085144969901506636) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12550750362) (lf 7674728344649111994430) (lf 12550750362) (lf 12550750362)) (lf 55531914428452) (lf 126455917625355)) (node (node (lf 1302559) (lf 7969660049559096819724) (lf 1302559) (lf 1302559)) (lf 5436383241) (lf 131407411765419) (lf 102266796441658))) (node (node (node (lf 581639) (lf 1053962170847281242) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 7010456384819777716246) (lf 97318121824421) (lf 97318121824421)) (lf 1008921229322190992) (lf 3244303)) (node (node (lf 5435957261) (lf 1026940573888315482) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 8560199065293870940192) (lf 11879702695) (lf 11879702695)) (lf 53332690034775) (lf 131951596986480)) (node (node (lf 88520954912905) (lf 1035947767908483158) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 8560226106682844512324) (lf 1597507) (lf 1597507)) (lf 128108608643271) (lf 1053944576715079738)) (node (node (lf 12819095707) (lf 7231844329804901122060) (lf 12819095707) (lf 12819095707)) (lf 129206509478091) (lf 132507192090855) (lf 1080980469002928212))) (node (node (node (lf 1155211) (lf 8486421102795223040044) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 8781442895090918227990) (lf 58827831877675) (lf 58827831877675)) (lf 48384216547348) (lf 3227941)) (node (node (lf 14027202705) (lf 1008908583326974010) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 7010555475006696325162) (lf 132503030833321) (lf 132503030833321)) (lf 53332690018337) (lf 112161461461068)) (node (node (lf 102815008792731) (lf 8855491123045232099428) (lf 102815008792731) (lf 102815008792731)) (node (lf 6778626117) (lf 8781623070961850581072) (lf 6778626117) (lf 6778626117)) (lf 9076870068535266394278) (lf 1035947767908483083)) (node (node (lf 1008894837821505688) (lf 7969786150348663422988) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 44535388872717) (lf 62129856716849) (lf 918833290499686428))) (node (node (node (lf 918820095555379338) (lf 125356540854372) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8633913991695816810634) (lf 7453205266386399789082) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 53332287348821) (lf 3260743)) (node (node (lf 117108257235091) (lf 125356540198998) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 8560145030894435418160) (lf 135801968320663) (lf 135801968320663)) (lf 1859683) (lf 12215287815)) (node (node (lf 18143888236557) (lf 8560226073697495678984) (lf 18143888236557) (lf 18143888236557)) (lf 1035941177349128326) (lf 128108608659625) (lf 119858042962010)) (node (node (lf 1315075282931302404) (lf 7305604288900155785236) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 5436465223) (lf 1085498367650955440) (lf 102266662355002))))) (node (node (node (node (node (lf 286725) (lf 123157383282784) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 6272613642368306118676) (lf 125905692565667) (lf 125905692565667)) (lf 7449731147) (lf 1859795)) (node (node (lf 647185) (lf 102266661683258) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 7969849208440028119066) (lf 26941055131661) (lf 26941055131661)) (lf 6510288981) (lf 3293515)) (node (node (lf 117108525703317) (lf 1080989267109216356) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220062870) (lf 7969885249331675054128) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15772459235) (lf 112162266767436)) (node (node (lf 15944663597068) (lf 5682263784414951669772) (lf 15944663597068) (lf 15944663597068)) (lf 5973270597) (lf 131957033582760) (lf 131952670867568))) (node (node (node (lf 1597587) (lf 1026932876501614668) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 7674638249566820237332) (lf 100616656707747) (lf 100616656707747)) (lf 6510223437) (lf 3178761)) (node (node (lf 1302663) (lf 1026937275353432148) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 8560145022098342395936) (lf 3288719403) (lf 3288719403)) (lf 423388398255423514) (lf 102264783069242)) (node (node (lf 100615985504407) (lf 1053958868151484500) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911309471) (lf 7969903271426765963326) (lf 105015911309471) (lf 105015911309471)) (lf 127558718603460) (lf 131953476067440)) (node (node (lf 2080595991) (lf 7231799293808627335180) (lf 2080595991) (lf 2080595991)) (lf 5973352457) (lf 129207784521898) (lf 954865385785163834))) (node (node (node (lf 1122313) (lf 954862088592457772) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 7969714098252183502870) (lf 128104447402121) (lf 128104447402121)) (lf 5839167571) (lf 3211543)) (node (node (lf 5436088337) (lf 1035951071677956192) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8191327234213792120864) (lf 16040452267) (lf 16040452267)) (lf 6376087639) (lf 837755301926486044)) (node (node (lf 7969714099905612644488) (lf 1053965465221333078) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624713411) (lf 8560226107782356140102) (lf 13624713411) (lf 13624713411)) (lf 135805324288199) (lf 116557561380948)) (node (node (lf 1318945) (lf 8560009903114404757516) (lf 1318945) (lf 1318945)) (lf 129207314800843) (lf 131407411994831) (lf 131951596798038))) (node (node (node (lf 42333143932933) (lf 1026915279752052780) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816082665643) (lf 8781541974282720559126) (lf 102816082665643) (lf 102816082665643)) (lf 117112149942421) (lf 3309863)) (node (node (lf 10134659219) (lf 981896881167351884) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 7453340383171314171946) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 53332220182560) (lf 125355600994404)) (node (node (lf 102815008776339) (lf 7674701293364533772296) (lf 102815008776339) (lf 102815008776339)) (lf 125908377182403) (lf 1908841) (lf 1080990363735162982)) (node (node (lf 2617548835) (lf 7674737324360576057356) (lf 2617548835) (lf 2617548835)) (lf 114912724082885) (lf 62129386946608) (lf 1026919681556774940)))) (node (node (node (node (lf 286739) (lf 131953476305008) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 7305631310497920057364) (lf 125906229469349) (lf 125906229469349)) (lf 14027448523) (lf 860249)) (node (node (lf 385055) (lf 1053944579466543162) (lf 385055) (lf 385055)) (node (lf 24741830492172) (lf 8560262112390119358490) (lf 24741830492172) (lf 24741830492172)) (lf 123709622493337) (lf 3309935)) (node (node (lf 954848893111279762) (lf 8265096210403906191418) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 34088820293658) (lf 7969930285327948841008) (lf 34088820293658) (lf 34088820293658)) (lf 15504007363) (lf 12080701526)) (node (node (lf 86322065875085) (lf 6272559594774731063308) (lf 86322065875085) (lf 86322065875085)) (lf 7047094343) (lf 60480320979018) (lf 12215287960))) (node (node (node (lf 2483101701) (lf 1026937274548125780) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 7305793440084505690132) (lf 127005875298467) (lf 127005875298467)) (lf 123709085573325) (lf 3178765)) (node (node (lf 1695903) (lf 119858847760470) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8191237162221244547104) (lf 3154468903) (lf 3154468903)) (lf 120410684874907) (lf 10201686102)) (node (node (lf 819742003801809030) (lf 8634085149367948017748) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015575691422) (lf 8781623061066245931070) (lf 105015575691422) (lf 105015575691422)) (lf 127558718357668) (lf 125356540485732)) (node (node (lf 6375596055) (lf 7010456379322219577356) (lf 6375596055) (lf 6375596055)) (lf 58829979623499) (lf 7584211051) (lf 1080976070956417100))) (node (node (node (lf 83572548509830) (lf 1035926881885274156) (lf 83572548509830) (lf 83572548509830)) (node (lf 128104984289417) (lf 6494019608349008805910) (lf 128104984289417) (lf 128104984289417)) (lf 14295916739) (lf 3326231)) (node (node (lf 11879456909) (lf 1080989266974998628) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 7969786163542802956324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1008928926708908190) (lf 1035913683047514123)) (node (node (lf 972865490711117960) (lf 1080990361923141718) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14161600707) (lf 8560289158177139441734) (lf 14161600707) (lf 14161600707)) (lf 131407143526567) (lf 123154631229526)) (node (node (lf 123705863954589) (lf 7453250294686092181516) (lf 123705863954589) (lf 123705863954589)) (lf 8634058124478226456714) (lf 8855513644349823500462) (lf 1035953268822163556))) (node (node (node (lf 81000834017446539126980612) (lf 8486511174787770613804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 8191327228716233981974) (lf 129205167038635) (lf 129205167038635)) (lf 117112082825364) (lf 3260715)) (node (node (lf 14161207443) (lf 1008922876978135124) (lf 14161207443) (lf 14161207443)) (node (lf 1482916) (lf 8781541985277836836906) (lf 1482916) (lf 1482916)) (lf 15101321425) (lf 131952670539787)) (node (node (lf 6862900449933387776138) (lf 7674728314962298044424) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 125358554259650) (lf 7584161895) (lf 1080949682677350428)) (node (node (lf 11476967587) (lf 8781587004781436207116) (lf 11476967587) (lf 11476967587)) (lf 114362968260804) (lf 16175194321) (lf 954863187030343708)))) (node (node (node (node (lf 1138823) (lf 12215189590) (lf 1138823) (lf 1138823)) (node (lf 1026919682362613922) (lf 8191075026037589147668) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13893198023) (lf 901182)) (node (node (lf 1187979) (lf 981896881033134156) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 7231916398394055458848) (lf 95119232770189) (lf 95119232770189)) (lf 15034163352) (lf 3219847)) (node (node (lf 1237015) (lf 981896874993303628) (lf 1237015) (lf 1237015)) (node (lf 12752216234) (lf 8781623053369664536624) (lf 12752216234) (lf 12752216234)) (lf 1876069) (lf 125356406268004)) (node (node (lf 87971467575436) (lf 7305577262904345001996) (lf 87971467575436) (lf 87971467575436)) (lf 7047012361) (lf 495454789460115498) (lf 126455918035046))) (node (node (node (lf 73735) (lf 126455112319062) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 8781587009179482718228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 132505178579089) (lf 3293453)) (node (node (lf 1140957193) (lf 128654940913750) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 7969885240535582031904) (lf 7449468967) (lf 7449468967)) (lf 120410617757850) (lf 125354527252580)) (node (node (lf 88520954929289) (lf 8634112170965712289876) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228259873) (lf 8781541999571487998020) (lf 4228259873) (lf 4228259873)) (lf 57731273252903) (lf 1026922978950807610)) (node (node (lf 12819112095) (lf 6272613637970259607564) (lf 12819112095) (lf 12819112095)) (lf 99740291233317385788735498) (lf 7449960527) (lf 1026937273474383956))) (node (node (node (lf 221195) (lf 8412553061706957799468) (lf 221195) (lf 221195)) (node (lf 1044931881915957384) (lf 7674638250666331865110) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 981901281160872082) (lf 3293467)) (node (node (lf 14026940553) (lf 954865387798429754) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 8191327237512327004198) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122610177917086) (lf 12080971915)) (node (node (lf 85231410240267290920763402) (lf 8486529214475047567450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 8781623067663315697738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143297191) (lf 126450683002891)) (node (node (lf 123705863938193) (lf 7231916387398939181068) (lf 123705863938193) (lf 123705863938193)) (lf 44535388921925) (lf 1974385) (lf 837761900137103388))) (node (node (node (lf 112711552868493) (lf 12215287894) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167022243) (lf 6493974574551758274586) (lf 129205167022243) (lf 129205167022243)) (lf 52232641372183) (lf 3350935)) (node (node (lf 46731190509573) (lf 1080980471016194132) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642742935) (lf 7674701315354766327856) (lf 105015642742935) (lf 105015642742935)) (lf 15101272225) (lf 837764098019508268)) (node (node (lf 8043618172539877081226) (lf 7969885227341442498568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 98531217821735768159698950) (lf 860261) (lf 112161461567564)) (node (node (lf 15235113123) (lf 6493929535256949604372) (lf 15235113123) (lf 15235113123)) (lf 114362968211596) (lf 16175145137) (lf 837764099965665324)))) (node (node (node (node (lf 1204363) (lf 126456052383846) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 8781415872393642328084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16040714439) (lf 3187075)) (node (node (lf 1695889) (lf 1053954475071193164) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 8781442900588476366880) (lf 96768634470540) (lf 96768634470540)) (lf 51683154083914) (lf 12080840839)) (node (node (lf 1252047977422446598) (lf 8855473095452583051340) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 104466155389082) (lf 7969876249829001691198) (lf 104466155389082) (lf 104466155389082)) (lf 57181383196708) (lf 126455917928550)) (node (node (lf 2214846491) (lf 8191020978444014092300) (lf 2214846491) (lf 2214846491)) (lf 7047159877) (lf 129207851638955) (lf 116560447602772))) (node (node (node (lf 1122439) (lf 1026943871617892448) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 8191048005539336503318) (lf 92919941079177) (lf 92919941079177)) (lf 1080978823360118928) (lf 3260687)) (node (node (lf 2214731785) (lf 1035947773143072858) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 7969930276531855818784) (lf 12819243183) (lf 12819243183)) (lf 6510338139) (lf 131951597019248)) (node (node (lf 119307817394325) (lf 1053962166686400598) (lf 119307817394325) (lf 119307817394325)) (node (lf 4765294659) (lf 8781587035567761784900) (lf 4765294659) (lf 4765294659)) (lf 128108608643239) (lf 981896878013235276)) (node (node (lf 14966579355) (lf 7305631306099873546252) (lf 14966579355) (lf 14966579355)) (lf 120410282221763) (lf 132507192090831) (lf 119856968712278))) (node (node (node (lf 1269899) (lf 954857684774584364) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 8191210135125922136086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 46734747664404) (lf 3162407)) (node (node (lf 7674638256168252833928) (lf 1026922981836488762) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 7231916403891613597738) (lf 132503030833297) (lf 132503030833297)) (lf 53332689952801) (lf 116559507972180)) (node (node (lf 120407194837147) (lf 5460866824533992112136) (lf 120407194837147) (lf 120407194837147)) (node (lf 6778691653) (lf 8560289168072744091736) (lf 6778691653) (lf 6778691653)) (lf 8781695141208057757862) (lf 1035947770391609434)) (node (node (lf 1008894837821505680) (lf 8560081960708442816524) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 43985633099844) (lf 62129454063665) (lf 954862087518715932))) (node (node (node (lf 918828891648401546) (lf 126456052482150) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8633913990596238000266) (lf 7969714100451206758426) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5973401685) (lf 3293511)) (node (node (lf 99516339626131) (lf 1026940574022533210) (lf 99516339626131) (lf 99516339626131)) (node (lf 104465886920854) (lf 8781505959779352690736) (lf 104465886920854) (lf 104465886920854)) (lf 6913040483) (lf 12215287943)) (node (node (lf 15944730714125) (lf 8191327221019652587528) (lf 15944730714125) (lf 15944730714125)) (lf 126457193447558) (lf 132506789404841) (lf 123156577845344)) (node (node (lf 95119098552483) (lf 7453178241490100633620) (lf 95119098552483) (lf 95119098552483)) (lf 6376005711) (lf 811091) (lf 112162267005004))))) (node (node (node (node (node (lf 155659) (lf 125356406538340) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 6493974571253223391252) (lf 125906229436579) (lf 125906229436579)) (lf 6375989319) (lf 16510632146)) (node (node (lf 253963) (lf 1008908583192756282) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 8191210137324945391642) (lf 24741897609229) (lf 24741897609229)) (lf 6510288981) (lf 3342667)) (node (node (lf 117110136316053) (lf 1053968768856572006) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 8191246178216592326704) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 116560313245780)) (node (node (lf 17594132365324) (lf 5903624713299868942348) (lf 17594132365324) (lf 17594132365324)) (lf 7047012421) (lf 131957033566376) (lf 100067102097452))) (node (node (node (lf 1597603) (lf 1035940075756372044) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 7969786154746709934100) (lf 127004935774371) (lf 127004935774371)) (lf 7583965261) (lf 3227913)) (node (node (lf 1433735) (lf 1035944474608189524) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8781505950983259668512) (lf 3288719399) (lf 3288719399)) (lf 122610245066955) (lf 112160387719244)) (node (node (lf 100615985488019) (lf 1080980466318360660) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015844192430) (lf 7969930293024530235454) (lf 105015844192430) (lf 105015844192430)) (lf 127558718603428) (lf 116560447463508)) (node (node (lf 4228112411) (lf 7453160222693544607756) (lf 4228112411) (lf 4228112411)) (lf 7047094281) (lf 1071985919098699946) (lf 102264782635066))) (node (node (node (lf 1188959098322862084) (lf 98967589929004) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318121808009) (lf 8191075027137100775446) (lf 97318121808009) (lf 97318121808009)) (lf 6107603027) (lf 3227927)) (node (node (lf 5436219409) (lf 1053965470187470944) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 8560262115688654241824) (lf 12819226791) (lf 12819226791)) (lf 123710025195727) (lf 918820095219302428)) (node (node (lf 972865490711134356) (lf 1080987063388209238) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161584323) (lf 8191327255104513048646) (lf 14161584323) (lf 14161584323)) (lf 135805324288167) (lf 1008922874092453972)) (node (node (lf 6509830173) (lf 7969732107153134878732) (lf 6509830173) (lf 6509830173)) (lf 129207314768067) (lf 131407411994799) (lf 1008926173499752538))) (node (node (node (lf 42334217805837) (lf 1035922479141011500) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 7674755344256643710998) (lf 129204361732267) (lf 129204361732267)) (lf 119311307415701) (lf 3326247)) (node (node (lf 10403094675) (lf 1026932877441138764) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 7969849217236121141290) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123710025179345) (lf 126455112318987)) (node (node (lf 120407194820755) (lf 7969849198544423469064) (lf 120407194820755) (lf 120407194820755)) (lf 125908377247941) (lf 62129454243941) (lf 92369446961180)) (node (node (lf 2885984291) (lf 8781541968785162420236) (lf 2885984291) (lf 2885984291)) (lf 114912724082829) (lf 16175194345) (lf 1035926880811532316)))) (node (node (node (node (lf 548883) (lf 102266796572730) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 7453205263087864905748) (lf 125906229502117) (lf 125906229502117)) (lf 14027448519) (lf 852056)) (node (node (lf 647199) (lf 1080966177230815290) (lf 647199) (lf 647199)) (node (lf 26391299260428) (lf 6494019613846566944800) (lf 26391299260428) (lf 26391299260428)) (lf 15034163412) (lf 3342703)) (node (node (lf 954862087250813074) (lf 1008908577555529786) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34088820228122) (lf 8781587024572645507120) (lf 34088820228122) (lf 34088820228122)) (lf 15504007331) (lf 12080734294)) (node (node (lf 88521223348365) (lf 6493920523659648335884) (lf 88521223348365) (lf 88521223348365)) (lf 5436399625) (lf 60480320978986) (lf 102266662223930))) (node (node (node (lf 4630585349) (lf 1035944473802883156) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 7674737328758622568468) (lf 127005875364007) (lf 127005875364007)) (lf 132505178595533) (lf 3195149)) (node (node (lf 1695919) (lf 123157382692950) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8560172043696106668064) (lf 4228243499) (lf 4228243499)) (lf 122060489244874) (lf 119856969080922)) (node (node (lf 819742003734659206) (lf 8855446078252865290324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 860289795624386718) (lf 7674737355146901635140) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892455) (lf 128655075401834)) (node (node (lf 6375858207) (lf 7305604284502109274124) (lf 6375858207) (lf 6375858207)) (lf 99739700883462732043010058) (lf 7584211047) (lf 116558433796180))) (node (node (node (lf 92368641532038) (lf 1053941280394788908) (lf 92368641532038) (lf 92368641532038)) (node (lf 792726454291169416) (lf 8781415873493153955862) (lf 792726454291169416) (lf 792726454291169416)) (lf 14295916691) (lf 3195163)) (node (node (lf 14026940557) (lf 1053968768722354278) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 7969849213937586257956) (lf 1450033) (lf 1450033)) (lf 123160269373598) (lf 1035913685531148316)) (node (node (lf 1269787) (lf 8412724223781565628506) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 8781650087062056714310) (lf 15235342531) (lf 15235342531)) (lf 127008828350631) (lf 125353386082390)) (node (node (lf 123705863954585) (lf 7969759128750899150860) (lf 123705863954585) (lf 123705863954585)) (lf 8634058123378647646346) (lf 1080995317913600174) (lf 1080989265095950436))) (node (node (node (lf 81000834017453136398098442) (lf 8486529189186280128556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816082649251) (lf 8781623039076013375510) (lf 102816082649251) (lf 102816082649251)) (lf 118761551593620) (lf 3309867)) (node (node (lf 14161240211) (lf 1026937275487649876) (lf 14161240211) (lf 14161240211)) (node (lf 1482900) (lf 8191327239711350259754) (lf 1482900) (lf 1482900)) (lf 123710025113761) (lf 98967589584903)) (node (node (lf 8043492070650799079562) (lf 7969876220142187741192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 125358554316997) (lf 860263) (lf 12080971928)) (node (node (lf 15235063971) (lf 8191327223218675843084) (lf 15235063971) (lf 15235063971)) (lf 936861435992506508) (lf 16175194289) (lf 1026920781068402716)))) (node (node (node (node (lf 1204359) (lf 119858982617178) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 8560009907512451268628) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14966972619) (lf 770110)) (node (node (lf 1187975) (lf 1008918478797406284) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 7305703374689027883040) (lf 97318390243469) (lf 97318390243469)) (lf 123159866671256) (lf 11275534471)) (node (node (lf 1252017190627065862) (lf 8634058123372137234508) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12752216218) (lf 8560289146082511536176) (lf 12752216218) (lf 12752216218)) (lf 57181383442500) (lf 125356406300772)) (node (node (lf 86321998758028) (lf 7453151215494289850380) (lf 86321998758028) (lf 86321998758028)) (lf 5973352517) (lf 131407411962059) (lf 128654941290602))) (node (node (node (lf 188423) (lf 1008926174573494362) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 8191327227616722354196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 132506252353681) (lf 3162383)) (node (node (lf 2214731789) (lf 131953475846230) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 8191246169420499304480) (lf 7449600047) (lf 7449600047)) (lf 999919527894007962) (lf 126454038847590)) (node (node (lf 119307817394327) (lf 8855473099850629562452) (lf 119307817394327) (lf 119307817394327)) (node (lf 401441) (lf 7969930296323065118788) (lf 401441) (lf 401441)) (lf 61029808136231) (lf 1035930175722176523)) (node (node (lf 14966595743) (lf 6493974566855176880140) (lf 14966595743) (lf 14966595743)) (lf 113813212455107) (lf 7449960495) (lf 1035944472729141332))) (node (node (node (lf 352267) (lf 8486340038001930223660) (lf 352267) (lf 352267)) (node (lf 1044931881915941000) (lf 7969786155846221561878) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 48933972254741) (lf 3326235)) (node (node (lf 11879587985) (lf 102266795900986) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 8560262118987189125158) (lf 132503030849709) (lf 132503030849709)) (lf 1843297) (lf 12215189639)) (node (node (lf 85232590957989897410068490) (lf 8486529217773582450784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 8191327260602071187536) (lf 1613893) (lf 1613893)) (lf 135805189808295) (lf 1008926172627337306)) (node (node (lf 123705863905425) (lf 7305703363693911605260) (lf 123705863905425) (lf 123705863905425)) (lf 44535388921869) (lf 62129856913489) (lf 810742501396021276))) (node (node (node (lf 112711552966797) (lf 119858982715482) (lf 112711552966797) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 7010483408616565243930) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 423386749323591750) (lf 3211591)) (node (node (lf 86321931657363) (lf 119858981978198) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322663) (lf 7969849220534656024624) (lf 135802505322663) (lf 135802505322663)) (lf 15101206689) (lf 94567328825388)) (node (node (lf 1286173) (lf 8560181037701221892104) (lf 1286173) (lf 1286173)) (lf 127007486173379) (lf 925801) (lf 116559508078676)) (node (node (lf 1017906985415508131) (lf 6272586620770541846548) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1695823) (lf 132506789224625) (lf 1053936882079842348)))) (node (node (node (node (lf 1335435) (lf 128655075639402) (lf 1335435) (lf 1335435)) (node (lf 1324114368157466630) (lf 7010555462912068419604) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 16040845519) (lf 3227907)) (node (node (lf 1302667) (lf 116560312844372) (lf 1302667) (lf 1302667)) (node (lf 95119165653132) (lf 7674701306558673305632) (lf 95119165653132) (lf 95119165653132)) (lf 51683154083866) (lf 12080840843)) (node (node (lf 10256777031044682629126) (lf 981901273039814740) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 7674737351848366751806) (lf 1564735) (lf 1564735)) (lf 128108474425541) (lf 128654941151338)) (node (node (lf 2214846487) (lf 8559955859918876213260) (lf 2214846487) (lf 2214846487)) (lf 5973254153) (lf 130857656139978) (lf 12215058518))) (node (node (node (lf 1237127) (lf 1080989266169692260) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 6493974572352735019030) (lf 128104447402149) (lf 128104447402149)) (lf 1080987069898670224) (lf 3293455)) (node (node (lf 3288473609) (lf 1053962171652587610) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 8191291205416773091360) (lf 16040468655) (lf 16040468655)) (lf 6510338135) (lf 92369446854684)) (node (node (lf 119307280490633) (lf 1080983764853276758) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033730115) (lf 8191327254005001420868) (lf 5033730115) (lf 5033730115)) (lf 135805726957799) (lf 981896878281670732)) (node (node (lf 12819095703) (lf 7453205258689818394636) (lf 12819095703) (lf 12819095703)) (lf 129206375243971) (lf 132507192090799) (lf 123155503644758))) (node (node (node (lf 1400971) (lf 8265096202707324796972) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 7453367393773962166294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48384216432660) (lf 3211559)) (node (node (lf 1204243) (lf 1035930181091246138) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 7305703380186586021930) (lf 132503030800529) (lf 132503030800529)) (lf 53332287299617) (lf 11275395158)) (node (node (lf 102814874558611) (lf 8191075019440519381000) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 8781650096957661364312) (lf 55531042086981) (lf 55531042086981)) (lf 9076843046387410583718) (lf 1053962168901124186)) (node (node (lf 1008894837821472912) (lf 8781442889593360089100) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 43985633099788) (lf 62129789796432) (lf 98966516187164))) (node (node (node (lf 918828892453707914) (lf 128655075737706) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8633913991695749628042) (lf 6494019610548032061466) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 5973401685) (lf 3342663)) (node (node (lf 117108525670547) (lf 1026943872557416544) (lf 117108525670547) (lf 117108525670547)) (node (lf 135252682399910) (lf 7674728336952530599984) (lf 135252682399910) (lf 135252682399910)) (lf 7181475939) (lf 12215287819)) (node (node (lf 18143888187405) (lf 8560262102494514708488) (lf 18143888187405) (lf 18143888187405)) (lf 126457663250566) (lf 132506789388457) (lf 125355601100900)) (node (node (lf 99517145063587) (lf 7674539170375017906196) (lf 99517145063587) (lf 99517145063587)) (lf 7449747535) (lf 811059) (lf 116560313516116))))))
set_option maxRecDepth 524288 in
private def p27310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e01a804682ab01540aa421b8072086a036c05300d9097e02b825e82af01540ab406980a601a21d8c05907610dd601d8374843f00e410f421d80720872110c0390441046601b8118823700dc08d411d806e047208bc037022d0ebe02c83ae876701641d9406b80a601aa037c05300dd098602b8260876b01641da40138d22004a32dc6910cb518de34986368d031a4c34046758cea1a3a30fc6890d19004e30f801297d700e45f54bfb81c600dc5fd4c238082308a5e2c05f17892f1e02f8bc696fb010c5be4b9581b22e521e4c061079101fe02d807e80fb016c03e4b7180822dc2118c04104610f2e03083ca879f01841e74239808208e211ac041046908ce0208232846f010411b427f80be09fa13bc05f04ed09e602f827884f7017c13d4b7780be2dda13ec05f04f904a601f8128825b00fc096412f807e04ba03dc05b00f504ae01f812a96df01745b7416f80ba05ba0b6c05d02d905ce02e817286fb010c1be437f80860dfa5d1c34b17452d9e0208b6698df03245fc4c6d85963072635c511005131a60e9861a941f14142d249bf937e05ec0bc8996937f26fc0be8a0e809b00fc09a80d100990dee00b802506f50e06021838098cf036421e4c37817e18aa332cc370cc9218e25f88628d0f19d43434c6581c2045a631c05d037a3162027c03d009d3186073802898bf07ac10946698cd2098262ec2c50ba518f60688bf8812718f40494c2b807230aa62dc0db081e02c262cc0db18af1044058491588ea2452608cc1100d93156126804e98a700d4345462180ae047a0bac05d0c4205d233bc64f0ced310e1a08c42980330040494beb855a2faa628c0db189d1a5633b86838d2a1a0a627c05f057202c21e6c0610799313616e80b087a301841e84c4b80820aec0584c49834e0154623c0e3023d2fbe5f78092988b10d405846418c82024a621c58b07691fde2c587f68c6f18dc0494bed97da0872620c321101d30fe2fb82e8981300d4016804697e702f4153862b806a18ac3448665043600340028bf28c5700d4315864b181130066008220987b17dc1724c3b85020b82615c0e3034a015c184815518563014328466f8d1219ba5fbc05f17ed30e601f81c1025519fe33a867e986f1a2432a4c119822024a61ac295186707b410846398c72024a618c1eb042130be04c82e0985b189c3184c2b81c6045a12ec30904b912ee22484bb093d2f960208be498530af41954c2780ae0972612c1b1033118d633786890c6901e602d80cd052e01e2611c2bb04612f9615d8be48c7f18fc0494c21837e0c0a60fc4bf0c2d2ff60658bfc983b104c0584c038192303a5fac099013e01e2334c09317ea19a2111c1e90a6e088a330c6910cc1189e3488626823f00dc0498c03023d306e0da8c1981b213cc0ef4c17868a0fd2339c6690ce60b52317c6950c5d19c633882d49817015c01c81e91816097c32f8c158d2a19a2600cc010cc1304e01c8c0a982318dc349862c981f016c03c463b8c76024a33cc6910cf1303620b84d4981707a410e4647868211d41ba4621804609fa30ec0930c6e18ec30e86210c4a191c604c0470006045a339c6950ce5301e030840d01612ffe5ff8092980b1a443234c038c8e3006348863a97ff18f45d4811697fb016c0c780788c871a4c3214be7806e00b405e868b808e024c5f386248ca71a2c3294bfb834a045a5fcc03d00991976349865c809700f4025464f8d2a193a5fbc1ed04fd2fd634a863897df2fbc31f417180ba05c2324c6490d16198a5f9c117008e2fc632186930c492e860308ba097df086c311c6230cc92fb633280930c4618fa5f4c05d17d12fae0f4821a97d303ac0ba4671812619c45f3c6930c6d2f960f5823080a300f40284be3804e08425f0c20d05d92f7e02e81748653106c26a4327865202ac1934bdd89162f6e2bb860e83e707cc3034bd98ade183a5ebc0d903b92f560e1832b015e134a5e9c1ef00512f4608182ee979f04140c94bcd820a11aa5e5c10705dd2f2603981d503292f1e1618276978b0b0413c444187820fb221cc439013a110223ec47d1787111422c4bc1804a0da25dfc1ed06352ef618b831b00be07b416182789777018420a834b07a12ee6072810a976f2edc55a838d15792ede1d1839115652ed65da8979071a25d25dacbad12f60e444b94bb38c32161a5d8c2d5175f19743498670975b0e8c1c5897686f3010c1bc4bab807a034409d804c8cf719ec5d4c68b0c912e9e1bd853b0a8a181a5d2c0a3015200a20f7c1ef0c0d2e8e021841506f12e8620b83d0828300f406c8140973f107c0584b9d81d211525cdc3470692181a5ccc0d1007a05060a0804c972f039408641e1812e02940ee41db83c202640ed4b9589de104421f4b93815607725c8c03d01a6091c0274b8f807a092c0274b8d81f2080c0144b8b857e17425c4c20d0a592dfe030834516fd2e1e20784cf80860d0c1bd44cb899e02b42654b85807a03540274b83836e13bc20884d0970300f406a804c96ff0f9420683c896fb103c1bc4b7b840e00a25bcc3ad09392dde0f8827696eb180c0dc81bb06012dce1d684a296e315545b34b6f81de05ba497cb6f125e11fc4a34b6f8902121c4934b6d889a113c0144b6b8416083c4064b6985a217925b3c1f1058208e25b2c4bb0892127247cc483091623e25b1c2d10515) (q (ReplayFast.packedGroup 6 0xc24142806902aa000c006863480d31954329866f0c66097400280689b2b126c0ab4635854a18d26c9c1a501c604626c8c037035a18fa6c7c1ab01c2045a6c6c3530c0d362e1a280289b1304c4095468d855a0872169c53700b2162c0f48bed043a1a3433382d30cea16e26c3c1950332039c5ef4d858832165c1a983ca9b070eac2594d81807e04ac00e80b09aff0104119801f016135f61ae8d7b89fe145a6bcc35b0aea145a6bbc1b51a5d1d563aa85249aeb141413385a09ae70fd427884689ae30404178449d897a12726b7c077053935b624687629947018402f8ca29ad703cc1794d6980b6017c107829e94c3018402f85b10b461cea4d4c4270bbd2696030805d09650f661ec89a907aa26921ecc3d707b229823abc4c5097e1d5a6b3c0a3012a17a421f4d65859e0a3a6b0c06100be283c02d80211ac1358e25c86169ac30db41f94d5f8dca15a43744d5d80c2016c21883f0940b13fc28c49f784b626d602f89f7136a05ec0be8a04936b27dc02d805f131a05e44da4d5b8aca149a539c06100ba29ca6abc4ff04b60eb42c94a73889612d229cc5390c0d27de02d805f00ba26ac539817f13ed26e6104829e935b26e44d64a77803a027c09749b99aae28240be89b8935b26b453b4a85897a127a4f0ca85154205ec4f04d5980b601740ca49f980b601740cb49ad93f205fc4d64d5782f205ec4c849c382fa270a6aac2c103e208ca5f8cbf1022d354e15d81eb047608ca411c82d06b6208a6a8c5b10c29353e0fa86069a9b07ac11f82328d2b10041a083750d2a0ed2275c4eb09a5352e20283410a6e0dd26a4c2b3035e18ea26ec4dd09b2137c55644dd967e13745554d4783760c4c0b64d45836a02c26a1c0d7036e02c26a0c41d06fd34fe2fb840f087934f615c829103da09da69dc0251a522db40864d398ade2d8456b8537169134de27f851a9a6b34bc058805d063534ce1eb83d51325309e06c80cb133118d614280690c6a309a698c555047130b661680689a5f017c16180b09a5b038407189849a57079c1438c269a531434693c6090c0d349604e809b0b9d348e03a829c9a430a940f3828304bd347e04e804e9a3b06e4075812e9a1310546844d1b86262f1a68cc06707c50bae2c7831f04b20c52171c2eb01360b8a68bc0770331345627e85189a27039c0b64d118b5a1852687c35708b13436161832c9a17112c2344d0986960e02683c1f905d93416067807c9a070fa43aac34506d11b363aa86cc8ec7112c23546cd8d9a33b43b1471b82c60c6a252c4c509491b9e03b8163032d1b3637386cd0e3534063028525068e0da23aac4830ea91c6e38d8cff841a0bc267bc16319eb0f0425a4ced8aea183a3adc3670a551d2e10782ec8d9b1b343ad80f300aa01640298c17030a33b43a546cd99fe03cc366473784da0c6a366c05500a606143668cf50e6e33dc0b18617097212c267fc0f30886112c3a5875519fb11fc22d4cfb8b5a164267cc5050b3d33de18f8163062d33d602a8057061f0c841874cf3878212ba678c163096133b667686cc99df14240144ced82121c6a675c4bd094133a6161832a99cf08241764ce58a12141c0144ce3889612ba626c2d7189933860ea81cd0161337e2b8860e99bb14142934cdb84da0c5266cc1ed04f1335e08482f299ab071c0c14cd3882210dc0584cd189fe164a60bc447094519f601c867d0cf2188c31d800904392a1e02c84050c6d297602d80cb016128f61e68c1707a128ee51d81a514b928ee51e8a3b035a2a1a51ec1ab034e06bc51e4ca781b2329a52ec1a9034e29724e9c2ab056e274a667c1b701b2315a33dc03708ea191c33d8118999700c401b80b719962eb4666c6430c59332e0bf80689993142c2cf4c3d837203ac0b644a989522dba317c24918790726034862f039132e60698cb883df181c0f780290a0e085a663c52306d533160b6817101de12ba339c28303ce19ca5f7c05500720acc0d38bee98d7144c635454b8a9615443034cc3857a0b9a660c34f069a181a334c057055e0c243344cbf97360da265ec40f070132ee0da832a997309340274cb7883a0e0261fc0db187d32d620d8380996700fc0df80b0996314142924caf855a07a402b803917dd32b615f85eb05c932ae30c82e8995302bc21d4ca789de07725cfc1c3173d044e1768112994b17442e78ca38a16169232dc0310cb532862de80b0993f034c5fc4c9d81ca04ba636c1bf007e31b232cc02506f118be31786588cb70a1c32d4c9b97360db264cc41f18fd325e17c8606992b0a9c29985d90b712e7e1658b9e9927106c1bf4c918c920882647c41109a5323620d8378991714843034c8987b601aa643c34306f132161a183689907009c1b54bb1854e14cc2ec8bb10439320623a811898ff0b2c2e84c7d83fe00a263dc41d099d31e61658c77883a02c2339c2a50ce6097a63ac2cb065531ce01182ef042d31c6064804e98cb038c0ce8631180a045a62dc0cf07d601f262acbf1008d31260238bf117f519ae165832c8cb7079c12f81fb83f6196c3354c4381b210ea608c05318212fb601c8bec980300e46004ba780862e9a5f3c19f17cd097602b825c981701646214bf385663122111c03b0445191e2018646976b15945da4bad833e3192349c04318a91a460218c5a8d1f067c5f9468d855a302a344c3a51759) (ReplayFast.packedGroup 6 0x223445a8e35118e1864391830b03da11fc687852a86170c8418585ff191538d61908b389c67234c66f88ca9c6312c42298603062e09a413283b900c20ef47148cb3005201040528e2d86060cb2710c8d3116a232c23f8cde919b16b44664b39983e22d2447c1111c5a00a2443c061022200a40f08e2e85a7053c1698619111e221a557c57b05d1221e1d582591bf233ec12c8886911f1864134816b077a0964391c061075600a438f8cfb0e45221e187888e8d2f122430743118b5e1852169c14f05a61a5c1d58259110e231c2c985ff06211a5e1de80610e2638aa182c56f12ad0b4e16983b9060a1a5c61e8e1b141238645578e21087e0f942f685f90be6371415085250416140c0278d09091e051459c8d390f6d388655786971c320ee470d8a09187a0c1421f83e50bda17e42f982a10a4a12141058503009e342424781491a721e52557c6970772386c18283e5084609641d5843f0be6371450a83ab090a2abc6688e1d0fc92abe4658575155d1a5e18283b9077a01847108e2b1c32025c01f803d087e17e46e282a10416123c0a286969c5f00fc716c03d02861a72715c26902d600a2714c09700513886134816b077a096403083ab1c3e00a2645c8cb06ba3882557c7e91196071c1ae8aae860b0c141fa84ad077a0db464586010c362fde5fb8e251a7a389e2fa85269c4b0a8429185fa97ef17bc1628bf705412f765ee88d29a9f12fc45a4c8b9a9e09fc15c8c8b0541388e17e8a9f10fd0c16134816b077a018470c8029012e371401f803d060a00fc01e81450d3906060e381809c43164c46588d30ae6145a70fc71519a21c7a70ec1c709c928260f882c104fd281e50383311411386e04d809904fe008c0b64e1981ce04426f1c2fd0c152ce624087ae860b050c24842d3895a0ee41de825900c20eac14a83e907ce01d451982d30e26136c61e8aa90a5618046f182c1060a21e2554c8c319a2231a26dc26502d202c2169c06114660a5425682d309b630f4554852b0c02378c160830510e52aa612c83ab142928ce1618d470376005c0584a15914a334445444db80c205ac134870700510b4e14a806305a614ac27d814f04b20eac2c984da89bb16c446842d3895a053c12c83ab05a605ac70b44db8fd2071c70c44d988f2136c26c84df09ba115c50a44db94662ce426d8aa89c33060c3f44e179bf22a7e2c985ff09fe0c4444442d385260b4c54f861b1c2b17ec2b28e13890a183a6fcc30f11192a7e6e280611c26123c26e42d382220a4c03082d3153e06c40b682651bf202c254fcd471466385454f833715e9385619984e49467115c51984db1421384e1628df90052353c2e9860906ba21ea6fcc35d0e290b4e1498aff05a637160d881dc85a7351c58d833515510556202815483930a941694069855201a205bc0b7039119a60d3866898e703946394d498072352233dc1ad0cf530de1538c369b87108c6fc4da1858236826dac3951b6936566e18dc4991306a46ca40bb8176322269fc0db1a7d13ae0db84ea8c5f036c31744a58892129212ec2af04b9302e2008c0a84470ac411146478076191a618c23d1861377e0de8dde80d700c40354d89836636222b3c5671a2934c61648d309c23070c3354ca7836e329a5d6c03717591a4e0698692895306f42544b7785822dda704ce0900f9383e1e683cb08960d142364e0d84f202bc1e544a38bfa128a705c1630965382604d809d04f2009c1e54e07883e0b140584e058836321a701c1631bdd380615d82369bff008c10a4be584762f9264ec12d193a053253ec1e50435270e1af8d3682f305e44e18a7c9bfb036c06b84f89bf733041bc4df9871e37326e0c6090a0615625dac0b5176936de18d829117791a2605a897b0d1225fa05acdc11b6d00ae01580b49bef0794159821a80f7032403d4df581ca04cc0864df384920a442918df183da084a6f7c44b096137b60de8d129bd7181c5cd8de98a1e00a26f3c34316f90cbe18d832e9bcb150465b4bc583e22f12616c2b3180102d605a8c2d008d378e6a786070b3a09fa6f0c0bd008d377e20b84ab09a1377628883bf0b3d32ae06b8cab03bd376e0df832c8b9707ac11c45c98b9202bc2e54d978a6e365a6ecc44708b1375e2738499099937562dd855c9367067c061811e82f305fc0bc89b29ba712340ec4dd18152025c1f5843b0c3210f26e7c1ad190137366e6839b07422d126e6cb2f074e2cca035c17f016e01aa6e5c5250c0a11b26dac38d1b69372604b818b07d201ea31bc0bf054e18dc08f86250006011a6e3c391073a25aa6e2cdc516620ea45994dc5873e0e845a44dc387120e541c98b409b830e4c1c7839516b136fe0f48bec98270ab46094dbd92ee0e144b84dbb801e0dd26dccabf071e2ada6dbcdb7074a0e9c5a44db796860ea45a24db5870e25b26d9c5030a4d29e6341865e8ac30acc315455d8ac218042ae49af935e29e40be89bc935f05fc0bc89ae9b630f042cf4daf80ee0fd26d6c3210c2d311e0d28c469b57087432481189b5301046d3c03f0605369602180411b47140c2af4da183e2355416d82789b3f0a9c5f64d9d8c0a07da6cdc31704fd36660f28d97856a0872530cba507011a16030805f0b52162c530873b0e72142c2d3466f8a92353232ac09d0136174a31ac3e90c670d141e44155876216e430f868480d3))) (q (q (ReplayFast.packedGroup 6 0x22343914a33836207740b7809d004a0f42391c6190e460eac7214939897e24e2446c26900c20d9c23680e7111300a41a98e4e8e471864251c3ab16c90b4e030844b077a0ee425882d30dce128c03b816102ba1c8c0f682631c520a8405880d701b6345c6d784671bfa186a3f5cbf904a9128e25180610772112c25882d31c3628cc0a783bd04b20eac4448e1706ce11a4236848d0fd5222661e8a09029e096403083ab11121c8c073846d06ce388a444c25903ea07b43ad8aa9119a2f723f5c0e70215128e22584b105a6053c12c87eb01ce11b41b384a28fd7112c25882d300c2053c1de82590e4607d40f6875b094718641d58aa9153e38d444642d3877a018418982d31c551176245860e85a7010401f82fd0df905d616984a308ba05d403b87eb11122f7c0cb819518d2043a444c023004a09fc3ffc0af07a11fae05580ad1b411e5e0dd832a82eb0b4c22e817504b20eac50a8e610afe1ffa0bac2d30946117430c817504b20eac3cb8e2d19a2230c730857f10091e5e12c83ab0fd63974730417580ee0eac4448a850f2e02bc056817488bb128c169845c9c6f148c1504bf780362fda3cbc7970329387e0e580b09bf318644514cfb845615725dac1d1021d11761348265177609641d5845d110e2ed467d8e591c6d33ee03b8061075622fc38f88a9088e22247258daf085a10cc27b80b102b60652443c0770c3223041b1888717ef02a41e848c180ee36bc723840d0a4a0d4c1e848899ca622a2443c06106c60f44014809d015a057c0cb819501ee077a22ec259075628543f5845d19a2233471688838c32230a22ec3ab04b21fac2238e1f04ca01dc0308c171c5a053c4638197032a03cc670845d081a0d5c6d7479783a61e5a3f5c8bf19a222ea251c88705a609641d587eb110622843ee88a902a2128c2c947eb85a6221c4448bf71cc228245dd825907561fac4608e571cc6140c2bd852b03da09fc16285630c1233ec41047eb8fd6223445f81511bf1398e2238e4b86ae122422c4bf79cc22fdc05783d106a60d147254bf784fe009c0fa81ed07a214ac2178bf69cc338ec13f80af07a2397e1a983450a4939762bc85951179395e67d859511a1230667d88c09c7707d40f68526911309641d58a151cae334444488bb1c761f9272dc60905fd395e44688bf0fd238ee0a88c169b4309fc01383d08adb15b43074887910e09641d58da11c751fae3f58cfb0fd136861d58259110e0b4c6d08265176a2eec72b8e5999f61224440860f0aca37045ec88d09caf0eac1328bb51776234c45f8e57063e0c44467880b10fe15ec6e04e57862e39560a78c169c4306e4075816e9b43221c12c83ab119a3682709c35d08b936867108a14976b10642e74b4f829e0c5a1b9c4c506e5257e2d7861286e70dcc5a7491f897a12fc48f44dd8b5a1372443c2d3110e10641db842f015a027430c895f17760eac6d04689976a1a226d0c2db0522096472a804f0bea149c2818da10ffe123c70988af118a11fc69c4e13976a384a72aca151c86394e45f88c71c5b111c24e495f97760eac2fd85650c32077471683f51ca615e42bf8c7112bd250e262894292bf257c6dc88a11146229c25e85b10c2536e6709880492bf22fc3f488c7097a071c6dc895e9ca7096450a8e43117e1fa446388cb097a071c1ae8aac9ca32f643f34e2d87d238941b6488785a6221c1e883451c59221e16983d1068a0d4c4438e4f8a4a392e29582951c8d221e1698887052a0f4454283451c962a14726c3ab1c99392e45487e9118e071c24383f508461392443c2d307a2221c00d82a100ea392c6bb83169c970eac16983d1068a009408882a107ce18647258e4d84b2390a725c8a9117e1fa446384d9097a071c2714b65917e231c5b288b49c5b0a4c2fc83f4910f0b4c4438e2c9c931494723c5f307e938b654283d1029e0d141a98259075638b41fa8e431c8b17cc2924e4399a2390645d88c316ca22c271fc8a316ca227a718c1430edd38b61d588a9182e22fa542c4311479221e16983d1029e0d141a983ab052a14ac12c8619110e285466888bb0616230a443c8a9117e231c185c44715090b4e1698061077a0ee403b830b1c7e05740b0814f110e38c471686e700ee096403083ab05420ae46278ce1086637f468b83f508f203cc1ab8df908be38da71fc197032a12c42298e3f1c5a0a8271fc6e701ae313c0e5810e9c63221c30d4c9d993a052a716c1ed0e451b9e00c80a704fd0c2e03b83bd00c209940b182690dce065425880e91b12180c18b81b5061600a2443c07707720ef403088871c5a221c03b8197032a12c40748e309c7b02ac0ef4e318e46043c0e58e289c5b05840ae87231c5300640f68c4d0541221e03b826502c609a43738195096203a46c486031c520c5c6bb81b50617010471642d384b20eac16984b10c0a114c718830b110e38ee4548e3799f622aa443c3bd04b201841d5888311520c8450a872303da149c2bc8d51114d0c2e1698e310962114c30288870615165628085b10b29221e1de825900c20eac44388cd0e4638dc71cc1ed0a5538de1ab8cfb08fa22da466ccd1119a1642443c3bd0c3209641d58e37110e07b429583e517ef0fa45fb4e3799a22aa444488b10642307a185c2d31c620c2c2584c8b86f2158a391c27f014e00a2185c4530c0a110c1de82590756) (ReplayFast.packedGroup 6 0x16d430b8cd5030202cc26180f5182113ee46184871c2d019603288a900ca35cc03d83ab09f628cc1e587db881a1f5e20c83df0852229a27dc0651122229422bc4ff1af1019627d871b00f601946b983ab0fae1fa422b86ff94660f2c206841907be163621487e688af1fa41d587db0fca0d7c66883e1050e270a032c07b00ca115a260c3511b19115e1d5889d109e019c1ac83e087bf15e4719855d0bf637045f241fb88fe121c4a0406589f601ec03281fb07560c6c0a786190982019c1f083df030a0d5c21184570c1e1594292852d1b0a07e46b285fa8983225c24384c0885314042d8858c83f718644248487038e138c25f884680cb13ec03d83ab08520c1c37f884b06be345c15883e11386019c03281e703f634aa425c6ff0c32225c2438cec8dff226442580670c320c6c461814f19a910a62148e3489f70eac03d82591c1a1bfc27d8a148b23074c08744fb9c4601ec70686ff1c122f1412c8d73075613ec3f48163032e12c44a280f30886116a27dc5910b2633442d484fb0fca386c0b185630c0612c271fc0670519388e03d8e0d0dfe388a4a2c3ab0c322512711c3ab04b210a47118e3599a2220a214c1770851383601180251c19388e42788cb113a0d7c691c06707c11bfe37f8a33804e0d4c1a2852b0a4a15fc10846ff87962e940fa81ed07cd060e427889d00ce060a214c4d71a450f9e1b4852a80f70f9c51984290fba10a403d86fe9bf3108c1ef46ff8dfe37e23efc22b0abd10a630c87df00f610a438588049a1f1f8449ac32d06291f7e03d83e71466135c21487df0e161f423efc07b0dfd1c2e16d820b05351bfe0e3831b062a053c18f8cd50672018c167829c8983071c27184bf112510a603d83e7075610a446388c30982225a214c429090e1bee67688ca89830d7c1f084c11a6d16561678338885301ec1f38a33063612b424384290fbe1f92260c1f900c60a7a214c5d50982121c14085d50756071c2ca887b10e21bfc37d8cd11a2e138c27282b107fe130c30884290ce20ce22cac1c7090e1824694860707963614206860f09c6159425f880105b617ea260c487075613043f287e709b715a430744c185020c5418f8487038e388c02b84db09c6139426184bf098210a419c870b054a19c226dc899113616c468b407b87ce09a426d807b0c32096471887070b2a24b449a848b17b116561d58595114d01ee26d83e71a1e28cc405820b0afe0b6c12b807b05411c1e28185790a4a0d143834e338a0615e42934d0f89b60f9c6b9826904ca09641d586190b2a164c2c88e331a1e13ec2d485790a4e157410582309c6716542c885a91a1e15e46e04d0f8b2617f446284871a1e2332718c45302d612c2714c40d0795386e465859511911f7e3ed87df1b430d7c5e14d239a46231c3f488b508f7071c23d8e149a47334446188b108f6386a26dc61907560f9c12c8a151ae6018469183171c5210341e5801b068a136c06a848f091236842b285751b2a22641ac896e9c53348c18b84ad07560f9c12c8a33142a38a420c8c5d079634a4711887e9c5336842b285fb05b6202c711c9451c3733443f288c31c2f22c40e38e15897e138a6d0c9450c1d35ce1a584150795348e13483e7062612c422983510e0d2516243847f128a33444a04a3382c612c418d845306a209a4383cba507950f9e0ba871b00f305d43f0807883c3123c344407982ea0c6c383861902ea0f9c0f08bbb02de28cc70c80eb00f20a7414f85f5091e2e44344407987d201e414d820b1a4501e62fa80790a59348e6388e3098d305bc18d47078c321c1a250c14f0941223e19283148e0f1c1c0ba87e1862a06ec18d470782ea0c6c0ba81e10756053c0b78315063e1c1c71f88a08e0f00941e88419085e05d438388b9150a22ba383c0231c2a0b6c10a829f00c633543f084bd0c2d13666268029040a0a6a0f0c61903c10f9e1f385f9053907860ba831b02d2053c1dc806103c2228c3ee87071a4507860308175077a0ee418d816902d607843898c4d00520a6c0fe880483c305d418d816b077a018426c8019007e078444744d982ea01841dc831b02d605a418a8c4d18d20a7404d82cb02220fa41f38dc50bf613644444d23989a0a740318cd49a2f13fc2c64c69989a348c0584bdd87ca1034234844d08960f42169c4830c1d03ee16980fb17ee09a403b872303b201845b6846d020a35cc24a472380c22db4234846b068a137607f802883b301841a284670052057c0cb40fb84d201841698bf716da1c8c0ec836701f618646b982950eb6140c18b831f17ba137430a43738b620dca5eec8d30622233a07dc2d303b203ec30d48cd8b2613ec446c5251113159430740fb84d201845fb8b6d06ce11b4234849501f622220ecc259075607645ee86191199076613482d318d222340ec84791c652a16262861683b301845fb8b6d08d211ac542834507a200a404e80ad01f60762634c619111931861e8840d07e92f761698e4d111b0b4c4464b6581f600a2554c0ad0659223646387e9117e12f40e3848b09c51c8e13482d317ee01845b682d304d22fdc0308723153e22341b3846d01ce05bc014810b013202b41a9848d087e14ac14a83f4911b1c8c12c83ab119a223254fc06108d211ac1a28c60911b0b4c0a783ab11192a1623483e509f1223645f84a511691c8e1698bf704b2)) (q (ReplayFast.packedGroup 6 0x1bc418a41858c12143c30340fb8c32061407d83cf068a0d440138bf700ca07641e68d790e450f3627f83cf004a0f3405683ab109907660c280fb079e0d141a98351004e2fdc03281d90e4611b423c8105111a1e4a0ecc065030a03ec1e683cf004a02b463483cf068a0d440128027075607643838e4083b309641d58e1b04b20eac2348479119903ee032818501f6008c01383d1015a10bc0ec826918d201dc4608daf1ade0a7c1ab82db03f234dc40341d9830a03ec01383d1083210bc05680af00ca18645fb8bbb00c20eac0ec86ff0e2a1f945da87ff8aea117238ac3ab004e0f4420c80ad015e2eec1fa87ff0886180c3028715176a127444347ff875611b40c6885f06351bfe1d586ff1176230c25e8617063e2d3c67547e590be33ba38ac5630e2a2f1449a47158c0a180c66a46ff804e0f4421783670ffe14241fa831b0a4a06342b2859588de128623c860e83b3061407d802707a202b401180650c320eac37f8e4109fe213207dc065030a18645fb80610fca2db407d80770e4607646bc40fb80ca01840c28bf70fca2db407d84a10a2a1c542ca8468894301845fb8b6d09421c54236894510f512860308bf716da0d9c234846d08f2251425083d106a622324a2c94501ce0c6a3f2c065030a2fdc03087e51a2e36e45b68d8c9b7310345bf8bdd086a17e42f983d108f20d4410b846d020a2fe412b8ced100d36365fb8d8d07d207626c6c3f508da06346bec31b062e0b0c13c4d7988da041424a4d1786ce28cc3ff83d10636057c5d247e580ca061430c8bf700c20eac37f8e411a2e33442d482591af22db41d580650c321bfc7208d7d0fca0d1425083d09afb16545ee4d79875601940c286190dfe3904668825917ee35e422789449af333b423c8a9f0635359619683169a5710942704cfb820a372a460c36711811ffe51987ff0fb533be2878883062a180c1968cd5845a158a0ecc1d90e45220e0118deb062a1824196484d98d209642c94849863e0c623f2c3f508d211e43078c0f0aca213a3efc3a3073a0e4459747d7898a250238ac34507d20f4414e829f015a0b6c6ff8c688dff0d9c3eb8a3307ea0f4404e8c0e8987112c261458d8afe14b21f0c5090402149a0c2c3e10b1a061226cc1691c5613622c6c06506ce10a4225846d01e611a423c8e030962053c30c858d030239422c6cbd9118910a628185790a4906161f0818500ca380c6b983ab0dfe01947018e3107561c542c6418580ca112c71884b10c320f840a78d730a2a0eac3f28a33030a0f2c66a840d08321f7c1ef8067085221323f2c3ab00c610a446287159c660814383406399aa060403180f308da383c1a2840d08322e947128509040a389a377cba30ab9130e234834506d50f86032844b1c060f8426187e487c301941f088830896130e2ca84c308d1165623c8cec87c3112c258814f1c6201841d581c7030203cc235846d08f20f842ca8d1687c31c5443d8bd90dde23220c2c849112e019c1f0818506ae03cc23648a5881a226620c85fa90ff03cc3b146ef8c1237aa0bac6091a521bba032c17500ca22a23edc87f04f11f5e2068b7f07a20d4c72244a1815e02b449a407985b60a82032c61900ca05d45dd83ab09421f6c03c8a3307a210bc3eb47db97760eac3ed83cc894305d44518065114212f41d588a50c2e334418f825909420c720bac61902e921fe2848e3882eb01940ba83ab1ca505d630c8065113205d45dd8a3307a210641e7842f07be0eac43f4bb588522312443c429117905d644c806500f20f3c1a987550aca15fc6dc407980f20194443817500ee081414f4a158456396a44cc06517760eac50a8e2d118613fc2c982591131285645d88b9090e183c68b85650ad216a445e880319f621da4a2c31b111e05ba44cce55063521fe21488bd1c5a2312421c5650d2d1f7e44c842907be226a3eec475133903d61928d2e80f70b842fd406580ca01ec07a87df10fe210c3ee487f875603d43ef88a90fba229438d885f84b233423efc6190fbd1f8e67785268fbf1f8c07a88a3038e122c44484e30c1e12fc439856f0fbd1f8e30c83ab01ea1f8a425c48b10bd1f8e45488a51146071c68b848b0b2b16a4272860f09c6108c2b286110b2a17ea07ac0f510fe186403d806510861f8c243884a908738c41dc81630e3612c43028bbd062e14ac16183e904f2065442180191aed212e307856f0fce212c3ec487f8c3221fa467c609060521fe07a807b128a21fc42588c7090e2f64467494581ea0eac214807b128a231443c884b8a0638cc304884a928b121c0e3860f09c6159425f88750fbf2e8c45988010a0618243ef484b977a12b430340f581ea212c3f48163116a0c5c30c831f183e231a425c0f500ca0ee41d5884b10f613fc2c982590e361f62425c4fb1095213e06685fa909738c43f2871502c61c6c18b82c3064a34d4421c073032a2ed40cb40f580ca01ec07a88cb0673122467640f581ea186419c471385be0b640584339875621ec6688d1704b20c6c0a7833910f2121c0e3861109c50ce6421833910f11bc65e282fe89f715d46be40f58c3238c41dc83bd00c20eac27d8cd11a2e096418d814f095a096418a8323063e223c158861907a603d419c87130b62231430486ef9bd2181a261c3570aea35ea19cc1c719aa0a1419c40f5863e1bc437788491a6a) (ReplayFast.packedGroup 6 0x20de25e8315063e185a3edc4bd097e24fa3dec4bd10c51cf625e84bf0f791c7e0b18a5d19e11bfe60f89228d5f03440cc46a989fe163a25dc41909820f42252c04318ed0f76660838086e7109c1ee42eb86e60bac22ec1631179111e056843a85d71bfc25d82eb0c36117422386a90afe20aa223c45d05d6186c37f84470d5e15fc41b4447888e122439e445d894a0bac37f84bb08ba1aa638f8bd10d511296175861b0dfe129429486af0afe20ea252c6ff05d6186c252848511121abe38f8bd10d5d1c7e476815f1bd63354292852706c62dea294c447090e1cf2252c485094a17cc38f8dd907560d5c1f644a5918223b2175c4bb05d614a4496892912220eb43ed814f094a2482294c2eb0dfe210c294891b09123822421cbd10f8d14a642184bb0dfe0bac294814f11962f443d548cb875a305a175c2eb08bb159422e42eb89761bfc17588cb17a21ec2465c4bd091622ee45d84e285d71bfc1758485104e245c23e893c904f111c39ec8a908b50bae46584bb0dfe34046f5848505d61cf466a85270c0e183c472820d0c1215bc41342eb8976232c680835908fa0bac6b288f685d71bfc1758bd10f91232e25d85291183053c18548bd977a0bb2454c0f305dd14a6460852891430c6c6868316879b06d41e6489785a21782294cbbd1afa3634294437386e612ec37f81630fb5224620b83ca8fb71f6c18d480385d622f4401860904560bfc18f88ad0c2d1bfe1b984bb0dfe227444888771c1221c2448c3730976225c25d88a11122232c4544897913a225c70788a2912b121470446ff897622741b98d2b1c2e22541858dd9029e0d5c46086fe912b22541ac8bd908b235e445e4e17912e383e45c8e0986b23762695c4bb1122228445184bd1a551f6e6be802704de0da43ed4daf8326065c065807c9b1b009c1b44d79888635962818d26905f15bc4174cd58a12141c66a491786b2245a68cc509040214aa476c8c1177a149a460c5091af9227624584891145223624488ec910710441dc83ec86e712ec6f1837302c634621b9c373099612ec446848f0c36220c44e84cb0976186c032888d091e1bf46b288c0913b01941b18deb113a0c6c0af8189021e35e401e803f0295220e25d848f1106363401e803f012e0294717814903bd363630d84bb111a123c1b18daf1181220e446836306e627e444e84cb0976186c032848f111e0c6c4418e091b1a35e2441c4bb06c627e444e831b02be115418a8323111e132c0328e2f033235e466a888307d631bc1be868886e712ec4468de3091e0d8c30d84cb00ca15e42f985e70afe0df41f8837318e222b4706c97d168e0e3c5ab489d9c7622726f1c48b0912378a44ec89d19a9378e2418920918333ac26584bb0c360194446836319aa008c2848455021e181c4608b730c161f8c71d815b03d60c54441866b015e36e61bc855c9acb0d8c6d78b9d118235946dc8cd49acb017404f80a11ac936e607b8363003e38ec3f18db90636378c68e814a91830d8c2bc85f30c160fc4460805b19a936be4fc8cd50046142422a86070c1638cc5de82011a3a36ba704c18b03be10d41f84dff87e201cc0584d8d807e00f40a44d7986c636345ce8deb06c633544608db901ee35e43f18e3b1bc60c5417c814a9bd7017400f8d7c9bc70d8c5de805d031a33541f88201170936e60e58bfd03a206241f88317063610bc6974d798be615fc28f83f10c0e31c45fe818d1af2052a6c6c36313f23354011850908aa181c2848d8d0a4e38ec100831505f236be0a48145009d36362f9857f07e231c40a68149031635e617c8316911b132c446861a96f304ac17e488d897601941f983ed00b617e42f985250a5a1424283821119aa00f402082548977345c44684bb0896380c0b184b5082e24e225dc88d06ce2de424584bb029e34666be831b111238ea25dc48b115a34ac44a8893089212ea5bcc8b9115e225c4638449098a2de2446cbb51119297652e84b49a2f042417748ad897e12f44564cef9bc6181a44ec0a704f112ee44e84bb11292dce6308317036a064a25dc4bb16e6224a406c5771019234e2bb88d2911b186c214888d092a11a42378605089a0424292837d0aca179c22e8372911b0414237846d08f218144464373899622e445788c506e6231a18cc05d00be0c62675c095013e077c6ac4cd58052057c6be4c6989061efa0a2c1d1033203240a24c618326065c06581de97ef31841f94bb58896058c25a8e0314bb105c4adc7e509a524e61b388cd868a0f2a465c3ad0e3d2306284860691770ccc30b42eb8a0216c41758614910f182411585030af6156a43fc5090a06298242fc413087d213611688498abe156c3f4c41d06f11f960e183168e3f12f4675849d029e17f42c9861704b2212238ac197032638241dc8a5c8e0f0d4c29246ff977a14aa37dc4251a3113661a283ce894715dc2ba895a830706240b740fb8aca1492031c61901f6018c25141818c16181a031c61909b2019422584b1029e380c07d87e9118e018c37d847910fe0602031c0fb00ca380c3f481c7089612c40a78e3100c6060a26cc6ff01f601942258e0309620ee41de8e3100c2136446387ff11951366225871f06ce1364214846907ea11e4607809b019a174c44485fa8dff019407d8e0317ba11e421188c71c3a1fa2378c4bd12710f36027814a83b3)))) (q (q (ReplayFast.packedGroup 6 0x14ac135805f061e0a4c121886306ca2db45d2861b01fe361c27a846a90c72f045ef8863119623b409582fd0c1e23f6241879e9197378c307478f82060bca187c59105d6099c1aa85050416149c2bd85d1083e104c05485650a5609ac02f825911962d9c17688fd06ca2db45d2861b01fe181c23582fb091a03c40a7830f0f1d23f617684a10c1e378c476879189061e42465c5270aca027447e88ca91af0c8446b48fd894223b430d48f7890e2352476c1d309f1232e5fc824e918722b444747c786620ccc54c47bf92421314494473d8e7a1f1c26287be911f223c19883371545223e57c833315350d561aa888f0ff222fe081877086ab1644133859b06aa141429388c30a5609ac02f88cb117d239630a83210f1d232e00b858517822db46b248c380ee0a8461f83f0917f14141aa852b0a4e164402f826704d6161429f854305d61ff4455cb9b0051223e28283550a4e164402f82670b0a150c2e282eb111e01c4455861b0ffa02c46708193037606e417e488f84ce017c15082e9012e223a455c35511470bcc3fc43558b2209ac13382eb041e0a541aa87f91156174411980ad19d20bf407288a2916f03a430348ab8c1218b2451c19701d60bf2447c19919c2186a431c19509ea186a423c09d015a077a3c4c04f03a20142335c1d11c3d18b66b280ef01da03a41808cbb03210d562c882eb041e09ac133805f06aa19ac3c480290c5a3692422c197027a043a413c1b7032504f60ca813d032d1e262c882eb0a0a099c1aa866b0a4a083c3c4855317351e261a1855f0c5b18243fc406f876218b4037466b841e150c29f87f908870bfc610832a86ab164414a82eb041e166c13582670b5214142e8809d015a104c20f8ba5083a0d54292834706ca013c257844303c10d56056820f0a460d542268451088619aa340c1df032119ae40288ad0c25110e5ef84431b0d164617585050b4a018420c866b0a4a149c1a2820b041e08142c885bb0b7e08cc34083c90bde0a743c48071005202c40b0845309622e7c0e08cee8f131ff43fc46818bde35ba2c8c5910c3519ae28285a5083219ac14d85eb0d0119ae2c885230cd610a430d466b8a0a169420c866b0bce174238dc2fd0ff119ae2c885bf0c3519a60f486688bc70c841884449884a11222c8c5050b4a106403082eb0c321a0410582050e3619ac2f18525068a0f242c886090b8e36943c445918c3214941a284190792164403085d1014e00a40b084b109d21c8c3aa45e38a0a169420c86190d020bac105871b0b5215942f147fd807e02943d7c32b05f9178e105820f16d61ebc2f184270ff91ebe19886148f133384014878902c201c40ca47898162057426480290e3f114c25845e38bc62daa38dc0771ade0f0415f82e9013207546c34681853e149c14d8071057e2abc5c5466b8416083c3fc45918832018430184530052029c6d285d085d709b438d82ea88930d642428b3685d70bac282826d0b4a01842d080771ade0efc14f82bf0bde082c10282e9012e035c014815f03290bae282826d0b42169420c83c9068a0d4429585250416083c17587f8885b0c6c18a815b0cd50bae00d826d111e34a418a832318fe34d42f58071053903d6032861919da03d41758d17104d0bae67680f51a2e0bac241884685d71a04137c483116d03d667684790b2203d4137844919da09bc175884508fe211a175c2eb08fe1a0445b42eb8d0222aa137cbd10f5e1e2207ac06502c609bc5e4831b1afa0c5c216801901e909be0b1831b1afa1c7c13782ea8f6713e43d983f08b23019430c85908f6728f41db8ba08b2333b43d98d170b21209e24188b48b23019423c85910f191ece3d98ced0f73122443947b397a21e1c6768bd10f5f1ebc24487b88f5f122434087ba8f17120c24487ae8f131e2423f878a8f63122424189248e3f01943f281cd09f11c5666c83148b2304140e985911a3a064a37fc1630969112645f8449116916460828146898f026c04c832c88bb0d0c1be445b98fa0bb2221c591032d10ce04e84d485d737ac03281631afa2f2400c80b10772131c70541fb886610b4058406580ca0bac0fd8443176a253c22489408887110c03282eb03f61224495444380ca0bac0fd88c31a2e01940fd82eb118601940fd82eb1256110c413894e88931314224444385d601940fd845d118507ee03282eb03f6218c24088b083f7345c03282eb03f6110c37888ba8887058c6be80190f660c5c1928323063e1c7c221831b05d601940fd86ff08b603cc0c98715038a1ec47054863916212fc45d47b380ca0bac43d8d1705d6019443d82eb00ca11743d941fb83f6120449147b391de14a447e449f8a1a37a2224c449150a0c7c5a7849e80cb01943d988bd19d91ece68b87b300ca0ce445147b399da01945e888630f6522f624188ae906f0d84236480386d6009c10946818b5a1a02032c48b00ca076625e88ba80cb01940ec8837100622fa41bc1d902c60c6c12c8317063e185c25c8b391b063342032c1d9106e076443b816311421f9425980650c3520de5da88768f6312e42714477870e11da0eccd170672117445e848b0c1e2f442b482ed0f621edc5de88370c120c4c0ec48c1865a0b2c163855c8d0315c4460462d8d0218b2460ca050bc20a0c35448bd97a21e72444c2590515218e23f87be908703cc41dc1f905e1) (q (ReplayFast.packedGroup 6 0x216601380af0b860de41ef47fb80f6140c2bc8e3300b6083c10287fb06ca1c6c6d2860304c51fee03d85791c660a5c0388077040a032c2e0843b18e20da428fc3430d11118603d85791c66123c1b3846708c2316c03e8099013a03342fd85bb127236bc28f87f785de084228fc02317be24b46714461891e118403d85031c66083c131cd270ff1032e2bc85fb087602bc207855d1b8208c203dc6190196098c1408c5b00b6147c03d8521040e1fec68187f71536283c42c805b019a0b8403e80a706c6246c01448598502316c63885fb0caa01f41b18857996e1a223fdcc5b00b60d9c1b2810900fa36bc04b809d019a00a42fd81610caa0f2442b47f78a3e125c08182ef0a3d01ee29387f70a0a025c05380a90ba601ea28fc0cb04c60a0462d851f06ce01f406685fb0b5218d642c87fa8a3f032c131828118b631c428f80cd00fa0b841b180af070207820aac58b02a9147e13182810196340c3d78c5b0bf6195403e8363196e228a065c5f50a460bb430c82630502032c68183e900fa027431a844b050201f404e80990a3d2a6e13e88c3906a33e2065c2630502133c1b3807d01320274065891709a6338c461880494bb122c6344a3d8aca232a4a0c30301da181a48bc09b01320caa3fac3211aa1133e2b2889d0c1d098e1318c5b099e033403e82e106ce0d8c05787f50c32245a48fcb7b123703f417749178702228e63881e08feb17d4267c4cf04c6316c2fd85a90fea2166190861490af14142d28e3b106b16942df82768fef149c283850905e21ef607e80288f5f14142d28c330a4d133e13184cf1a060fa403e8099013a18d430c844b0a3f159426984b1031a128423544cf8a460bb426787af0a46147c13187bd0eb60d8c30c880518b631c43fb837d091e378c4518e0c8fef12e42478de317aa184c41a8321164a1fdc57347fd8082029c3fe47bd84c631c403e809b01320274065832b0c32201442b84d310b21d8c3de485980fa02642338461092a36bc48b84af17bd215e4028369068e134c25787bd8f7a223a41ac8570b622162267c7af0a46147c1318c71178a09ec04d80ab015e01f426783eb0eb6186417687f9100a247c30184d3091e378c25787bd1c191ebe2f38cf884c7098c14a8523052e14843d78d030b22229449c45918b2216823d7c263052e148c14a8205041e01c403b8c7100b6283c30c87f9106a0d9448d81050f5e17ec6e88029122e048c5b680f08f5f23943d7491b892a1a7438d47af9236174c0568ba502461eba48dc0a70596246c014492d8996112c413483586ae0da4680848f1bc60d0c413892d0bf610ec05780ad065624fc41a847d105d24fe5b08b2b0c222d72496c689082610ea495c4970d1124a6208843a924b174c2fd48358ade20d2472c2c90465209e26584b502ba134c20f84110bf518de01c863684c701dc02d882704c6340c1a28939079e02a405780ad082e112c66b832b096218640c581610052142429385f5100a223c451c4bf1001098e30c88a304c623941b2805b092a2494084869d0e361424713492588d618147134763889612d40c68762902f38ec40b85fa91cb228c1b282630536355417687f9100a122c48f837d092a180c235818d096a132c456879511ca2d1c29b8ad4923f0c0c49482fe9147098c413807706d2141c29385f50c32125c03b8369068e0d0c0138c71053609fc2f980ab015e378c2698e0d095e1cf23dfc91f0f7d205e654827e84c7098c14d82d7102e04142fa85270c02142411988a2922300a449089110841228e22188a2924300a405881cb02b2064a488c4cb02c212d240bc263053601dc1b485071c4d098e4138077102e098c057827f004e38ec1b481050be60bc41be8421097236b43fd4263904e1b9c0388c7100b62484082826308d61234490810500b631c403888270dce098c2358d55122212bc03888a3124a064c0a18917024a2f7a494c2c3037e0caa492c1371aee0bf2488c4cb1222134a131c10516da118413180b103960532490c82700ee01c46388369004e0d0c1a3827f0156186421d892109a612ba490c4d10f1e123c6f18e0d115a2012413c8170a0a33e42d08d750c32340c1a28d5504d6209c05480ad174a1c8c67484951ae21fe448dc12305f9245e0c580eb0285209e681807118e2016c31a8827122e335c34e4917814a00fc68186350896041426984b11b92050a413c44b01621c8c0ae8467104e12c2488c15d0396064a40bc81711da17bc14d48ed858a09fc2f38e3a902f14142f3852689eb056407b81cb03210d5630a83550c250c3e40b84bd103101be18785bb0b2209ac13382eb0a0a01bc2f385ed0a4a149c1b2820b041e0a5465b823306ca017c27a871b007a1a2238dcb6d005203fc23544f588ce06640cb81b10f2e2f7c075871a80df0c3c30c85bd0b7616442cd826b04ce0bac2828589050213d429285270416083c14a8233091e22741b48343067634f42ea817700de23662b7880890c706640cb81cb17bd01be56b89f116262d245a98039054e014c05c840100de0f5c5ac843b013203646748ac70ce2068459544f58bce0c3a1aac32111b612f446c430f8b22166c133850506aa082c29585270af61744209841f09ea0c3c257845108960da227ac07707e10c3e2c882eb04ce0d54282820b0a4e15ec2e880ad19d2107c20980a90aca) (ReplayFast.packedGroup 6 0x180422148578b76170c13f484d8bf20fc2423c1b117bd203e0cc819501ce043a402c847188624923fdc42f18891fd631a80288ef710ec2fd47778052057c18b4449853e0a8429582d70a12141413f406f80de33e2131c263089210a471985790a060d9468b87f904221824426444984c6345c22444e1884a12fc2704449889218644024449891631fa131c07b08921ddc30c84290fea0d8c3bd806504c6246a3fac4490eee186428185790eaa215c0328bd10ee61df41908c1f0ef11dee2bc85bb10ae273c02086ee8eef38cc21485030af21fe453682110c1208b41b18848889301ec44e861908921ddc0328cb3101d1dde224807b113a18643bd8bd10ff6098c3b84449913a1864224806517a21e043c187f50ee5112603d889d0c3214143bd83e70eaa17cc5e882ed092e1dd43be87770a4611223bdcbd10ee21df43bb8ca90a521dea659c2630a0e0d8c72442638ffa0bb41038bd104c630d404a809f03bd32a617780fd02c60c5c0ca831b064a36244238d5509a60c0c3018cf0913b31fc30c889c98ff23643074c358332065407e8c34939f38cc6518c33139e2dea145c25b051531de0828d6c98d30d94226846c946716ec2d0480994660f3a0c7c29304be063c0f68808987f12d461ac05d005130ce2828e330af216ec14985a1185f2ddc37743e785260f9a615c05d00be0c6a610c6550bf5305e22884ae959b2f7c0ca4acb80c2362a4e7c15f01fa065a4e3c89914662244452cd01095e229459c489994660f3c1e8842f11310a261448ae313b60a1c5664289938e0a0c14489ce938f271c1428aca90a30c844284b25964a2d42186c32106192b463088ad096ab323c2594b2596aa18445924bc98206077a5dac09501420b825b0c50716a70d8c2924b4f80c21f8c0b081948e3f058438f4b3994660f2a496c0af12592be615c82bf0b412b9e28285f50bde1d5467c4a6d885229b471944478132111a56bc1b9025520be244882e953702ac6174a6d97c60da2496c09d05c102ee01980ba91972ca45368ad5151630ac57748a3804608421f3ccf90a0a20d401383e6901302bc13b425f8a0a16842d285bd031f28cc1e4418d8b16097a065c351079101ee0c78d17031e01ec214805b01962a6c404861900e21fe40c6852b125a181430085070a12355413288cb1145063602d8c35040a0c6c18a818d064611b46a686031b4e2db2557c30305fe06fc0954aa38a0a164251ec1430929063e03d818f0c3228f454d488d8916223254dc6190a4a2a6c282806495370bac03880770c3210a402d85250a5a141c2848295052e0c6c0af8762925b17d414d48098c322024032418f8c32063a219c0990865063e06582ed00b6063c131891b97a21dc2131c2ef0ffa098a065c07b01962026282852b0a4a30d440448c3858e08ca45fc2cb0ba5213e579861115dd1ebe23a8c468527141467c85a503da20d20c7c29300f610a401380250a0e14ac2928211031e17cc2f387af109e01f404d8099122e08cc45f880f901e20743fa881e917f2f445bc484f877a0fb23d7c3c719f1063e149807b0a0e14ac2928429109e378c0c743b78912204a0c7c0270422063c18f8bd10c2a1e042d88782831f009c01288c3076e084445f8bd105de125c0c785f50e7a1eba45fc8bf09a10ede21783b707d922fe05581c1037a06dc119819305fa22fa461c21100fa026c04c891704662f7c6d7810316f21dc2427c027052601ec28385250ff601f404d82771013179c2d047fb8a0e009c1df88c28f5f2b14594833516210a4e30c874b05261414065c07b0852032a3b1cba5005210ec05389248d3b0e1c4ba463588a6058421684cf912212d2216c4af09620f2c0b08ba4852701ec295820f099e1492065c635101616c4404407b80f618643b18367052615e4065806518b601f42dd884e819715e4719861900e2081414a82970196170c2e0831b062a10b40ad8d350c123692149c76306ca0d9c03d861900b60a4c032807d0a0a025c04c809d0d3a0f242d287af04ea042466b8b7b16da1fec38d469d82c6112c26984b085271d8c149820f19ad0a4e03d82eb00e21d8c1b283670c32016c34e8293040a0a5414b891b0bf6374421d8b6d1195246e18d8315085a057c1918ba50ba50a4e34e807b05d601c43b1836506ce186402d85270c0a180428488cb08760a4c14d831b062a0b5c0ad8cb3065a08cc18142938526099449248cb81522e9442cc71b01fe1fea34ec07b0ec60d94638805b0aca148c2fa829b04d2128438d803f0d3a04140a447fb82be03c40c9813716e51d8e03d86191a061d8c71987fb052a019442bc5bb19f11fee2bc8e331a061864507806500ee01c4102829706d234040658d2908591d8e681807b0c3231c43b1806518b633e43fd85e717a2125c42b8c5b18e2147a3fdc07b0c321d8c0328d030f5f33e42f387ae8ec701ec30c8c7100ee0da428387630a4e083c14a848f0636062c0c6814d0edd1d8e2b284618c32232a03dc61900f5098e07e8b7a80f701ec28185791c66016c23087fb18b621641b3836500fa025c04c809d019a1c6c2fd8023040e16ec49c876317be36bc232826290b311843fd8c5b00f615e47198c7100b6216434480430686247a42cc4610ff6316c03d85791c66016c108802703d60da4039885905c217ec2e087f90c12228e17f8cb30605))) (q (q (ReplayFast.packedGroup 6 0x14d41a08154888722b435743c588a6058425a8d03032d0eee30180f083c305240a3823d048e062c0f042cd81ee15fc6818899032e091c075814883c30fc40cc842f0bda0b34335418f803601bc2bf8505031e072e1b38524831f01bc00d815f0afe0f8428285250a4e0a4c68183e50776063c1318061159613d4058866b05be072a0c7c2d90b7e17ea0afc01b00de15fc03285050a4a30ac1b3818f092e1e340af803d0082010c12a85f90d11057e2bf85050a4a0d8c1b383e10eee00a4191832502be2dcc224837d03c233e42de85ed1bfd078668183e5101e2eac344418f80ca006c037857f0a0a1494615836707c2063c01e8041008609542fc81e0831f0d8c3bb802901ee057c18d8197032601cc1f48d770b7a33e200dc06f0afe0f8400d820b05b61c2c719852d0a4e0a8402f86010a0e14140388619197e1d8c00b885911da205a00dc619003505762818448803701bc2bf801b04be0f840ae806504c6063c53987f4831f01bc2bf801b02ba0f8412f818f0a060194131892500521c6c07f84791b5e03ac24a83c5038a110c224c60904562122221c879115a138a1e2c19902860a1e064807c84c71ff437e418f80de15fc00d815d00ca063c3fe83e104be249438d847900ca222c30788ad0ade231212fc50706ca14920c7c06f0afe006c3c681051b96006c037857f0c161bf41f0818f0a421e220c7c01b00de15fc3c6810518d2057440486fd07c2149c302810508d60df4492818f139e095c5cc8198831f0b7c16c880482bb01bc00d857f07c21414292852706ca0574225818f04be0a4c3fe872315960f14233871f02c2134c09380f084bf112c53986ff1c0621641e2891a831f006c037815d14e615fc282852506ca149c1f086fd0f1a1c6c42c8029020a0a4c38f8161078a13ac2698191013201f20aec57f0a0a14941b2852707c2063c12f805f10b200f402080a904aa18cc2f78cf8803701bc2bf8d01003610a471985030af21d5430c836906860a1c25a84af02ba209c269823b0b8215720e8c7c715ee0cdc550401b8c3201bc2bf801b0886098c6f181d084c7271c680844883df0d0c29241d18c6a01bc2bf801b0886273c03282630b22271c1f0827d091e3404413884f0a4a180428381ef01ee2e940e888a50ba61dea427c06506ae2f041b4886303a22294010888f109d229643180ab04522f7c12a813b0329074604c81d11599223e11e813b02660bf43cb8194909f019443180f30ffa05dc42780ad06562f7c0ca8131147602e422f87be817327bc5778b1115162ca4034c0b900d1112641388a4888701bc2bf801b00ca0b7c16c807d0c6a110c3fe8bc106d200844f9810f111e11224f9c06f0afe123c00d806505be0b6431a87fd08860da40108263048e213c447c06f0afe18d416c801b00ca340424787fd08862f041f08acb06d20d0c1318247111e12d42578c630d11223e26585ef0bf21082427c0b10cd604940a546af9a72231231ac06f0afe006c68083e10dfa0a1c35785250a0e213c31a8c3e8d5f0da43058b9a84c714b4293850706d1006e247806f0afe340428283e70a4a1d545e0801b06d233e42d28021068616f42df8ae713e6209c7058b9b04c6043c3578d051886064439e8313111d1abe3448bf918de1aba131c66b04c6052c17d825493e72d9c12a878d04c7012403e843b04c522562f886889117185c30783210ade222a427cb39101218d45d2428790e621e443b889510e100ae03d884f00561844143402b93de00ac4be465b927e2c94568884f0cb60a1e4c089f300570a1c015465b856e18442c589ef0cb628da568c967072a2c82359c48b0d65110e29685250476110a567c2fd0476149c536c6010601244611281f6900b17e42f789108f1324943c445918b22203c04d8804939f01f46828c2083df1ff46d789f903de048c0ac8303060208a4195479b8aa6181a3b7c13f04a9006e00d83688dcf0c843cd4591901e38f440243e78a0a1d541f345798afe140c1158c8505d513760e1832a889302c4612819685d718242af42638cd606540ad80b10397012406e413d80920952037c2630e9601ba03dcacf15a22b4a037c26300f61644037813d06ce112410283f300c20fd472485f90c0a141c282829d08da1b9c26e413d86ce0fd421883f305d6018c5ee8ddf032a04f460d831680df1644131807b00de10a471985790a060d9410287f90ede18240828da5109227e40cc89cf0e3608bc0e5813706560c0242bc85705392276304878996da181a037c59100f61e243fc876f0ffa041430c806f032e066423681cb0896113c5ef406f84c61644492807b06ca22743168789005203fc0cb819902c203ac53680af05ae310c1e4829d0bf601bc62e4a6d8f2e08cc17e492593f2041467547898b22098c03d87f90ede041461581970332057c3c4846f08da04dc301860506020c0c292852b064635323c4c76f020a31a40cc8789113a18b4014803f029211e463f489d8bea38da42ccb6d10b200a2316c509040a149a2c8c26300f61fe444e84291c6615e42818609040a36944928363139e1644536862d053929b650488570ab518b671982050af218246d2842906c6273c16b884d0c5a2b2a2c8c6090a0616441338ca30c5a00a24e7cc2b1aca00a407780e9032d249644e85790ff210a41b48d011a51246e05284d28887) (ReplayFast.packedGroup 6 0x12742b483210e691276190873882170eb40bc81df003a017c08587170d6615a4448871c875b05e40ef801d138e0eb408586b2875b271c0bc8c2b1ad21ac436786c50d8e1b44360825b075a186436585930bfa1272367c69b18561b3c352825b0d711b3e61586a700c2016c02f805d00ce27344d583ad02a21cea359c7110d861c1439083ad136105e634f8d5d0d66077c2b785750d6a357402d801d00ba28cc086849702f21afc4fe86ce82f305e442249fd841a38ca4dfc6eb138e1b924d8c06100b601744df89fd14f605fc4d849fd80c2016c02e89bf13f928ce1b3807a83bf027c04a81df0c321af62bb86bc821f04ac180401594e6005402d8021003a007c0868c35021d05160518144936f15941ca8dcc935f0ba414e475f936e05f453a47338e66096c3af4827935e209a509c0a1013e30ac1954a0180c2017c2d246778c8e19dc644478f84121e3a0b6c4b502da12ba4f9c9cf04d20c524e7c02902d60c5a4e3c05f00c2283a49fc5631746167a494c625008d249628585a084c70b3c13144a786a2129c1e84921916e00a248dc2ff060606fc4a0812a922f12d46f684ae91db09a418d48e5841e36ca466c36708d100ae20f802a91970f0470548a5883e105c66447e5837a1f9244cc1a5033a06a452348918a1628ca447c0e701d212c2218c43107d9222e2dd8cc890ff180c17f4877847a07ac17a82c70461218e162827e90b3103c1bf484f8456094228bc35b0a2d209e4138994908b266c500817b1425209e506817b13f5205e010836a901f06ec1898cc490130e4c1ca8a38900b036c21e47fd813202b421e47fb881a23320b6c1bd02d91fd61ff840913c91f1e29282148f1307c416082308ef70aec174477781d62b5a3b1c241009d1d5e005801117d91a0628186808e4731bc127471b859208da38cc10705e51c2e11682108dff35ac22f46af805203e417746a9888a33f234ec20d07c22e2429382f1069203e401443538c0a12c425a835311211a062bd852689ff0f1c257426389fe098c28c465b807e0c5c07580288c6b09cc13280648b23035401e81c318ad15e602f82c1016107d613d827703ea167a035c06b199a2eb227ac0d509ce24a2271c5050b4111b65ec871888870eac2cf43c587122cea185c5a90c290b660a18107091d098e35481f904b20a6a0f0c6091b5107662aa88e4831f0bbc10a418b8afa07620bbc07707e505860728d8882bf009c69d4155806e2ffa07fc055188d02e616d820904ad01e606c8c1c80df1234235402b857e350a00dc06f17c201bc00d802b00ee082c03c402b8c3201bc00d857f07c2057c015836704be1494302846d01fe01ec131802880f7016c03083f28057057c131802b00de006c0af857f07c201ec29286050c02141c05c812700521c7c44184d303821e345ea8300824f017403084b48173006c03d842900de15fc292850701721414015849717ee31bc6f180f79b2a25bc34e897e8173342465e83ec80f700ac037801b0afe0f841b1807b01721814281852101ee1c7c0b084b51a060ee426981b7169d03de24b8de309960df439e8b5d168e05641c68b8116ad02e6037857f07c2006c015836300f6125c05c84530e3e058425a83e507721e3422484d306fa02645fc8688817301bc2bf801b00560d8c3c684491bc6057c037857f07c2006c01584970a4e03dc0aa836300f61e340bb80b901ca049c63040b986c6125c1be84cb0afe0f8413e85270172245c5fc873d02b32d745a3839512f902e6265878d0afe0bf45678a3b18621a241f5873d017105562bf8c330526340c1f28d090d122fe4068819481ef057c037857f07c2006c015836300f603ac0ac8527003a125c3c6844906fa03dc17e89170f2e0b643f540f7986208a43fd868880f700a4087805d00b6025404f86808057006c037857f00560d9c67d402b82be098c037801b0afe0f8401585250c0a141c07b807b00522e940a2c09f09a6269207bc06f0afe00ac29285070c0a10a41f0818f00362fdc02d802901ee378c0a280f102460df4265848f10f222b459f8b5d070e2d1a0a2c0f700de15fc292850717ee03ac0c5848f028d00ae037801b0afe0f841b181450c0a00ac03d8acb187d01ee07b871f02c203c425a81210772134a015c1450a42140c300801b06c6057c037857f07c2063c13e817702aa007404f80a1014621fc19585d3091e378c0f08301013e028c268806100b601740bb893f00f604cc0158ad080f701ec0bb8191026a196a0f0c09f01461344050805d04fa29dc11c88cb0eae1caa0aac1450a42181400d836302be01bc2bf87e301ee378c0f080f1024605520f0c60101d607840a7887310f20c2c43b42cd82460c0a0f0c303060208a43cb41458036057c037857f07c2063c13e814500b601841f880a3013e01740308b5509a20284195805b003a05dc4228863032a17e40988a3b1bc6028c04f84d101420cac02d805d01721d5c387414580de006c2bf83e106c600a407b83c500de006c2bf83e106c600a407b8527028a123c6f1815502460eec0a4823d0605076616c85c30bf5055643c81d910ed0516037801b0afe0f841b1802901ee149c0af818f04fa0f4c2ea80eb091e378c26582cd028a05240a3823d03160fc42178b7d12420a8c0f08327059611240aa8de3091e110a0aacaef168e2d7c5ae8ad516a2)) (q (ReplayFast.packedGroup 6 0xab431549b1883210344d089990a62267c12287028e6711d439949ab8e6a261a494c9950a8623de1ca899e91bf070c46ec59b096a135246dc62b131521162c4827e9087152468f83808bd714bc29a85d10bd6267a3eec03d01a602c23b2c2f517f6260a0e2c38f07262664273899a808b036c3fd8998800b263c0e2804501ba05340598de1181200144c486dd0a46367c4c581eb047e063a3acc057055e18ea015c75912ba1f744cd802b07262652015c3f706fe00fc3ac87dd029a00ac4cc899b12ba210c4d084050eca265a421c5410752267a015c3fb07f20ff41ff8995132e26744d080611a1200ac363898e8fbb1d644ae83f70fba26641fd89951077321c3fdc39b13251f761fb81250eee265420386b313391dde42c83790c1233023b2c765133a1c0402283f7024604943bb86b302991dde3a287678726266a3b2c4070e011d8615382ad131e31444c6475d88261aca3acc1350eb226643a3899105f21d744ca84090bb20b2c4d0475d99822df23acc3fb07f21d464ca874d9746265a3a3c333130d1d1609b8c388e83066c0cf819d1306261409c80eb02551cfe3888987071a1afa39dc9830e7304e44cd47358e22309a399c12f13051cc635e89868e432e7c3ee471d83d608f411945d9880e17644ce45918e22266208dc11b131616441c9895c8b230e2c4cc8b85048a13461c8899e82370a9c3908a7d1342198c32e8ba90c4a364c268811b023a26144c38003010206ac0d6805d008e26444ce871112ba0b2c2c889988097012c38e89831972263c390898b048a1c96068804e8e430aac20485370442198c3338ba90cfe36ec08d471d826a1c445c0899880971c8402589828d731ae44cc404b81a204d45c0804b13321ae4126898e8e2f1c5c390898303661c72390c4730e091c7606881350eee36044c282bf05960b141648b81131e26444c6898b1332031c0f48bee8e2f107c4ce84710e091c461c7838b12ba1c165cc899a8d731ae4381c38f12b90b5614182d4894f09b40318417094d1c065d18994802300e43208bed0d0e00441da46f5866e263c37a89850df3015460046f5857a1b8c4c683130f2d1b8e02b8dbe8dbb066c0d186b513391b4e1108c010cba000449446d1871a267c1c7895d171e034435846cf87ca1fea0f1c0c30346078a2ecc40107f6265c4cc80610b2109ee2558bba83c7176429982a703c6015c02a8009131a26145d8821d06260b0c140866704f619d42c485b883c70a9c01c8bed0c7e19c40f181e90c3e0a044c685b91a362f1c2c48d7c8d970d2c5be46c7836e106c0218541133e00543638ccf0162266406883a712b91b2661b89828d8f0b2c362c33113211b0e31589828d8308f462f46b98716266c5cc86b0825b06fc09686b912ba04e409a899b130e0e4435fc99f19721af619b898e8d7306fc1c9838f1336266435ac4110d67139c26946b1866e261a353c61113210cf629b833d08120dd234dc611133914e629f853880e301c40cc46998d3225bc1c78b368d330e0c1c489788d0b043417745cb864223722c9c32111bd08de2c98236859f0c8447b82ce8b27172c12b45698aaa3502268c19f08e6047224ec0e102a9048609080f0875b05a418b42cf8642236a147c77d038e1d9a146c4d1028a02c2145c38f070625c212dc399168505763aa836e8217009c1b6401582ba005461586d8802b0574145810b002a0c1c28a80a1013e018402f805d137e096c195832115ca2a0424d86168517042c0ae86d31ad21b520aec10b17c21c0408580210aca05742b7871c821715d408541df821227e2085c01518561cd41908a850ea1005600a8a7303be00545398699002a29cc371810b041a15a200ac10b00b6017c1d6869b002a35a4359829f0db607e402f8d5f1122019e37286dd13861baa00acc2b0d0a005408583ad0d36040c14682cf185612742c9828b00ce0a3a145cc2b0d8a0a2c368459398561d04398828b9a0e0a2a147cd07051d040e08189f8851b30ac030805d0d0a0a3436485930d891a16030805d0df21bd42c9c4b30642358a146c69b075a042c61580a1013e018402e8565093a164c19584b309721a9c033828d0c2e184c19085a90d0a37e42fd428d80b6017c4e589c9066a0a32353cdad0e610a361468843030d164e0858c2b075a1cfc0338593030e03cc399883b051912764e3849c8b2730ac34d805b00be164c39983371391164e4e38592875b0eb434dc6a703bd0eb634d83ad0d311a9e02e806100be12d430285a50d610eb634d810b0ade1b8c3ae820d0d01042e02d801d00ba042c35383ad032a0442358c05d00c212d4302860301460284010856506f2173c2ac856f0aee1d922b4ca731c6615a2353c0150d4e074c0a287108d4f042c00e8111075b29cc388410b82160eb404f80950d4d0eb630c83ac8d4f27e40ee46a58d4a11fc243874c8d4b1d1424087468d3735740a246998aea1d622b4c56f0eb9042e02d805d03221b0c1d689b51362042c390858b0c2a0c7c19083190e050eb62bb872483bf15dc3b0417980b601740c886bf0da627dc4df40158d7a077c6ac80148217017c0854015802a1a7a085c9c711221c5c2b4871c802b077c085801505dd042e0bc83ad0216164c61586990d661a6c35386b50d621ae46ab86a48d67016c02f89b88b2730ac24ec06100be22442d185a90c2a) (ReplayFast.packedGroup 6 0x268432189968ac3000c4c580ab055a0a9c31741d9836626440dd898500aa06d44c380bd038626740df89831a5a1c844cf80031316066c055840708ea373c31b87af1752263c1568629131a30240ec8988836715844c181b30e8d190e1a58de48ac3000c4c582b30336158435c8987017a18aa2b0c64b0c46000c4c58721133e066c05585611bee2fac05f89890c5f26344c781d9852218ba00cc5f1087d000e00181d90c861dcc4c7824100321d744c84751815a026421f4335818602fc063c9870096257200cc1d90c860cd4001819b037e06ec3a889831a5a26540638119134200646984773866e0cc44c381b513211d460cd81bf0376070c4c18d2d190226720ecc0030c4a1d440ec895c8ea3000c390899f048608fc4c78989017e3022390c0ad0742264c1ca8c8713290cd6001822b066a2574390823f133e0e844c983a7072a1f544cc4721866a2574001822b131200b43a8898f0486267c54086250c861c843b94a81808e03041d083951332264c3eacb8713291dce4c886430ebb1d1c35cc1b303621ae23a8c33512ba00b405f80470c4a190c3628721837e06ec35ccad1130519ae02587308ad30dfc4ca43358006076602586b9130d000e00181b3130e061e0df8a7281c7152411940038132013c07180031305038e4c381b5132206dc4ce80e303b20342071c987036a26440d88985015a02ac052809f03e2263418e83090ee619ac0c387d48007257405e8003134207640f58989005a011c31286430ad2264407183350ea115a60cd81bb003234b408c400392ba02f40cd86cb0eba0004001802d02aa262415582b10ad2263c390898c8ebb02f40cd875d000f011c0038bf08ebb00d40cd80bd18921a2c4c282b7037626420ecc0ab0466150c0ec8995133e29dc02586b50e611d464cf8aa1131d1b2e20484050ea1031e06381b50d96261a063c991018e1d723b1ca81130d1d764c8875d130e06dc34d475d9322038c4cf824315011b2e35c81c3133a102c0dd898500aa066c056895d017a1d743d786cb13291d76155875d0ec52a8604c8543195a355414f456981c6267c4ae80ab03d619bc4ca83891326148c0c740e381c626844ae80bd03362a844c4802d1892011c4c28625037a190c4ce811d08ea15a44ca4aa181c626844ae8aa115a70e544ca4ad197f62612566c3351321038e4ae80bd01c626140de869b13212a864c885551aa62a02071c75d1542265420480e295431d740718405132e0d2c056837895030cd44c740e381c6015451dc19b02a91d76056895d01060ac415b82ab131a26444c781bf0376070c4c18d2d133a1c844c4802d008e18943218dcf132a321c1d089928e432f941928d3c8d970154629802f190e264a338c043002a02c469782a3058e0af44c6898b131e07a451d821d0cce19d41d38c951332162c3658996803307c44c681eb1312007c00c875d0aaa19c439089948ebb07c44c681eb1312009c00f8019196e265423a8473133a266c20f8b9f03860abc275875d01b929f615889a1054a263c33882ae94f700541518691132a1ad453bc39512b929d615282b1131e268406d8413189529ce1998990908701043038b9b01da2db422a45d78bae176c3b1c99f0486263a382c24510851bde12286f5871a267a35fc04b0d611af602589870d7a14d435f46bd83ca012c4c380c5033e00f410f86631752047408b86f5066e11d469682b5131e267402e89a101a62e7a277c04b130e067c35e898b0bd6198c5d4811d022e11d42778d2c8bd707946cb8a7d043e268415182a7082617ac4c746bd8096261c5c286b984821af235ac0d30ec5176631d8007022d13be4ce81bd0d690a0e0258746823711cc08d414189de134a068c6111341031e12085d88097012c4cf80c71732266c1d183911332379c4ca40c78096267c4c98b99073a266a025c0c7132a012c0a040c781a2031c4c58245009d031e063814193221bdc392404b809626840a0898b0e4a09344c7828308261ae20a0c0d1009e09144cf8705132a1c444cc81410722266a382c03d01a206d400a82c70162103c4cc83a30e09291e648811c818f031c141471787420e041a189928def09342ecc331131d0a0e0688b8f131200f40da8d77131a1c94126898f05320a0c52389950096268416585d901621c5c37b4a47807a03446bb898d171e2624392824d131e0ab40f281b50436197c60a8d21148e26842c5874c818f031c4c582451a3d031e20a840f08360fdc01e80d1036a291c4d080c7026b32e44c740c7856a03445c7899700b226744cc80c7131207940688bf9026a260c10d86231b21291e1658de5083a00840584a3b802a14d4299899518f2268251bc30902ad1b460d58037001218ec08f8661001a0872004c007001236aa16ac5db018e0a8c16382c313162634368898918262ebc16a49fd85460aec4c581e913f308743248d9293ef0e944ae49c3833e06844dac98305ea2642338c0570aaa265401d8543133e02cc04e809901360254346895d01aa03443ee8999130e263c1fd85dd054a0a0c338874112530e2c4cd468d8aaa24a20f3c1e70d190abe06d8999137e02cc069895d01ae261c4da898b00ae027404d89cd132a270c11c8be7055e26441eec2f707b92736069895d01b6272e1c789989387009c04e8380937f0fe41fd89b9932e34244ca49b5833e))))) (q (q (q (ReplayFast.packedGroup 6 0x17140588543133e031c4ca838d0237266406a8a7681070ca44d080c7132a022c00980df003a000c041852f0a8617140f2899f01da114c4c184d5133a19ec4cb859b131a0e3431b899881070ca44d080c7132a022c2c480130122020c1518025002e0074011823309ea263c15282a9131a26442cc859b05ea0bdc303899713062db40778341130a16cc4ae8245047a262466e8765023619144cd868309de0db41d88d33133116ce624802d1312353447b44f5800616ca194c0c7132a022c00982a3004616a4155898f065233241198241048623dc4ae4329856e26441518003065a022c158898d0b3a0aac4c782b7132216a406389950026020c151802305ea0bdc303898308a603bc4c283290ab213d465c895c89eb0e244c98b7f13950ca61198d53048226244ae802d1891045e0a1878c818f031c4cb84150cb1031e009808d0106037c19484f513220bd406389830bae268415882ab131a263c69e89890d6a25740168c55022d175e01285d689eb004c01282b70cc5031e18383290026023406f82f5130613d44ae81170c8a193c063841d083626844ce82b1191226341898984818f004c012801d018e26842aa838089eb009427a8b7d133113d6194801305ee13d2331c9a10baf155465b44f589ea004a194c3ab0116004c1518023047234c4664408b80260a8c011800301162684155898f065208c42d9c2430482267c4ae8a7b094f0e9c4cc43298026022c4d082b1131a282415b89910626261418380df00060bd44c180f108a6129c4ca8329177626744cb8c890ca230145fd44a7804a004c04589a10562263450482b713220c4c17a80f108a6260c155898f178a0a4417882a30b66265c1e884a71742027420682e9133a266411585d7136211d44a645b3803a005c009808b13420ac44c68a09056e264418982f501e2114c0118b6d13062614155898f0546037c00183ab0b66267462c83f113320e0c5e089928b67126c23a867b0b6624f2045c08b0826107432bc9990b9b265413cc38f0cc5022e00982a3002e007401180030162022c13f898d054a263c3ee895d0d1a173416f823281170a8c009808b0ba607962a6879a8117009418380130546037c00180ed08a603bc4c183d1130a265c2e9852f0aaa265433b808989aa2672009c2a3002e0074011800313160ad415382ad1342263c4c68013011209e462685ce8113262c156898d05662644044831300260ad44d080030116267446f845309a9022e4c582ad131a0ad44d0859b132e1624159899101120c4c4c283070122037c012849b1912195c34383b506821fa44ca40899316000c1598991055a33a44c6401393160acc4c882a300060cac15a89a10832265c20e89950682107c4ce80170c862664156898d054e263c15989910122022c04480df060e0c4c4c2849b1912194432b8687076a16246db898903ca004c01686638e7e2572321c2b51342000c20987608c6f29d4156898a8c5f009c1be4629856a11d429b89f88bd7090c2ecc3a7133d15a619980d7130d15861c7899489eb0e6c4c98b9b071e0e9c4ca899f0a920df2268c03903d2015c0608bef17d626143308d490eb226740d081ab130e260c075874506ff0e944cd4283883a000c15f87dd002a1a4c4cf400f931607944ca8d970cc6199c3308623175219fc0078283133a11c423a873a8507262c4ca81e51b2e198c5d4866108120ad401c804b130e04d44cc80c1043e266c09c87410bb2260a10fc38b1329003e20482b50a6e00e4025898706ea002c007821f133a04d44cc80c1071618fc3a0899a843f012c4c381a31b9e18ec4c180b3018604e4027898f1336093426841b7857e30720d9c1371831063612682410ab9061e158818c826b104400181350d66266a09ac0ff132a134408ac6bf026903fe07f899f0d2619aa07fcc8d0686264c07f8399133103fe646834d004a000c07f8983192634a409740ff991a0d0c1a580ff01aa2fe40258115028d03fe1f984f4818f000c15182ab0fba263a062c6231825000e063895d0096261c001899d038629ca001c0c712ba012c4c38003030e260a001c1b313320ff407f8995015a000c0dd899105060312001c0031316031c4ae81b7054e263c5c8898903ca261407f8995015a2fec3258623043e0a0e297837e836f261402a8d2d036626641fe80c11475031e0d9899901fe2654056883a818b000c4c581b313320304062819b1859031607f8995015a01644cb834b06f1030606080c5018d03fe0d989990e0603fc4c18099036e04e45fc41b7836624a44cc40ff836626641fd80031316066c0db8987018a03fc23a899d038606f44c889851a5a0acc02a815481ff06cc4cc81b7130e03141fd8283132206ec4c280ff0006262c153898f050626440d9899907f60e3c4ae800313162e4435e8988850706cc0ecc999071e0a0a0dbc1b313320fec001898b009606c40db81b512ba26144ce8991018211d45f941b38ac207644c781b312ba000c4c580ad172226240f2821f0bd614bc2b445618366257402589870cc62ea42b0898317f626140dd8a728ac306fc4c881b305070a0c4ae41d983661afc4ae41b3836626440df81bb130626140ec8ba917f50766390899f036626440e1899d037606d44c380bd03b22654317898500aa000c4c58039033618a460489890ac2024a317c40b0806) (q (ReplayFast.packedGroup 6 0x263c15e89910572263418482bb131607a401d80af0026037c0128c150c9e09840ab85890b16020e24c83d1132d01e6008807913160b1c3624079804a063401c833500760044075898500aa004c31f862300f2264401d80eb130a015400880af004a0de40ec407985862fac4c6403b802202bc04d80eb130a03b40128017003a023c0d4819d034e26744c38991173e012c4d0895d007626541c78395038a266421f85f3133d00ee0018671174e267a008c02500f200441bc8994802300444d0801d002e000c03c80b1016600ec4c580eb130a0154009853708121cd44c3819d1801004600e8017000601e405880b30022264401d898b007203ac4c2805501da004c01280830b12024c4cb812d036610dc3038599131a07a45f5865f0cc23054341863b04c2054c06141b3800600444c882f9065904b600180eb01da00444c880830126265c297854b025a2652049c5970b36024c3034083803a005c0018079016200444c880ed004a22fc2e7852f0a9614e44ca899f025a265c1e58435010504b600e8017000601e405880b30076262c07589850026100437c819d1355030e2c4850b0b65024e17c832e80f300ec4c5809300f226341fb803901d6261402a80130186265420d899d035218fc3118bea8187030c063c2791331030e0498079131a0fdc04e8011132200ec4c580eb130a004c00e840f18da10444ca89a1133a14dc0d486e2812700ec07580ed0006030417d8999081e10442068995096e024c4ae80bd130e06cc3b34093930a03044cc840d132e10444ce849b081e268402589870186263c0498cb90ab9024e02589870186263c4c580c11332103c4ca85371072091c3e4800f131101e6075898500f206a40ce899d130e106c2088591132901e603c8415081a26544cc809d071e0e2c4ae873917f101e6075898500aa004c1fb803b131600e404986530c821a1c03c809d0022264406f8023132e031c13f83071912267420d8411132a26641c7895d025a048c5fc40c7932e26841fb8055002600e432086870c7e187c2c48cf9018e126c4ce841b082226544cc8537068216e421383b0818f0fdc01283b507660cfc1e9836b132501e61fb80df0046107420f8419132a26744cb849b19120d0419440118076262c01c80eb130a015400980df00460c7c0d3807905f60c74329801107ee107420f84190c8226544ce89970d0e126c64483410612031c1da4011863a194c03c82fb01d626140d3831f0076262c02a80ed0026008c00184f50a5e152c4ca85b5131a366c2ab85890b3626744cb8407093600422dac1a70026037c01281e906121b8c60981570802197c24c8997182a0f442c482608aaf23746cd44f5803a005c00180b1063a194c03c82fb01d626140d3831f0076262c06f8025004610dc2ab85b5132e13d46cd8ba1131a126451b45b5804a01e42ab8cb7132a0bec075898500aa004c0d3803b131600e400e8017000602c421b86410d0e0d042e980030b120ed424c84d48aaf01e417d80eb130a015400981a70076262c01c802501da007400b8003016210dc3208687063a194c18f80df004626742ab899709363224184898d1b3616242d9c3b5068213ba2abc98509ea12c41e844f5807216242cd8669131910de21b899d080e13be65b8994886f000c65b899507f626642e8843709a50c7603c82fb01d626140d3803b131600e402a80ed0026024c18e83fb07f226544cb854b1a110c7601280ed00f203ac4c281a700aa004c01d898b00720bec049801d002e000c1fb80b1063a26744cc8c2718b21d8a18ec407132a152c65b42fb802e007400180b3018202c4209899880f3005c00e8003134201e405980c105f602c2063c5891b36263203cc9a100f21a6c01d898b01d6261402a81a7018e009465a81d9932a14dc61640c7881210144dc4079934200ec4c5803901d6009429780c70c1201e40c689a1130a069c02a80130126194c308899d114a069c06f800309aa1264190815680f303ac4c2831f0076262c00980231b3601e44c640c7934203ac4c281a7063e00ec4c5803900aa03b400980df004a008c303850b1b3626340f48309018e09842c5899703b2024c329815709322e8434d41d9804a06361ff840913322df44ca40c780aa004c06f866d182a194c31c81570812101424c89951776265a03cc1a7063e00e402a82590612304c18e88e10cc216d431d403b800600ec09182f5132201e411583310666263c655898680f3031c4ca803b05ea26440ec803b05ea26440638995004608cc0c689a1002e007400180790e8d063600b801d000606344cc82fb01620dc661380db0e610bee4cc84110d35063637b8702818f00ec17a899101da0bec30380250a9e32dc1c089a108361a6a01dc0ed004608e401d8995017f153c2ab8606807703b4011823903ca08c407589850026031c0c6895d017e00ec0d4899d0822272a05fc0bf131e090c47b4329876a0c1c422403b83ca06344ae89a1081200ec02a8328831b0dc4025818d0e61031e0118231002e007400180b1018e257437b80d51331031e00e8017000602c405980ed004608e40f289a1081200ec11880eb130a015400980c706531a2c1ca802d133e08fc4c440c7803a005c00180b1033a261c1c78c2681170354041c38d1331004e00e82a3002e000c04583291342008c00980830472) (ReplayFast.packedGroup 6 0x2572004c03b130a00444c1801301be005c00e800300122674068808100aa2684063841f0162002c4cc8c2718c6261c4d9898e80170204004899d00aa2684063800b01a200444c1801301be020c4c3819f023d020e04987111329015604989950106262c29b8009133a020400580d10022260c0098017003a01540cf811b130d020606880831316024c4ca80111306004c044808101da268429b86d113220af4161898f131a0b5460989990cce19fc6a5833d132e2dfc4c9408181a2020c4c58093132a00444c180df01020cd44c782bf057204644d0898d0c9614dc06240ed81a200444c1801301be0b2c1628991131a06ac310408981a200244ce803b130a00444c1801301be12ac4cb8059011203b44d082cb132206ac08f40ed811200ec4c28009133a12ac4cb849901a2020c4c58093132a00444c180130a6e1b4434a89910b160b0c4c6408981a200244ce80111306037c0408335131e0afc15c811913422634322868301110346041898b0012267404989950022260c0018473133603440608335001626644c780af09ce0afc15c84cd1342263429b8c1314f20222068c093132a00444c18473133600244ce8017003a03440cf898701da046e667859081db02bc27540d181a200444c1801301be0554004899d0076261400b801d000601644cb8417095610cc05840d18012267401d8985000602bc0688059132e12ac26a40d1802204b44c140838012267404182c1131a0b244d0805700260aec4c783350022260c01b82c7132206ac3208687011202bc00184d4811300ec4c28093132a12642558c0b132d020e041808912ba00ec4c280ef0126265401186f7046208cc693853d0de902260498995071e020e004899d001600ec4c28093132a00444c180370026009400b801d000626646678411130e02c40cf80d512ba020c239899b09ce133424c84ab132e01641a0863918a61a0c017802d075e046c4c9898907a6331c4cf40838012267401d89850126265400889830026037c08f80590712265c4c984ab16fd002e00b801d000602cc06080b108222662004c0091316020c1638011130606b4049899508ea00ec4c280ef0026037c0118dcf0c9a19fc044811f00ae0164005898d132e0dd4189852f141208e42ce82f70c0d0226049899500460cd417d819d131e02244d040838012262c0498995002e00740118003010602cc06083351332263c0db82bb13420674044c5310a5e267c121823281072644049899501be00444c18dcf180a00244c581ad08ea00dc009811f0eb2263416080c701a10026044898f0126265407689a10a6e020c0088983035a11d400980df033a002408f408381262654008898301be0ae44c680831b9d03b6044898f0022260c0d68093132a11d400980df057e0bec08f80c780762614012802300ae01644c680c7132d02260088983035a024c4ca84750026037c19a808912ba012c4c3818d1342047c011805700b226344cb80ed0b36218a0c6c3350022260c0d68093132a11d4009853700a903b601d898506262b32044c3350111031e20c859b04fe05ac1e840898022260c00981ad0c55015633e875706e900ee01d818d134203b44c5801113060694009801d00060afc17d80550fba18ac4ae4055831a268404989950826031a01dc98f00760cd4076898b00aa024c4ca80111306005c00e800307ee0fec058899901aa309c4ae868f130d00ee19a818d134203b44c580111306069404989950026037c00180af05960b144c8898d061200ec02a8157080e1264044418d8352263c19a818c835306a40578093132a03b44c585370022260c0d280df00060ae415e898d132207a44fe83090c5211cc111818d133a266c32f80c10c9e26646eb81568353024c4ca80ed131614dc0ce818c81db024c4ca80111306037c00b801d0046000c07681a90166030419a8999131e0aec62581b718b208cc20689a1133a090c4cb899f0a6219ea0d4c14f00aa024c4ca8011002e007400183f70812101c4d0899d059202c40788453086503b60a78093132a004400b801d000603b416381a901e2114c02a83f7080e02c4219899c835314bc0cec093132a00444c180df002e007400180b3018202c44cc8411081a267433d899681db00440a783bb004603b44cf819d066a263c121830118450676076899f0a8626840c6c093132a102402ac01100a903b60a78093132a004400b801d0006159407682c9031a0fdc1fd80b11332309c06d8987159a263a0c6c0110126053c2b280ed05920bec02ac983034a0154096c0370026037c5ff40ed8776156430280f08187103c4cc40938cb2106c4ce801113060fdc0d6840f1332030406f8013082a265c02c8154810719246094079883610544ce849b132d00ee328866103d2086a008c02500f2268404984ef002201e44d082c913160b144c68beb002201e44d082c9131600e4075898505962644162898d061207a415f898f066a00ec05780550026037c012865f0cc23054327863b04c2055c20085890105024e008807913420b244c582c5131a07a415f898f066a0b2c4c880af01d6261407680130a5e152c4ca85b50cca087203cc01100f2263c15c82bb131a262c049865f018614bc60940c38126197c0088079131e0aec4c582b9131a030c111899481870044057837a812703ac4c2801100f2))) (q (q (ReplayFast.packedGroup 6 0x168c4c4823f0dd5012e00b89990022003c4ae800900060e541c9899f010a266c4d0804b01c6068c0d68987130604dc094404b85560d042008059066a003c4ae80350012000c31d86790096191c1ba898301061cca025c2ab066a003c4ae8035150e18942978d4d1812262200bc00f12ba005c2ec403985ea1b1200bc5cd00220cd4007895d006a15243378c931312267401683fd002e268431782ab0472038c684899700b21a2a00bc5490006107401c4011801e25744c78011133e012c02a8999002e262c15d854901bd005e02a8999131e012c0218017001e257400180571312022c4c68c130cbe30540548081132e018405882bf057a26844c883ff09a1020602b8989011626344c780171826197c60a80a9010201544cc804b008600444cf800f12ba000c1d583f909a2264415e80b10dd214ec2a085a71342162c37540a983d202044c7804b015e105420e8997134230ec0c3408b80aa26644c78011133e003c4ae8df30ff5015e02a8999131e012c02180170006015a040c0551332263c0258043002e00444cf80030492090c4c4898b00af015c312865d03ce36644c689a1083a313a02bc00f12ba03046044055931e012c02180170022267c007895d000602142fb840f1342313c21f898d056201544c581e900ae092410e89890cba00b43128de109ee261a02bc0030022267c025840f00aa262c0218c4f131a07a42fb80851342005c17482e3057a0a044c88c130cbe30540c3825d132e261468489a1124a09ec34d405584860aec2a48d7e809700444cf86570bee012c4c582430ef5012e008899f0cae17dc0258995001e257402a899700ae0e244c9405787ca10f202ac9950022195c4cf85f70096003c4ae8055017a261c007895d072610fc279899a80ab01640088657010a268415a89950812267c2fb804b002e003c4ae8393087e266c0e284f3133a261c0d18c008097265400b801100aa02bc025899e80ab02bc05480a3133e003c4ae80030492090c4c4898b005a01544d08d990cce197433f86251bc2261c1c7899918b210344ce89970c8e352c040898280ab003c02b895c802f0044007895d002e262c02a89950a6e268402bc08513950156008899f0a5e01544cc8d3f170e34241f94055801e2574297839b08ba264a025c5f505d100e602180b100420e0200bc52f0022267c12182bb1aa6355400b89990bee0a7c17240178a5e00444cf824300060aec6bf804b0b990046007895d0006005400b852f0072262c02080d10096265429889a10022129a025c2bb001e257406f80c28073005c00a80030a6614d44d08995057e129200bc017001e25740218ad2802f00e44d080150aca003c001808b002e262c2ae804b189e02c44c68055057a015c60989910cc2003c4ae83a1132638143658d491339005e007895d15a6003c4ae82bb002a000c00b40ed83e608ca045c00f12ba012c569800f0e2e2572025c015001e257400180af072a005c4ca4039802a003c4ae800300220afc4cc80b1083a1582007c00f132a04544cf808b0095003e00789a1050619aa007c0391332003c5c2403980721cfc4ca404b801e013a01cc00f1a3e04544cf8015000600e44c586bf131e034c625403981fe2674353840b022a267c00a804b130e000c0f1898f057a1f72007c115133e005401e80030d7e263c01c80c1133200444d0800f0d220af44c8861101d9003e35f898f000604544cf80150096261c00787dd057a29ca007c9950d7e263c12389890482262c0018115133e005401e80390182266400889a10a663664333867f001210342088997133a191c4c1800f025500e635f898f0482262c08a899f007a00e432182b5133226841418118807304544cf801500061afc4c7803d007226840088283133204661c68994807304544cf801500061afc4c781190fba0fdc120898b0072091c4c4804b130e14cc6cc8661023618ec0d1899d08221d0420d8999043e266a08dc99f131614cc2d480590d9a265c20a855c82331afc4c78241131604544cf804b130e0a8c15f82bd057226844c8898d0a66068437183ff08162664076c1351339038e0d681af1369037e2ec82430c5e038a068c0031896011e06d8999008e17ac70040479aa6262401680d7130e036c4cc80350166270c068899f008e090c3138d55137e26343ac82af1369034606d84a6818f260c0d586c2818b2e1c4c940938a0a14aa042c085133e024c2118c270e61024e4c7809313360cdc4c3804b12ba0e7c1c98993132a0d0c6f240938bd2104c21f898f09e61ac2044c6c912b902164cf85e90826036c0428cb90a8225744ca843f072613c44cd40858826267c2f48b8a81070bd435340818012000c238812b026e266a02ac95d15a6257406089990742379c4c9403b80760e244ca403b8576000c071899f0d6a00544ae80178d22129a009cbdf1309004606d81b680172574042808f01220044009800300160afc62c40138012007c0108061002a265c4cf8401132a150453040118082236a005c987131e2b344c3895d0022262c1fb80030016134c4ae800309ce334c64c85550a8620244ca4011810a023c048862a80170b24347898a8013000c00e8017004a00444c18093132a00ec4c2800907ee1024203840107f626844ce8997133212ac1e48b831bbe261c0fd82c9057e262c4c781350d1e) (ReplayFast.packedGroup 6 0x3a408841e988ca2e720f3c4e903c7027404c84d283b309b414e41c986660c7c198875f140d071623f87ba837709143828549004e013c04d82328373017c70341b7898a22ba0d9c06319c506c6027809b046106be01e89208357120c244885c83531e7423f879e834f181c17780e911550696177860708ca326a0d1c1eb042a010402f82ef1156040464d41a1889a113c63e8cd6833b303c1f8418d84d6144c488418784d607da0c1cdfb0ac505f62e38cc882bf07f4014406982fa01a20abcbc10221054e1ac8425090a117c272817f07c50506105858c81b70e341454069834e01a200cc0db0031001e06d8006826f04cc5dc413583722fa2096c02102bd04a620481c8823f12ac5d0411b8c060c0a022c0450d320e4c1c5838512d90116022811b073e0e5c4b9411b965e0e944b54045808a2cc208ac115118e353c08a88c70916045445d88c6823308b40fb41158c3222d446982d281ff04140a640ed891a2f32071c56b09fa145a022c0451685033e0678b6706290066209801881bf16942cf82c50ba10376451811081af09d40fb40d186020c0c16380ec819f0b1c11c40c783760cb2062c0170c0a33d2061cc6b0b4903061ae835b122502f62a1871a811f0f6452f408b8116023c41240a98046009c3f1836c811f0d64411408b86ba208a044c095013e0772043c10708d611342278c7d05e1021662e88bf0629020e073816e810315dc2ba856f12b101e6013827704fa0b146ee40718a26005a02cc5bf1941015e21184f880ab24ec25f895080971f6c4a9404792fa26043088966808b1a641cd897480872eac12a403b8afe1a7201cc47f1b4100d62ba851c805f070c269402d84da1692015c0290a2609d400bc3c10b49004e1f683f3019e303a008c1b105de039c0c1400f8c020bfa006c20b0d01002e1658d448013126c48a4007857e17c417340058b92174420c85a480070fa403e4001801e25740058001001a000c4c780dd0556001c4d08995072a0212001c011131600040018983001a025c04a800f12ba00240238013131a29f41588989134207ac11d85530009004e00989910022262c0018983001e2574005800d016600240f88017130a3124016898904760a443fb40179a8e01c468d40118016000400482b3055a26444c68011130a06646a340118006260c00082ad131a003404b864313320a9c4c7800f12ba02cc624802f005a264c4c48df30bb1002e0068c27001e257406b898f0ac2001e00082a913220a944c682ab13420a9c4c5800d013a15541ee8b7080030004047800313060034059800f12ba236c006800706e22662003c007132a0ff41ff899d1342155464940078006260c006800f07f610242038999184e2684005899c800b001401d899280030044000800313060034059800f12ba00d430e40018006260c00680b3001e25740438001000d004600680031306067c4c38c27035a2674007895d0736264c3888e05132900160f588aa80070024001812f002e263c0028039131500160088995001e257400280571395001600b898f054e003c4ae8011132a0024001812f025600ac00680b307120884369839513260e3c32e8087133e309c3128005130d005e0088995139a0032009c569001900460048003001a0274007895d0022020c6438013008a0372009c009000604bc006809d0eed00460048003025600340078011184e0532008c99b001e27da006c00f12ba00240018055132a004c4cc800d0022106c4ce81a3035a261c4c1808306fd0046009899900aa2654007883b12b900360098999001e25743fd808100aa2654008801713160a9c007895d066a00d41a1800d0c7601643a6400d80aa26541bc8661001e257401a8011066a020400b898b054e01544ca8415132e016431c864f00862634001804b132233a4183831304362614006807902ad010e0408011002e262c19a8cae8027020402a89950086004400b898b054e003c4ae83350006103c0098085002a02c4162898d01121b8c29783a1018902260098055132a010c2078003010a005405882cb0115004e02a8995017a02244cb89a100aa26542078003008602a40458d2f131a162c00b898b03d2020400882a70012304c32f8667182a1a0c33a82610b720c1c2ea843d07a60ecc24c8153002502a6044899700b202a402a8995017b14bc42c40a98102004400b898b054e0cd4600408b9322103c00181af034226740a0898681130154380408180aa265404089a1080a1d32040c08101122672040c011002e262c1538335001e257404080c7132201544ca804300060ff42058403133226844cb82cb180d0226040898300aa2654008800f1c0a264c044899900161b1c6a04089801e0e6c4ae40818012000c04440558012000c040808f00aa0226095802b025d020613c8999001e257404083931336002400186dd130e020c4c181ad133a10442754083826e04aa040c017131609e44cc805700220a9c007895d066a1b4a02bc5370a6a02144d040558022005c4c5800f0111005e00b82c71322012e1988010802f010400180171332301c4cb80550096265202ac01713320104001840f0162008400a899f0a9232f2025c0171332010400880030756012c4ce84110af202c44c68015010a26842c580550822003c4ae81c5087d015600a8085133e263419a85d50ce6)) (q (ReplayFast.packedGroup 6 0x1c94029408d973609ea035c2451085014e23c860901aa025401e82450c0e2db46f18037886613e2019c13305dd000601e823d009e026c38e8051012a07ac0d8821b055e08f40288b910e4a02dc000813f160a0cdc55a400182fe02dc047823d18e207ac0d880511722013c04d871d0c1200f404a821b0a7a02ec04680d501661c940c78429006626f44f389d70002067c3fa85db01c21bb40aa403382fe02dc047808d047a013c04d871d007a014404a81eb0362086c29e860901661c940298033141a2ae407083ff02aa06b40658ab6806705fc05b808f006e08f463881eb036201445c8804f01361c74304803d012a086c29e80bb011a02cc0cf806b146228b451183ff07b600cc6088281050a024450d406b833e014c070806b02aa0ffc141417f816e023c11e804f01361c7401e8051012a07ac0d8821b0a7a03545c8872518e22c0c4f28b43156604fc5178ccb05020a140488aea816f08f4027809b0e3a00f4028809503d606c410d8c710e4a2e4406a86090a7a02ec05b817f13b20cdc4e0417f847a013c04d871d007a014404a81eb0362086c3928b9101660354304853d011a02ec04780b70272014c0bf8a11158603842048155035a032c55f417f80a608f402780d501662e440cf8337161e2894204849c827304fc5868337157902ee0f58523034a085205bc383017608f463880510e4a2e4402780b3011a023c05b8337137502ee0f5823d18e206c402887251722013c059809b0e3a023404780b707f600f404a821b0a7a18240298383017604fc19b8a0b01c205540d68aad0197091421940bb866e2aaa05bc0b7027e0e0c58040b7816e0e0c4ea40b787f6014c1c18a951442067c24e408f807a08f4027809b0e3a014404a81eb0362086c06a8b91017602dc0478a5514ae04fc0c7852307062942047c03d047a013c04d871d00a202540f581b1043602ec05b80d5027204fc0c78523011e29ac1c18a62811f08f402780b701aa1c9404783371485023e09c85db007a08f4027809b0e3a014404a81eb0362086c09f818f0a4610a405d80b70a7a182406a809d18e2181c1228b6d07ea032c047891312320e0c6ec4139816e08f43928337148902ee5c8823d00a202ec5298139160902ee11e8725016e0cdc52040b7847a01445c8872510ee04e40e8408d847a013c04d871d007a014404a81eb0362086c29e8b910e4a31c4046829f01220a0405b817f017621dc09c8b2105522c120bfc11d0556279c5a58ab9199604fc518411d960a2a5c4eb813f044502ee53282ab14a502de11e804f01361c7401e8051012a07ac0d8821b0a7a182406a809d01321c9423c82ac811b08f4027809b0e3a00f4028809503d606c410d853d011a02ec04882af172208f402882a3056604e405b40bb807a07ac11e804f01361c7402880950362086c29e8609011a30c41228bd10d82148c06a809917221c94638860716de0244157811d05620aac53f89c915c22a3c56e817b18ca02ea08ec0b7027e0bba05bcb15054a2bca048c23d009e07ac0d886c101361c7430487f7178a0a2c67c408d807a08f4027809b0e3a014404a81eb0362086c29780d517221c946388281016e05fc0d1808d01220cdc564813f031e148c1c18ab081232d6c56189ed027e332c51a408d81220234239811d0c9a19fc1c2837507162cf419d85230d5e08520d1cb0f07160ad20bfc03d047a013c04d871d00a202540f581b104360ae430480d517220aac0bf838b070a2bfc29181a282ff0aac05b803d047a013c04d871d00a202540f581b104360ae4140853d0c12035404e809917221c94638817f0c0e091415b827d035e0a2c1a3825d07de0c4c26a8008856f08f4027809503d600f404d871d00a206c410d853d0c12181c12280d5013a31c409f818f05de148c1fa80cb0b3e16dc405417f85560adc4e98a9315ee332c09f8a1e816f08f40288281011a2e4415d82b705560b0405b887702722bda05bc23d009e026c38e803d00a202540f581b1043614f43048b910e4a31c452b8a3f134604fc30389f516da00c40bf848f09ae02da160c2bb055608f4027828101aa2e44160838b14a90b0615582b7011a08f4028804f01aa2e443928c7110ee04cc4e98af51526287c26f803102fe02da15dc23d17221c9415d8a5b153a21dc1998afc857708f4028872505520b0415d8877066e2a9a15dc2bb047a013c06a838b14d50b0609c833714950aee537887716590ae6140823d00a22e443928c71055e0ae415182b302722b2419b8b1485730ae415882ab151e27245718ccb027e286215cc2b5054a2bcc4e88a91027e332c50e42b5962a277c54e813f199628aa159cb910546293c1528a5a855f11e411e804f01361c7429e81eb0362182406a809d01320254392803d055b091430384d516da13e46f142a397220adc15882ab149a21dc56d429f853e2c241588ade853f0a941558aec851701843038351035d0a0e59a83db13cd09762cf825c84ff01745ba8245010500265828b0116222c2c5868a8307aa002213ec9db1532332c513427b835e051a13cc6090601098603082310d5d0976504829c848b181c121c45308a200a211fc2150a061f1a118c3511a51023e1ec808f134e0f6c53342239996288a110c5dd16d5087e23f8487106108760da81dc843718240f58dc10ab2085428686ae83e7) (ReplayFast.packedGroup 6 0xd9c05985250a120972159c435085e02c2147c009002a1594304850305660024214828f002a15946808bc102e90a3e00484290a06182400d80150aca0d9c1b1848f1bc62124224822d048a132c17b81db0e7a0a3c56242f9813a02b40ee42f7801210a47198363002a18242b28503109208b40148367091e000445b824510860522159c25f109208b415942a985521f020e0c7b708fe1f0a004c0090c32070217ac57506090bae0f1819c838315bc17a857503820bac3e642f58aea07044ab893111921f345e887f108f62522175cbcb11910ba612184b685cb1f5c4a741f583ea168a16ccb8502950b562258916858f067c30342b78896181a159c19f1a4d0ac625f844508ee2f0a157c829090220aa14fc26905350a361918325016104ae09580e505dd070615981c117960ac20e0c2af0c12002416a85c1051a00bc26981c106010a3614682af05660b5400486090b8237ec15882c703ca08b4247829f002a07845cd8451056e2d1c1c38b3e858f00542b282eb0a1e0b1a16ac2b3056218242b282d5045a0b642868cc10ab10b6600a81e085ab182400a85650aba156c660850f03c10b1e28681e08583067c235846906c2097215cc50f05710aee26981bd09690ae6302850d04ba11aa15bc5750de220f215ac243095d0ac614682b085670a342ba8806856315d43bf42af8c320022156c09705dd0a7e2ba848910590a36146829f0aea1e4a146c22b0c120b3400a8565051903fe0e980fe801315d4004400b83ae002a155c10100510aa623f87b4854b182411582cd02e90a8e302855a853f0bb467380150aca1824115830318e603bc11f8cc105d500262bb80150aca0024040860904561f3c1818123051b08fc1758cc10891069617781a505d90a2e073810c85070efc00941a1834211aa140c1c31141021e246808683271e2437741918b5a064209ac1d3032604d40a3427f8b8a171c058427d81362e4a13dcdd303b9065e09c85a6814f029c0cb42638986338a0c1c253193e0942047c605030500f601e808e837300f40dc4261807a09fa122c03d0489090e01e8242834300f40d0415f807a057a12ec03d16c9096e01e8712818700f40614087807a021a01dc03d007502a601e80a8847f00f424f4175807a05d202cc03d00b1088e01e8c06844300f4455400b807a002a10dc03d13e5085601e89ce842300f467241fb807a1a720f0c03d0d5d076601e8aca839300f448f41bb807a07ea0dbc03d18f906c601e87e2835f00f454f412d807a04b20d6c03d1899069e01e8ce0834b00f45c641a3807a2dea058c03d016100a601e8028833f00f45b6419184c617820c7c03d0a0a0f042d28275048600f41e085050b4a09d40bf80b706c6273a05bc03d19ea05a467983c10862110421a80b700b209cc2d1417f807a33d40b583c10626030a0aac41f09a5053e01e824309fe00a2015c03d06d633d40b5802a827300f4635411d81f203be01e845a81c300f40ff8c7d0a220912053c847033102961b08468812f00f43de404181ca04aa01fc5ab112d00f6070803f0dae00f4396804105da07e401a4041807e038436b803d0e5a0d74393803f0d4203bc070848d014900f60538097008200f41068253049e15fc3a582e6807f03bc07082ef01e600fc02082fd063e078423c811d17962f643a986a90e91047624a86b70622186435d40ef81c203bc0f0811d0d561adc2418bd8823b0bbc1768bcb023a12242418742823b078408e86df0ea6083426d874e823b03cc0f086a917b21d22077c6a101c200fc01e8149020e03cc39486a90e4d038637e803f00821c3424188cf08d902960528097007e00f45e881dd05b2052a06dcdb10c0a33ca05dc0bb12f60f145a240cb86b600d205dcdc301b625da05bc42f086a0a32059c3671b95023e45b846517a5014e28481eb0a4d00ce1508bc4806322b40db88b8801315d42bb883e800307ac11e804f0362014404d809d0e3a00040dd8c870c12025401e823f19821aba000c1eb047a06c4027809b0e3a182402880d5013202545c8872518e200f400085430a9a014c0188bd1048a181c5b7803308660bbc0d38261027e0fbc004806d066e2eda046c38704b501b65a08b4907062d62004c00914ad00ce11e803100660142035c1c9135900c601e81eb047a06c4027809501361c74000854d172203542a1823f113a18241088c71006207641228cbf09760fc2018c1eb047a31c45c8804f01aa026c38e8001042208542a1823f10ae00f40d880950c121534035828100a61c94046803100da27ac5348ccb158101b62bb8b6a80630854108828100a2013c059809901362e443928c71011e02dc52489c5006202ec0368631180a363c1958aa481770f4c1eb815d1575023e1088281042a01445c8872518e2023c05bc38d04420474529408f811e332c19b89dc811f0cdc52c408d847a31c45c8804f01361c74000854300a2014c392808f029e02ec046813f016e285c19b8a28811b00f40f5823d03620144027809501361c7430480010a9a150c11f806b0e4a023205dc04f01aa2e4439280510272284419b8a24816f06441c688270fa1023e0f5823d009e035404d871d0002150c11f81b1012a18242a6803d173622ac30381af01de023a048cb4716ae0e345ae408f93f6280c1c689fe80a707ac11e81b1009e026c38e80010a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x250a0b2c16b1af9050668982ee82470bb40ff82ac81f715746b980fa824317ec5f2855c81f712bc30182a2818f0bb407d80c7177903ee38a82ec80d7048403580fb01022f840a04121824603ec00a85650242097c0b2820d07c20aac17841658ade01ac004881c82471864090856f01f601ac0048565111a23c440e820d17120d5c37f41218ade15d40358009120103ee2b7806b001221f2035c57700d603ec0908be104b50486004882081f715d4035857700122412035c06b0012159412081f300d502d64db8db512d60e644b9406b8c3206c4091856504be38cc00a81ef00d600243c6406b802a06c4281812300d6159412f842906ae072c719801b001202d41f0814904ba067c09080fb015e336449a40fb8aca0054091825f1c6605241f0825d033e048428181cb001205c42e181e501f602c2090c165024105c61bc85651b720f7c5e2844711820c52035c1b1024610a41ab85650a06072c719801b001201ac10680b590321fcc3e986fb102101ae00a81b100120c9c00d84290aca048c28181cb00fe0d5c12f87f907c202d412e87d900d602b417c8171135a214443c86fb10e101ae00481b100361594091850303961f6412f80b500d616a41aa406b8246159412f8379099610a428181cb09b20024193801b00fe38cc6dc83df17ca013c2238cc500d502d6214844b016a170411e84af0822106c1ef423d9ae638a41ef40b5927202d20f7c207038f0aac17740b5889612bc25a81bd016906c60e3857500121e845e881b0838f186400485750fde23fc24581c71c2a23ea091c26d047a07bc004857702460834410426d847a096e00485771101048e09181ee8483003447287f8847b07bc719823d001221cc1068812847b18340f7824108520d5c11e42418c1a07bc2148357001211642228874847b22a422f41ef801207bc10fc575043b15dc48241ef8c1a07ba0fdc4830912248a0f7c575001223ec47782b103dd07ce0d885750012339c40d41ef8c3223fa0d8c575001221ea0acc1eb0465055e143819882a70274173413d857e095207dc25b0279005e45b810c801315dc004801701f6054c07d80090aca18241158da30a0607bc22441538ade2f844684149840200a206ec19f01b903ee00b80fb0281051e099811a828315dc2b788408253087c15740fb8aca002407d801711ca203207dc1290012140c304801505da081c1228d6501f62e6c0f482ee8253002428186090aca04a45f1870b109103ee004850301f504a600481238a06356a088cd2510bd005e30c801681bb097403740d993de2a2c0bd8ac4816716f431940479216120448640178012005c02380b30aca0f8400a820d1712149c178850705560da2059c1290aca002402383e100360054059825f033e0974014812301e2037423c80d881bb051c0a480491b89036614780470012005c06c856f1136231427088b281670024023828f002e006c00480b301b300542b281fa81a30da429240b38ade229c44d87e702a62312023c28f0166011c5e5828f11b102d62698b3919c5013e2238bd6808f0a3c0598009002a013c0918211009e00241478017091e006c06882ef00121594293801b051e005c680848f009e03441078125105e37d40988c9703a21594292845d105e24b426980d9008e17e405a40d98aca2252068c0090aca149422e8527024a20bc680815701a21c945c8826c81a303640a6404f80120a3c00b8565091e006c02785250a4e36341b4834301ba0bf418f811117222e140684111829606d406cc1dd01b21a2206ec233000209f40a540178012037400b828f02820834088414185da005c094c28f022315bc3ca40dd802e0a3c059c56f0f01013e30082f6806700a41088b52806314b41b181b0802f002400d80150aca02cc247814106c6005c1f08029024600cc0188149028e012411e8dc5023603c2018c009002e00cc0a08363002a15941f080290246013c5c8823d05fa0c7c068800902820d8c00a8565002e0f8401481230066013c11e82fd172204ec024801b016607ec70c81f30416123c147845d1bc60f9421784b5005e0a345e38293117e00c45458b4716a22b545888aef16be2264094404f801205040598565091e0a3c22e8689002e0024059848f02820d8c00a856507c200a4091814b051e117400d81fb1c3207cc6f183e5194e12d42b2803102b100ce004814106c600542b2801707c200a409180b3091e0a3c00d85270c0229b4166804f04820c7c2b28cdd016600cc068c30b0bf503265628337162100ce18f8de3091e0fac0198299051215bc4368c1f10cd013e12b814b05be087200bc015001205041b1828f08ba02cc6f1848f0036159406885210192048c09281a30052044471d80dd170a013c3928b910bf6195400b845504db325c0e840dd891e00542b2814d04fa0acc34440c9802a034417d80c901f2068a064c2fb0166159406e8e190c5a0b740a582d9009e03245c880010bf6026c04c82fd053a1954136832a85bb00542b2827d04660bf40da8cbb03ba0acc39b82dd1841034600a85650a4e06c4302860101a10bee0a48725028d0bde181830100a6230a0a0c0090166123c00a85650a5a149430082f7028208441668123045200040a5830102922ff40da82b307e90bde14780090aca14943008605002a0844068c12301a102ce00a856504be) (ReplayFast.packedGroup 6 0xc9c01a836f03b6098c03f851103ea378c0be407f80fe08341b782b103fe06c45008d09023a0f0c0f983751722092c2fd859b04da0ab43ef80ee84db2c74593839900d9098e176820d0c3600ec15884790c1e33b42b7890083e710ec2fc85f3013601240b841db867e0b3c30741978b4a0b142cf417d9642183c1c38b1c82f72f2c01a4141926e2d8c43041018c0a28040cf40ef95d22bec14289e2817304e40f94035817203bc5fc8c6f0c7a02642638035053208341258100806b03bc5fc8197012a0bb40ff820d033e11a41ab81f90069040608081410dce18643b4810d154a278c0bd8a8882030bbc14588a081df0bb410680b901de18643c5817c81df02e430c80ef05de040461582ed03fe02e40cb819f08d20884155834306d2029410681da806b00d43d041db83b61ff40b784ed04c5076e34485810a7e332401d419781721864176820d08f205f63d08cdf0f4503be35180ee82270a8c3d040ef81de044c05c861901de1e2c307810d8aee15d43e740ef99ce0bbc05c810d020209b423480ef17c20dac1a283430692320c30c86e7064e065c01d85a502fa09da0cbc0810b0225a45918393165503be1b080ee821b0bbc01d810105da06dc0ff80b908ce118c09c86070c16043405fc6070696154405f83050b4e34f412a410d89e20c3206cc7fd087a02bc13b819681731a8c05c40c18a3215cc060851a817300ec06c8209021a02e430d417386b60a3a05cc20905ba15f405c410d97f231bc06982a081b305cc24b82df05de043407480e719ea076c6f184cb06aa22845fa873d01b21da219fc5930ad6172a186c3270dce0dd20fac381196e342405781f485bf0bb410681ff02e60d0419f802905de039c6f1849700fe076c16f88a1013202b42238bf906190b7e19386e713c21da2158c57d1122222c2dd8c2e85070b7c0e841f38b7606020b9c17305da07fc0e381f30a2200940cf820d0506181c24a860b0afa222c2dd84c306960484223816e85070bb40ff81c7033e0e541aa41f386c20a0a0d8c8350b3d05ce17681ff038e067c0b980250a22067c0f983c70362053c269841f0b3d07ce012816f0ea2297424a80a506c505ce1068395004a07cc158807f02e50e56012839483e707cc1aac32714ba1254373839c85a302ac04c82e682df05bc45041738dce0c9c0ed81730f0e26b43b6876b06aa0b442b985e4873b132c39e8b2885ab147468a835f123907ce1e382d480230c5c68e80110295012e025857103e50e6e13b8004872b0f1c0b6438f8a220ce45d285d087130efc2d2437f8a522552033c0670db50bce1bf8302802f005c17d82f286ff147c1b643358d123214181c37f066a0ea41ce83a312d903de07b8d951b8e0c0a034cb13151a2bc45958a3900d227c21bac38f06ea0e241cd8b1e871f2c6c4b0838f16310e0e31980de86ff0cd41bf839f072e25ea1bfc971074a2cea1bdc5850a4d06862c381a106dd0cd619a837b07320e6c4bf437b92f20e845ac41938b76222c0c9889086eb258c1c1896486e31e0c688878486d301841a281c686c7132c1aa873d16ad0d561aa87cb084e1eaa05ec789017a138a1aac42508561eb21a8c061077e04721a0c36d067f0094342433d81260764507433b83b216920cbc43d0826088c0518196800b00142d0428f851e239a162c2c504ed0ce62d085a300c204e219acb41166e0e9c4b74113841a044c67f430d86f20112182c545017733045d28dfa816b02d405d43039b2a36f2025c7db128e131402542fb972e0bba179c54f06050a6608982f28527120c356403780fa341401b428d89061f02043c44b060a0d1425a403f87aa0f6c4f4403b866a0a64149803f0e5e0a3440f8087007604ac4798909120e12242b64299807e0cd448182930e5e0a3440f8087067223ca11fc28d17a20cd201fc2fb00d60cec3a5860f05320c34035803f02560eda01fc23f0912214c01f88f086770c34035869710e50c3617d828d00d60cd40838cff0c1e120c40a42fb86760bec40d812b120214042d8858f1aa2096418f83150b950bee03582fb067505463f688d511d60544186433b867621cc27d887a86770a345e5833580d60cce1698874865f016c04a80a1135d0ca62448483113d0c9624189268647025405082e6863b0d9c4668d19033d0c6618d87e101050a7e01382db02be0a7a184c4e9095d0c1e5b081a300610c1622584cf1bdd0bee6838a0485ef0bb418a81f911110ba610382ec85bb0b6c16e42e5833e09a46ce42dd85360a845b3872281ff123407f40a9803e02a20f4c34703d10ac62268836842b0c6410a42af8632196a10dc319043507260e482ec855b122442542a58f4a11fc3d342a386ba0d6c3d4412b99ce04aa14cc619052701ac47c860e851f0d74471423f891223d2095c28f02560bb4304822b05fe284c17781ff0c1208ac17f8303037e0b345e882a5036e08fc130834d1afa31d42b1412b851e182411582ff060606fc095428f851a01ac30784830912077c47c428d91fa01ac307427d979629720efc72b010e23a20d0c1df02120682136c44d01dd096e22682aa847b089c11e411d823a0bba120cc9d037e052a11ec26903ed07160e287c4846f24cc23f894a83e71bc417240b1862e0c540ad8635016107be0b482e883cb05a43f284b2836305a425a4171846e095202ac055097a)) (q (ReplayFast.packedGroup 6 0x2f44615812305de345c00c80790f160114249831702b6171413f84d51bfa012a039c011000e2f4417780fd05da07fc5f08c2b0246345c124878b0926012c2638073008a37740d0843d02f5011618f830a800f00445e882ef0212001c09180150352183a003c011000e08fa012c78b09260092003c50d00220bbc08480fd05da2f440ff8007069a02fc3c5849300f9001e286807f00220bbc08480fd19ce0bb45e881ff000e00042ae85c704ee124c19d8044800f143403f801105de03f417681ff19ce02340038b77067603da003c255000e34f419d8034811b0044177810917a2124a03fc01117a200ec03f86a3024501fe010801100320c9c5e88ce705da092412582ef02121e2c24981d103aa073407e81ff060a09fc6ee80d900fd01f6123863d064e0742012c3270dce04345954019802200646158d1705da0bbc0918ce717a203f40328511004a377430d83390b3e18d41e184c10c160d2c2be81210aba12446f18447188608ec19681d080f3058c22883c7096901ce0578aa880970c5c0c481d0807f01b45fc804a804b00640088bd119ce019417681ff1856048c012861b036a033c01f83bf0bda17bc1f880730fd500fe00c801119ce019468b82ed041a2f4424b80250c3616f41b7803f098e2fe421d8302807f00640088bd11a2e378c24b82ef18560c5c0588189050500962f3861a8033004404880110c36006411f8ce7004a009c6ee80b506720f1c13b809b015601f45ef80a71792065200cc011003201ec01f808d02460d0c03c80c10bda0fb2060c34302220fb201fc011007e0246091808d820633aa01fc011003201ec013834f007e08fc44581b104121e3c16e403f802208fc00c8343007e0834049403f80222f440488019004e34c401f8209030500fe04880110032345c0138d31069a107421c84971bc60234143854b007d024600c85410b0101ee030834b0245006600880190122186c2f385ed07e2345c5e88c6f125501e603d81770246144403c83888123004400c806102460efc11f406d813602742e8404f8b9204e42cc80a1071d00660088bd10022013c1938091003201b205ac511036101b668b801b06de03dc022cb8100d9006668b85e90afe378c1b7804517f2027400c4091812202d205cc2bf05cd02d6008804f1a2e10e4036868906de2fe41068cdd1a490246008804f1a2e10e403f824b05d901fe0228be106dd013e0088d17092d012e02582c90279012e2e8815302e100d6022824b00d9006600c8439087617a406a80f680330114036863d0181004601a80191856339c08e804f027e00441a18012802304fc0278019185600d408e8025009600440b7812f08a212bc03f8091016a377401d40b59c2206e418a40918092075c0a5407f809604fc00c8c2b006a0474012801102de11441844011806a0064615811d027e012c027861905de009c5f08bcb19ce02ac056819b0fca073c5fa81ef05a2031c6ee851107e20fcc06f84f119360d1c29785390aa60044099807f012203241c88b07066e2ada048cb5d162e2b645a68a71054e11cc523407f843e02d42448172809704fc0278019185600d408e802705de0bb45f08bcb19ce062c0558099015a1f940f7807f018e37740088b910496000409d8511004a30ac6f1817d0c0602e421f8091009602d20becde30abe03246f187bf02fa183a0c5c02502de114425784d3015e107c6ee80c682fb0bd42b7857506fd04fe0278019185600d408e802519ce0d441de80c7015605ba003c55d000e0952027c0350032013c615811d19820d341a5834f0c16152c2cf803a811b0cd44028254809f013c30c808c816b2b1c19b8b12811b00d400c8be117960dbc02782ef011a30ac08e8025016a03dc024806d0ffa10f40b7840d0822305a036c06d0fbe065c59d838b166502d609f84f10169023600c82ed0496159401a8be117960dbc0278c2b023a00940138581094205ec3fe816f193a11440eb8b9518ce12bc0578222809f00d400c861b18560474027818b02fa00d45f08bcb06de0bbc0ed813f011a378c036408d803200d4024861b009e30ac08e802505da339c223843b02de182c05780e1018d01b6046806c83b705f401a8be117960dbc24780f682fb00646158035023a186c0278be117960bbc176824b02fa062e3058cc082fb0dbc0be85f3008905f60798479031605f422f418b99da23ba027c2ed185604745e58ce70afa123c0da804f06960ddc44580c7013610ec0c5404f8aba0484000804f088e32720dac5bb0b86031a046c08d166e0e345984197872e0e145a2417d86ba0d64473403f81020dbc0368b591682342401f828e82f7092c1828044802300440da82408033339c00c417383be131447540c1849a074200cc0190c3200d4060803b02db2f2c1a88d6105da04740ff8511032d03065f0803501822f2c4778489043a183a0a8c16d0239030601a8bcb0182020417681f902a10306060803a81df147469b84a2818300d45e582ed03fe03040778ca3023905460b9851c81830bbc0fc80c10bfa03cc70980c10bfe0542077c025004203ba0b6c02501df0f1c121816c80ff05ec24740198c360bb410681ff02f60c9c01a803b056201fc1a881b10c0214441778c9b03c2017c02d80a1002a168c1f7823903b6378c6b380190ede2caa03fc61b00760ac4176820d02f6) (ReplayFast.packedGroup 6 0x12340cf80fd88d20d5c28e40cb803a027c509810e808303f402085151765010609080fd014e010409182ed03f20bbc08c860901d2025c065877480830bb410182ef013e0284615804106560bf418085470465048e05382ed05de080c0e38d17024204b408c4121814e0bbc08380fd023b002408e4099813204941e6411d8252183a08cc51501fa160a074c60905f61a1446780e90a7a181a07ec00101fa044e3c8807281fb000400480fd01dd042600080be81fb03f4304857d0456038430d848d006e00fc02f8061013e02840518c2b194a0cac1bc800f0ac500fe24680370456182416682b902be28540868109007e0b1a084c32b024a0422086c0af0596322a084c22b119d040e225817481c308ac00080090a2a04342468103013e0284615881706560382081c05503fa08ac30482cd02be067c69440fd8a2a160430c80e38002029a003c00100aa07e400485190a3a13f400340d399ee181406940d9844e085a069c3c11b62232c0f28154816f15d419980010ee22f2c1db860e805700ac05b402d878200b466d860502fd0236641821680ab02340008055000a0bc43bf883301e61c64067c6a9105902360028055011a031e45880c180120b4a05ec3ab04b21692046c00510f60156176808d00aa00241698892814f0024086408d85da023422b8114811b029c02a80bd0c1208ac50a831f011902fe00480ee811b023430a40bd81c602f445940a7817a200202ac0a7000201543ff887880ab186402a40bd890633b202ac001110221c4071887d0076142c2b8835b00a902362d4808c817309fc2d040ab938e063a028c00100a1029600f829e8127143c08c408f8a220e2201bc44d0149003604a82b4800f226c1af88a6800b0bb40038005001a023a002c005000e00dc176808f816201f6169880080df0274692808e806f38cc2bd80cf0456221c12980d30171001e1768007003600dc3cc879117b5012e3c8860e806f03f400380b1020a165403780fd000e001417680c10186012c01b407b83b20ad2037c01b000d00de2e481d318ee0414076848d18d2113c1be83cf0332016c01b807d179e01ec037822505c901be5ef80ab0ffa06f405f405593520dcc2d484428097074c4e3836518ee041424680dd017a00dc0cc400785da001c3c880c0800f042430d8109000e0bb405880c1022a09bc06c83311a21001e07e8109000a0bb466e89c7012614141b280dd0b0a008c112810301ae012c02a8383015a001c674887f05fa04dc037405581fa271c049836501ba008c0028cdd02121614112804b04e20bb428280d70162112c02a82fd187a37bc25c860f1b5a031a088c619021b030c307410985da186406180c0820708940c340d7844a035a059c5050b4a02cc27140fd85da02c4077c3290c1d038643f846881bf0d9423440d98b5a1782067c57b109d03262418828818f120c44240c3891622f2002c03b19ba0bb4002857b0ff1001601d8cdd000a15fc053c2ed0ff1001617680c10f720304176803b012614143ad888110fa16bc01d860b000a029c30a40c18162183a002c607056e04041c18275015e001205fc4f90842069a05ec26b154502d64e3803a8163159466e806a814f120c46b409781fa080c04b8221046205da048c1790db10236285893e810303e40144053846a02f4029407f8efa12043bc407d833e01ba03dc06f0c0a0dea03cc565196201aa02bc1bb07e1002e64783f08003339c5f0800b0c32000402b800904fa183a036ca13001d015e000800b0012118202ac79709ba12c2027c04f1401004601483c70185002e00880790526015c17681ff03f201e4008800b033e01541ab80ef0519015e17681f900f20044000800900ae0d5c28e828c80af002c17681ff020201e402ac47908d100465e5800b80f200040088609045604ac285891b025608ac304850b12820bfc46781bf08f2002450982ed036e03846608de30086158c2d485c504fe10cc00580570bbd0046008800105da07e403c800903f6011e50287b080871224192401180f20bb40fc8011055200e60e2856703810046000800900f2004461582ed05de07e45e8811d0a22010c4a2825900da00e411b82d500f500e65b1804710b60504437803910cd011e68a895f10d21314432404380220bb40ff807918560bbc07c814f0972185c18f833105ee06aa008c07900220a940e285e30381004617780f905da07fc03f800100f205b402381f908f20024008839b015602bc1148af909aa015421184f90b02010a02ac081046e01f402a40819a2a015416a893680ab17945b4833110d62a144334047808e24bc190831100aa185a03fc2ed03fe0bbc07c807f00be018405080a3194a0ce203fcbd102a101f62f185af112e2152036c3511bba037c0368413033901ee68a893680f30004039c0090c1d013e3028126808f011c23f8487121d012e28281f7067900fe287823c804b342463d859e8023144c0084019991e0baa008c139009e017c19c4007815e027400282e703e2093a000c0190c32004411f802500222f44176820d19ce30ac0918d1700021604040860b09261e2c0038c9b16823774089402580220bbc08482ed041a2f4400085810049001e01f8001802208fc00880071856048c1768be117a2345c039804b1bba000403d8cc880031574000849306de03da025c0070022))) (q (q (ReplayFast.packedGroup 6 0xe6001887a803f000c43a40158072186472f801f079e0f246588cdd015e02740568419016617ec71d8d3d05222e4400a82e1062e0abc17c800101062b3c08b401f8072007c2fd8d851cbe10641e585bb000601042258180808300e400f85fb1cbe3614068401f9cbe18640208ddf095a001400f85031a4e2f9402185bb0ddd010e1e5841901f5007e00f8005008218646ef8e5f00c2010c38f81630292011c49683e70795011e10280288087001402182db008d010e00f80050082397c03080490096344c61e8e5f0c320f9c1e582f9008624b2025c16702922a6a024c01f000a010430c8ddf1cbe018471881a300c614143aa401f808212b430c8ddf00c201247188211003e181a024c0051a7a397c2f784e30796012410082051259012672f80051a7a01042f784e3079602b404e84ad0c32377c03081af005210b413d888f01d6010c4968047841e011600187f880872e4400081430039010602185270082010e2828352808317bc29283171a7a138c0438754807318640208cb119ba103431980390a0a0574621843b089637bc06a804303d607640d780e701d628f2021c003008232c41a2840d0a0a18cc0ae844b0c0e0de46ea860a808338a43678706807300e430c8c8e8073103465886330992111a01ac0030ee1007e001860a803b000c3c64017800600ea00ac01b001f07b410b80011be1002668782bd0629000e00180090039000e00e8001001e000c00b801f0dca35a45da8a13002a016c02f805d0e32041c246846f0a4601a424186e0803f003c00e801717a2000c00086e51ad22ed45098089003e1a94019c48f03a1007e00086e51ad230ac0838090803b003c00a8034802f003c08980390002003c05180a1013e025400e8d7f14262de2007c0470c1201042818033001e38cc2148207048a35940f482ee801f011c019800f008601046b282e90102041c00b8b611a01005e01980470c120104021800f01f235945e885030102098405d8231002e0bfc0228562802f0bb42b2810700021d2c171822f0a8633e45de84a1013209e40b0801703a1003e02386090082140c021800f045a007c1228d6503d2149200fc033008e010c0078543003e010411686091aca096c07481c9046233240008049063e0dc2024c78b00021d2c171830102c2074200fc033008e010c007822d003e124a023c033008e00260048001002e183a023c0330082011c021820700020aac02486190b0a097a024c10700122974307404785da00ca021c2ef0065010601980410002000c17780f3020e033c41940418002000c3bf403d862603c2019c0e10066044c00480a7007a015410080ef007f123406e819f01bd00f601981130012029c0778037891a0c72019c003018d00862bf83e10065007e68b812d0555003e3048020800f029401440038a2a001c001801f001e084c17680e1001f003c00180010d3d003e001801f000e1454007821305da1b52007c515000e000c00f8001042e0024071800f0d2e1c22007c05b091a0004379805f00aa3574191828909061c3a001c003001e000406087788043233c0728aae801f044c001c0030002003c039801789120322007cbcb000702fc01f80e1000e000c0078515014e12341608225002e160401e800f091a07e401b837d0a2a160401083570081008601080f68083002428e403d84a2094c01e804908d6330c43f403d84a2094c09b804919860bf200bc48d0582089401180370c1201b450a82b90206233c08681251c4206ec00b81ed049600f40a681d701722ef4195403d891a00dc01e813107da303427c4017830a08944678609002e01bc6618c0f049e01343d94003807e002403e8007001e186c082848d03a603b407f8c77058211bc3028049026a066400180f504ea169200bc0930586035c195400f8012003c00b800100aa07e40454017817e003e0038515001e123400b80010e32041c401846e802f003c003851500aa086400b848d011a11a42378d0b089a09740f581ed10fe046c18c8125026e1864234844d0c0a180c020858118520952020c10d0655005e0e9810502ae03fa007cbcb014d001e00780070002005c05082ed013e00745098b7902b200e630480ca801f005c02f804b000e00040078d5d065d003e003801717960bb40fc80010a2a003c6518066801f001c00b8bcb1426028417681f9000200240ac800f1402011c3074017800e010c07e807f05da0bbc02080090a2a0144249878b12fe00e430480971936005c6ca403980961864021800700fe0bb40fc803900e5010e0258619000e0024176804b034a03f4000805700fe183c02181910f61015e04783bf052a099c1f8805709e213dc09282d88133026419540fd8012001c176807f03f20004045c5150116147203fc00705da080c0cf800903f201cc23c80fc8097012c0038001001201fc307404b800e0bbc08380010239001e004804b000e0386060880080db182424680370572212411682c0800f001c01fc0090221001e30d8007001203bc070822b0082123401b803f00da1122070c0e10211001e0538619001201f40048007006b0b4c3874007800e00240778041014e123401b800901ba08940fe818d04a600841ab8d7b02290086234814708dd001e053851500aa07f4003848d021e008404a80a3102e0e0421e8034821f01540fc80a70012) (ReplayFast.packedGroup 5 0x2dc01c80010085002e718816b05020852003c74b000600040c98619000e122c2418830800f000c40e8003007632c41ab82ed040e07e4282802500a602d400385a91a72138c2cf8e5f03b2002c00c815d002a09cc15581011bb600f2005c003007614142cf8e5f05da081c05a86190396078424b40078a0a186400d87f30fa6002c40886130c2a0c3c0038c40804310a45bf83de803333e419380148027000c4104011946600da007c00310210036001887c801738fc05e8d228013000c43840078012001c30c80490006004c1e0803a8013001c30c8145001a112c1b383610056008c004817500750026008800f0c3205140068361000e112c1b3802b0b06002c67183b90d9e02142fd800305da37c4004400b8c32001c0054011808a003e0038619028a00341b0844b06ce00ac0248001036600b43f28018801b001c30c8049001e0f04006801118b60baa007c0290c320514007800700460084024802f0be606741b6809d004d00be014800f0002001c30c804900460514010802f07e2067406685fb00821952017c0290c320514007800700460084217836d004f009c228804d00f500a600780010059004630c8145078200440f283f104e60aca007c029001e001c30c8049028a00bc1e08011001a079413982b3033a0fc460181e705e500be014810b000e008c30c814503b201ec0f280070c32012400c402380460592014c00f000e18640a280ab005202a40b28030805318640a2800701562ef40b58028805b1864003800b00c5003e0038619009217cc016819d0136000c0228d0f05da148c007402d8aca18641ab80070782002c03182ed03f2148c016400b8092078c607800b07820ee41de811f12b5002e0f2800a801b18640a283c10022036c0f28275001a0162016c51d008500a618380448023013c06280710021001e0148619028a011c003802f00ee00b4254804c805f00a430c8145008e00bc14b82ed005e0b6c022402f800e00a444180af0c320514023807703ca01d40ee8003065a086c1b08de3006500b625a88ed048500a61dc800700c200a40d681c3075900a601683bd000e12ac030802f177e00a2017c055053500b600383bd0772008c10a8619005d001e4d2802d1c1612cc25784510436203c00382d70006343a003c4b3095e11444d28e31000e016c022404783ca0fc44268047056500b6718802d00c60ee41de805702d206b402dc21b00520c4c101829a80af0ef4718831b00ab09a401440419806095406c8256803b010400e405180062202026c2bb0995012e00188730002204a024c0d300c9011e132829c802305ac00840438006206a020c0010069)) (q (ReplayFast.packedGroup 2 0xfc00e400b801a001c00a800b00220072005c00b001d003600080c30c1e002e000857700a2005403580010aca01e4058856f000e0034100820b111616ec1588e5f03b22e8c0058020800f0114000c0070002003e34b804a800300045e58034800f005c00080150aca15dc003801280130024000800e802b) (ReplayFast.packedGroup 1 0x600ec0038001002a271c006800b000a003c004804b06b211f400f400f8402))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27310 : (runProg 6 (evenMask 217) (s27310,get4 s27310 0) p27310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h60 h63 h64 h66 h89 h94 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u60 (R u57 Z3019 57) 60) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27310 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5079 u20 20) u26 26) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z894,Z7064,Z894,Z894⟩,(R u7 Z1990 7),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z5324 u26 26) u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z7334,Z1076,Z1076⟩,(R u60 Z2248 60),Z3661⟩,⟨⟨Z476,(R Z5494 u27 27),Z476,Z476⟩,⟨(R (R Z1390 u89 89) u92 92),Z7708,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u57 Z2518 57),(R (R Z4256 u26 26) u27 27)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6880,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R Z1817 u107 107),(R (R Z2713 u100 100) u124 124),(R (R Z4763 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5099 u20 20) u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z7120,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,Z2024,Z3322⟩,⟨⟨(R u71 Z325 71),(R Z5374 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7457,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z3990 u12 12) u27 27)⟩,⟨⟨Z520,(R Z5754 u107 107),Z520,Z520⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7778,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2596,(R Z4300 u26 26)⟩,⟨⟨(R u7 Z713 7),Z6900,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u36 Z1834 36),(R (R Z2767 u118 118) u125 125),(R (R Z4807 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5184 u20 20),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,Z7195,Z1002,Z1002⟩,(R Z2082 u100 100),Z3390⟩,⟨⟨(R u7 Z341 7),(R Z5394 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z7481,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u63 Z2409 63),Z4056⟩,⟨⟨Z590,(R Z5796 u107 107),Z590,Z590⟩,⟨(R u1 Z1672 1),Z7813,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2645,Z4540⟩,⟨⟨(R u71 Z749 71),Z6941,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1905,Z2857,(R (R Z4870 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5272,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z7267,Z1049,Z1049⟩,Z2164,Z3501⟩,⟨⟨(R u1 Z389 1),(R Z5427 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z7638,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z4156 u20 20) u107 107)⟩,⟨⟨Z632,Z6848,Z632,Z632⟩,⟨Z1743,Z7851,Z1743,Z1743⟩,Z2664,Z4640⟩,⟨⟨(R Z810 u96 96),Z7005,(R Z810 u96 96),(R Z810 u96 96)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4944 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5083 u20 20) u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z901,Z7073,Z901,Z901⟩,(R u7 Z1996 7),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z309 7),(R Z5334 u26 26),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z7368,Z1088,Z1088⟩,(R u60 (R u36 Z2256 36) 60),Z3756⟩,⟨⟨Z485,(R Z5503 u27 27),Z485,Z485⟩,⟨Z1461,Z7717,Z1461,Z1461⟩,(R u121 Z2542 121),(R Z4276 u26 26)⟩,⟨⟨Z679,Z6887,Z679,Z679⟩,(R u36 Z1822 36),Z2719,(R Z4774 u12 12)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z5148 u20 20) u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z948,Z7126,Z948,Z948⟩,Z2045,Z3355⟩,⟨⟨(R u71 Z329 71),(R Z5378 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z7463,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2334,(R Z4010 u12 12)⟩,⟨⟨Z540,Z5761,Z540,Z540⟩,⟨(R (R Z1602 u96 96) u127 127),Z7791,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R Z2610 u122 122),(R (R Z4334 u27 27) u107 107)⟩,⟨⟨(R u7 Z720 7),Z6912,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z1838 36),Z2825,(R Z4849 u12 12)⟩⟩,⟨⟨⟨Z184,(R Z5201 u26 26),Z184,Z184⟩,⟨Z1009,Z7200,Z1009,Z1009⟩,(R u57 Z2095 57),Z3427⟩,⟨⟨(R u71 Z361 71),(R Z5403 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z7485,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2431,Z4092⟩,⟨⟨(R Z596 u92 92),(R Z5802 u107 107),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1695 65),Z7828,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2649,Z4570⟩,⟨⟨(R Z780 u12 12),Z6971,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1919,(R Z2872 u127 127),(R Z4878 u12 12)⟩⟩,⟨⟨⟨Z268,Z5286,Z268,Z268⟩,⟨Z1054,Z7285,Z1054,Z1054⟩,(R (R Z2183 u110 110) u122 122),Z3519⟩,⟨⟨(R u65 Z422 65),(R (R Z5464 u27 27) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),Z7658,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u128 Z2486 128),(R Z4172 u20 20)⟩,⟨⟨Z641,Z6854,Z641,Z641⟩,(R (R Z1760 u66 66) u100 100),(R u60 Z2668 60),(R (R Z4736 u12 12) u27 27)⟩,⟨⟨(R u1 Z823 1),Z7023,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1957,Z2910,(R Z4948 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5091 u20 20) u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z911 u66 66),Z7077,(R Z911 u66 66),(R Z911 u66 66)⟩,(R u71 Z2012 71),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z316 7),(R Z5363 u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z7433,Z1103,Z1103⟩,(R (R Z2291 u107 107) u124 124),Z3854⟩,⟨⟨(R Z491 u66 66),Z5710,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7727,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2550 121),(R Z4284 u26 26)⟩,⟨⟨(R Z699 u94 94),Z6892,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u36 Z1826 36),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z4790 u12 12) u26 26) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5158 u20 20) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z964,Z7157,Z964,Z964⟩,Z2070,Z3375⟩,⟨⟨(R u71 Z333 71),(R (R Z5384 u26 26) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z7467,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2344 u110 110) u125 125),(R Z4020 u12 12)⟩,⟨⟨Z573,Z5774,Z573,Z573⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7799,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2619,Z4380⟩,⟨⟨(R u71 Z733 71),Z6926,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1894,(R u63 Z2836 63),(R Z4860 u12 12)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z5208 u27 27),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R Z1018 u92 92),Z7240,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u121 Z2126 121),Z3445⟩,⟨⟨(R u71 Z365 71),(R Z5409 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1197 32),Z7561,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2451 u127 127),Z4108⟩,⟨⟨Z609,Z5818,Z609,Z609⟩,⟨(R u65 Z1703 65),Z7837,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2656,(R Z4600 u107 107)⟩,⟨⟨Z795,Z6981,Z795,Z795⟩,Z1923,(R Z2876 u127 127),(R (R Z4905 u20 20) u26 26)⟩⟩,⟨⟨⟨Z287,(R (R Z5316 u26 26) u27 27),Z287,Z287⟩,⟨Z1062,Z7290,Z1062,Z1062⟩,Z2194,Z3545⟩,⟨⟨(R Z436 u89 89),(R Z5468 u27 27),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z7683,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,(R u128 Z2497 128),(R Z4190 u26 26)⟩,⟨⟨Z649,Z6861,Z649,Z649⟩,Z1765,(R u60 Z2677 60),(R (R (R Z4753 u12 12) u20 20) u27 27)⟩,⟨⟨(R u65 Z849 65),Z7032,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1974 u110 110) u118 118),Z2914,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5095 u20 20) u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z916 u66 66),Z7107,(R Z916 u66 66),(R Z916 u66 66)⟩,(R u71 Z2019 71),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u71 Z320 71),(R Z5367 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z7440,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2295,(R (R Z3980 u12 12) u20 20)⟩,⟨⟨(R Z515 u12 12),Z5729,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7769,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4294 u26 26)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6896,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u36 Z1830 36),Z2758,(R (R Z4796 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5167 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z7168,Z969,Z969⟩,(R Z2077 u100 100),Z3384⟩,⟨⟨(R u7 Z337 7),(R Z5390 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z7473,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,(R Z4036 u12 12)⟩,⟨⟨Z581,(R Z5790 u107 107),Z581,Z581⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z7809,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,Z2640,Z4404⟩,⟨⟨(R u71 Z742 71),Z6937,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1899,Z2848,(R Z4864 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5231,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z7246,Z1023,Z1023⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3470⟩,⟨⟨(R u71 Z369 71),(R Z5423 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1215,Z7630,Z1215,Z1215⟩,Z2459,(R Z4136 u20 20)⟩,⟨⟨Z626,Z5854,Z626,Z626⟩,⟨(R u36 Z1723 36),Z7844,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2660,Z4628⟩,⟨⟨(R Z805 u96 96),Z6987,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1931,Z2885,(R (R Z4937 u26 26) u27 27)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z5320 u26 26) u27 27),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1072,Z7300,Z1072,Z1072⟩,Z2242,Z3645⟩,⟨⟨Z469,(R (R Z5474 u27 27) u107 107),Z469,Z469⟩,⟨Z1386,Z7702,Z1386,Z1386⟩,(R Z2502 u110 110),Z4224⟩,⟨⟨Z653,Z6874,Z653,Z653⟩,(R (R Z1813 u100 100) u107 107),Z2693,(R (R (R Z4759 u12 12) u20 20) u107 107)⟩,⟨⟨Z864,Z7059,Z864,Z864⟩,(R u7 Z1981 7),(R u128 Z2924 128),(R (R (R Z5073 u20 20) u26 26) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5080 u20 20) u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z7066,Z895,Z895⟩,(R u7 Z1992 7),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z305 7),(R Z5330 u26 26),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z7349,Z1077,Z1077⟩,(R u60 (R u36 Z2250 36) 60),Z3663⟩,⟨⟨Z478,(R Z5495 u27 27),Z478,Z478⟩,⟨(R (R Z1391 u89 89) u92 92),Z7713,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u121 Z2535 121),(R Z4260 u26 26)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6884,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u36 Z1819 36),(R (R Z2716 u100 100) u124 124),(R (R Z4764 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5138 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u27 27),Z7121,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2030,Z3326⟩,⟨⟨(R u71 Z326 71),(R Z5375 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z7458,Z1129,Z1129⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z3992 u12 12) u27 27)⟩,⟨⟨Z522,(R Z5755 u107 107),Z522,Z522⟩,⟨Z1590,Z7780,Z1590,Z1590⟩,Z2602,(R Z4302 u26 26)⟩,⟨⟨(R u7 Z714 7),Z6906,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u36 Z1835 36),(R (R Z2769 u118 118) u125 125),(R (R Z4810 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5193 u26 26) u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,Z7197,Z1003,Z1003⟩,Z2083,Z3422⟩,⟨⟨(R u7 Z342 7),(R Z5397 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z7482,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u63 Z2411 63),(R Z4060 u26 26)⟩,⟨⟨(R Z593 u92 92),(R Z5797 u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1689 65),Z7823,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2646,(R Z4554 u107 107)⟩,⟨⟨(R u71 Z751 71),Z6942,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1909,Z2858,(R (R Z4871 u12 12) u107 107)⟩⟩,⟨⟨⟨Z247,(R Z5277 u107 107),Z247,Z247⟩,⟨Z1050,Z7271,Z1050,Z1050⟩,Z2166,Z3503⟩,⟨⟨(R u1 Z398 1),(R Z5454 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),Z7639,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4160 u20 20)⟩,⟨⟨Z635,Z6849,Z635,Z635⟩,Z1744,Z2665,Z4675⟩,⟨⟨Z811,Z7007,Z811,Z811⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z2903 u64 64) u184 184),(R Z4945 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5084 u20 20) u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z903,Z7074,Z903,Z903⟩,(R u7 Z1997 7),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R u7 Z312 7),(R Z5335 u26 26),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7392,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u60 (R u36 Z2259 36) 60),Z3823⟩,⟨⟨(R Z487 u66 66),(R Z5542 u107 107),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7719,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2544 121),(R (R Z4277 u26 26) u107 107)⟩,⟨⟨Z680,Z6888,Z680,Z680⟩,(R u36 Z1823 36),Z2735,(R (R Z4775 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5150 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,Z7127,Z952,Z952⟩,(R u36 Z2047 36),Z3357⟩,⟨⟨(R u71 Z330 71),(R Z5379 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z7464,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2336,(R (R Z4014 u12 12) u107 107)⟩,⟨⟨(R Z541 u107 107),Z5768,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7792,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4336 u27 27) u107 107)⟩,⟨⟨(R u7 Z722 7),Z6920,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,Z2826,(R Z4852 u12 12)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5202 u26 26),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1012,Z7201,Z1012,Z1012⟩,(R u121 Z2115 121),Z3428⟩,⟨⟨(R u71 Z362 71),(R Z5404 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z7508,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2448 u107 107) u127 127),Z4096⟩,⟨⟨(R Z597 u92 92),(R Z5804 u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1698 65),Z7829,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2651,Z4571⟩,⟨⟨Z785,Z6973,Z785,Z785⟩,Z1920,(R Z2873 u127 127),(R Z4886 u12 12)⟩⟩,⟨⟨⟨Z269,Z5287,Z269,Z269⟩,⟨Z1056,Z7286,Z1056,Z1056⟩,(R (R Z2185 u110 110) u122 122),Z3521⟩,⟨⟨(R u65 Z424 65),(R Z5465 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1234 u96 96),Z7668,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2487,(R Z4176 u20 20)⟩,⟨⟨Z644,Z6856,Z644,Z644⟩,(R (R Z1761 u66 66) u100 100),(R u36 Z2669 36),(R Z4745 u12 12)⟩,⟨⟨(R u65 Z840 65),Z7029,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1963,Z2911,(R Z4949 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5092 u20 20) u27 27),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u66 66),Z7078,(R Z913 u66 66),(R Z913 u66 66)⟩,(R u71 Z2013 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z317 7),(R (R Z5364 u26 26) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z7435,Z1105,Z1105⟩,(R (R (R Z2292 u100 100) u107 107) u124 124),Z3866⟩,⟨⟨(R Z492 u66 66),Z5714,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1487,Z7728,Z1487,Z1487⟩,(R u121 Z2551 121),(R Z4286 u26 26)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6893,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u36 Z1827 36),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4793 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5159 u20 20) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z966,Z7164,Z966,Z966⟩,Z2071,Z3376⟩,⟨⟨Z334,(R (R Z5385 u26 26) u107 107),Z334,Z334⟩,⟨(R u7 Z1146 7),Z7469,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2345 u110 110) u125 125),(R Z4024 u12 12)⟩,⟨⟨Z574,Z5776,Z574,Z574⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7801,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2620,Z4392⟩,⟨⟨(R u71 Z736 71),Z6928,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1895,Z2838,(R Z4861 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5212 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1020 u92 92),Z7241,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u121 Z2128 121),Z3446⟩,⟨⟨(R u71 Z366 71),(R Z5412 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,Z7563,Z1198,Z1198⟩,(R (R Z2452 u107 107) u127 127),(R Z4124 u20 20)⟩,⟨⟨Z615,Z5820,Z615,Z615⟩,⟨(R u65 Z1704 65),Z7838,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2657,(R Z4602 u107 107)⟩,⟨⟨Z797,Z6983,Z797,Z797⟩,Z1924,(R Z2877 u127 127),(R (R Z4906 u20 20) u27 27)⟩⟩,⟨⟨⟨Z288,(R (R Z5317 u26 26) u27 27),Z288,Z288⟩,⟨Z1064,Z7295,Z1064,Z1064⟩,Z2198,Z3546⟩,⟨⟨Z440,(R Z5469 u27 27),Z440,Z440⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7684,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2498,(R Z4192 u26 26)⟩,⟨⟨Z650,Z6864,Z650,Z650⟩,(R u36 Z1773 36),(R u36 Z2678 36),(R (R Z4754 u12 12) u20 20)⟩,⟨⟨(R u65 Z853 65),Z7033,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1975 u110 110) u118 118),(R u128 Z2921 128),(R (R Z5058 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5096 u20 20) u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z7111,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,(R u71 Z2021 71),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R u71 Z321 71),(R Z5368 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7441,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2310,(R Z3984 u12 12)⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5734,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7771,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4295 u26 26)⟩,⟨⟨Z705,Z6897,Z705,Z705⟩,(R u36 Z1831 36),Z2761,(R (R Z4799 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5168 u20 20),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z997,Z7179,Z997,Z997⟩,(R Z2078 u100 100),Z3385⟩,⟨⟨(R u7 Z338 7),(R Z5391 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z7477,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2402,(R Z4038 u12 12)⟩,⟨⟨Z583,(R Z5791 u107 107),Z583,Z583⟩,⟨Z1659,Z7810,Z1659,Z1659⟩,Z2642,Z4408⟩,⟨⟨(R u71 Z745 71),Z6938,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1900,Z2852,(R Z4865 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5263,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z7247,Z1032,Z1032⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3491⟩,⟨⟨(R u71 Z370 71),(R Z5424 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,Z7634,Z1221,Z1221⟩,Z2461,(R Z4148 u20 20)⟩,⟨⟨Z628,Z5857,Z628,Z628⟩,⟨(R u36 Z1724 36),Z7845,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2661,Z4631⟩,⟨⟨(R Z807 u96 96),Z6988,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1937,Z2888,(R Z4941 u26 26)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z5321 u26 26) u27 27),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1073,Z7301,Z1073,Z1073⟩,Z2243,Z3647⟩,⟨⟨Z470,(R (R Z5475 u27 27) u107 107),Z470,Z470⟩,⟨Z1387,Z7703,Z1387,Z1387⟩,Z2507,(R (R Z4253 u26 26) u27 27)⟩,⟨⟨Z654,Z6876,Z654,Z654⟩,(R Z1814 u100 100),Z2696,(R (R Z4760 u12 12) u20 20)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z7061,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R u7 Z1984 7),(R Z2927 u118 118),(R (R Z5074 u20 20) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5081 u20 20) u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z7070,Z897,Z897⟩,(R u7 Z1993 7),(R u121 Z2961 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z5331 u26 26) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z7366,Z1079,Z1079⟩,(R u36 Z2253 36),Z3668⟩,⟨⟨Z479,(R Z5496 u27 27),Z479,Z479⟩,⟨(R Z1393 u89 89),Z7714,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u121 Z2538 121),(R Z4272 u26 26)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6885,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u36 Z1820 36),(R (R Z2717 u100 100) u124 124),(R (R Z4765 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5142 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z7123,Z945,Z945⟩,(R u36 Z2041 36),Z3351⟩,⟨⟨(R u71 Z327 71),(R Z5376 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z7459,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2321 u61 61) u173 173),(R Z3996 u12 12)⟩,⟨⟨Z525,(R Z5757 u107 107),Z525,Z525⟩,⟨Z1591,Z7783,Z1591,Z1591⟩,(R (R Z2607 u118 118) u122 122),(R Z4304 u26 26)⟩,⟨⟨(R u7 Z716 7),Z6909,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u36 Z1836 36),(R (R Z2770 u118 118) u125 125),(R Z4816 u12 12)⟩⟩,⟨⟨⟨Z141,(R Z5198 u26 26),Z141,Z141⟩,⟨Z1006,Z7198,Z1006,Z1006⟩,(R u57 Z2086 57),Z3424⟩,⟨⟨(R u7 Z343 7),(R Z5398 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z7483,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u63 Z2413 63),Z4068⟩,⟨⟨Z594,(R Z5798 u107 107),Z594,Z594⟩,⟨(R u65 Z1692 65),Z7825,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2647,(R Z4556 u107 107)⟩,⟨⟨Z758,Z6944,Z758,Z758⟩,Z1911,Z2863,(R (R Z4873 u12 12) u107 107)⟩⟩,⟨⟨⟨Z265,(R Z5279 u107 107),Z265,Z265⟩,⟨Z1051,Z7277,Z1051,Z1051⟩,Z2171,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z5456 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1231,Z7654,Z1231,Z1231⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4168 u20 20)⟩,⟨⟨Z637,Z6851,Z637,Z637⟩,Z1746,Z2666,Z4700⟩,⟨⟨(R u1 Z814 1),Z7017,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1951,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4946 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5085 u20 20) u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z7075,Z905,Z905⟩,(R u71 Z2007 71),(R u60 (R u28 Z3091 28) 60)⟩,⟨⟨(R u7 Z314 7),(R Z5336 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7393,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2281,Z3824⟩,⟨⟨(R Z488 u66 66),Z5544,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7723,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2547 121),(R (R Z4278 u26 26) u107 107)⟩,⟨⟨Z683,Z6889,Z683,Z683⟩,(R u36 Z1824 36),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z4784 u12 12) u26 26) u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5151 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z7145,Z958,Z958⟩,Z2058,Z3372⟩,⟨⟨(R u71 Z331 71),(R (R Z5382 u26 26) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z7465,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2339,(R (R Z4016 u12 12) u107 107)⟩,⟨⟨(R Z544 u107 107),Z5770,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7793,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R (R Z2612 u118 118) u122 122),(R Z4346 u27 27)⟩,⟨⟨(R u7 Z723 7),Z6923,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1879,(R u63 Z2827 63),(R Z4856 u12 12)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z5203 u26 26),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1015,Z7227,Z1015,Z1015⟩,(R u121 Z2117 121),Z3430⟩,⟨⟨(R u71 Z363 71),(R Z5405 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,Z7518,Z1177,Z1177⟩,(R Z2449 u107 107),Z4103⟩,⟨⟨(R Z598 u92 92),(R Z5808 u107 107),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1700 65),Z7830,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2652,(R Z4596 u107 107)⟩,⟨⟨Z788,Z6976,Z788,Z788⟩,Z1921,Z2874,(R Z4889 u12 12)⟩⟩,⟨⟨⟨Z270,Z5293,Z270,Z270⟩,⟨Z1058,Z7287,Z1058,Z1058⟩,(R (R Z2187 u110 110) u122 122),Z3522⟩,⟨⟨(R u65 Z428 65),(R Z5466 u27 27),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z7672,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,(R u128 Z2488 128),(R Z4179 u20 20)⟩,⟨⟨Z646,Z6858,Z646,Z646⟩,(R (R Z1762 u66 66) u100 100),(R u60 Z2671 60),(R Z4748 u12 12)⟩,⟨⟨(R u65 Z843 65),Z7030,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1971 u110 110) u118 118),(R u128 Z2912 128),(R Z4956 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5093 u20 20) u27 27) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z914 u66 66),Z7079,(R Z914 u66 66),(R Z914 u66 66)⟩,(R u71 Z2016 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z318 71),(R Z5365 u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z7436,Z1108,Z1108⟩,(R (R (R Z2293 u100 100) u107 107) u124 124),Z3868⟩,⟨⟨Z493,(R Z5717 u107 107),Z493,Z493⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7729,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2560,(R Z4290 u26 26)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6894,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u36 Z1828 36),(R (R Z2745 u61 61) u181 181),(R (R Z4794 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5160 u20 20) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,Z7166,Z967,Z967⟩,Z2072,Z3378⟩,⟨⟨(R u7 Z335 7),(R (R Z5386 u26 26) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z7470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2346 u110 110) u125 125),(R Z4028 u12 12)⟩,⟨⟨Z577,Z5779,Z577,Z577⟩,⟨(R u32 Z1614 32),Z7802,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2623,Z4400⟩,⟨⟨(R u71 Z739 71),Z6934,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1897,(R u63 Z2839 63),(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5229,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1021 u92 92),Z7243,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2131 u107 107),Z3447⟩,⟨⟨(R u71 Z367 71),(R Z5421 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),Z7627,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2453 u107 107) u127 127),(R (R Z4128 u20 20) u26 26)⟩,⟨⟨Z620,Z5823,Z620,Z620⟩,⟨Z1706,Z7839,Z1706,Z1706⟩,Z2658,(R Z4603 u107 107)⟩,⟨⟨Z799,Z6984,Z799,Z799⟩,Z1925,Z2878,(R Z4907 u20 20)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5318 u26 26) u27 27) u107 107),Z289,Z289⟩,⟨Z1067,Z7296,Z1067,Z1067⟩,Z2207,Z3613⟩,⟨⟨Z458,(R Z5470 u27 27),Z458,Z458⟩,⟨Z1384,Z7700,Z1384,Z1384⟩,(R u128 Z2499 128),Z4200⟩,⟨⟨Z651,Z6865,Z651,Z651⟩,Z1791,(R u60 (R u36 Z2680 36) 60),(R (R Z4757 u12 12) u20 20)⟩,⟨⟨(R u65 Z856 65),Z7042,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1976 u110 110) u118 118),(R u128 Z2922 128),(R Z5059 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5097 u20 20) u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z7117,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2022 71),Z3318⟩,⟨⟨(R u71 Z322 71),(R Z5369 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7443,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z3986 u12 12) u26 26)⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5744,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7772,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4296 u26 26)⟩,⟨⟨(R u7 Z707 7),Z6898,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1832 36),Z2764,(R (R Z4803 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5172 u20 20),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z7185,Z999,Z999⟩,(R Z2079 u100 100),Z3386⟩,⟨⟨(R u7 Z339 7),(R Z5392 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z7479,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u63 Z2404 63),(R Z4040 u12 12)⟩,⟨⟨Z585,(R Z5792 u107 107),Z585,Z585⟩,⟨(R u1 Z1663 1),Z7811,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2643,Z4522⟩,⟨⟨(R u71 Z746 71),Z6939,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1902,Z2854,(R (R Z4868 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5268 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z7262,Z1044,Z1044⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3498⟩,⟨⟨Z386,(R Z5425 u27 27),Z386,Z386⟩,⟨Z1224,Z7635,Z1224,Z1224⟩,Z2463,(R Z4152 u20 20)⟩,⟨⟨Z629,Z6713,Z629,Z629⟩,⟨(R u36 Z1726 36),Z7849,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2662,Z4632⟩,⟨⟨(R Z808 u96 96),Z6990,(R Z808 u96 96),(R Z808 u96 96)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z2897,(R Z4942 u26 26)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z5322 u26 26) u27 27),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1074,Z7303,Z1074,Z1074⟩,(R u36 Z2244 36),Z3649⟩,⟨⟨Z472,(R Z5482 u27 27),Z472,Z472⟩,⟨(R (R Z1388 u89 89) u92 92),Z7704,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u57 Z2509 57),(R (R Z4254 u26 26) u27 27)⟩,⟨⟨Z657,Z6878,Z657,Z657⟩,(R (R Z1815 u100 100) u107 107),Z2699,(R (R Z4761 u12 12) u20 20)⟩,⟨⟨Z891,Z7062,Z891,Z891⟩,(R u7 Z1986 7),(R u57 Z2945 57),(R (R Z5077 u20 20) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5082 u20 20) u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,Z7071,Z899,Z899⟩,(R u7 Z1995 7),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z308 7),(R Z5333 u26 26),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z7367,Z1082,Z1082⟩,(R u60 Z2254 60),Z3670⟩,⟨⟨Z482,(R Z5499 u27 27),Z482,Z482⟩,⟨Z1447,Z7715,Z1447,Z1447⟩,(R u121 Z2541 121),(R Z4274 u26 26)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6886,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u36 Z1821 36),(R (R Z2718 u100 100) u124 124),(R (R Z4769 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5143 u20 20),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z7124,Z947,Z947⟩,(R u36 Z2042 36),Z3353⟩,⟨⟨(R u71 Z328 71),(R Z5377 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z7460,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2332,(R Z4008 u12 12)⟩,⟨⟨Z531,(R Z5758 u107 107),Z531,Z531⟩,⟨(R (R Z1601 u96 96) u127 127),Z7787,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2608 u118 118) u122 122),(R Z4330 u27 27)⟩,⟨⟨(R u7 Z719 7),Z6911,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u36 Z1837 36),(R Z2771 u125 125),(R (R Z4817 u12 12) u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5199 u26 26) u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1008,Z7199,Z1008,Z1008⟩,(R u57 Z2089 57),Z3425⟩,⟨⟨(R u7 Z344 7),(R Z5399 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z7484,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2429,Z4080⟩,⟨⟨(R Z595 u92 92),(R Z5799 u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1694 65),Z7827,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2648,Z4564⟩,⟨⟨(R u32 Z774 32),Z6955,(R u32 Z774 32),(R u32 Z774 32)⟩,Z1914,Z2864,(R Z4876 u12 12)⟩⟩,⟨⟨⟨Z267,(R Z5280 u107 107),Z267,Z267⟩,⟨Z1053,Z7278,Z1053,Z1053⟩,Z2177,Z3506⟩,⟨⟨(R u65 Z418 65),(R Z5458 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),Z7656,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2485,(R Z4171 u20 20)⟩,⟨⟨Z638,Z6852,Z638,Z638⟩,Z1755,Z2667,(R (R Z4733 u12 12) u20 20)⟩,⟨⟨(R u1 Z817 1),Z7021,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1954,(R u128 Z2909 128),(R Z4947 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5088 u20 20) u27 27),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z7076,Z908,Z908⟩,(R u71 Z2010 71),(R (R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u7 Z315 7),(R Z5337 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7423,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3825⟩,⟨⟨(R Z490 u66 66),(R Z5552 u107 107),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7726,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2548 121),(R (R Z4280 u26 26) u107 107)⟩,⟨⟨Z689,Z6890,Z689,Z689⟩,(R u36 Z1825 36),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4785 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5152 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,Z7153,Z961,Z961⟩,Z2059,Z3373⟩,⟨⟨(R u71 Z332 71),(R (R Z5383 u26 26) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z7466,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2342 u110 110) u125 125),(R Z4018 u12 12)⟩,⟨⟨(R Z545 u107 107),Z5771,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1605 u127 127),Z7798,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2613,(R Z4356 u27 27)⟩,⟨⟨(R u7 Z725 7),Z6925,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1893,(R u63 Z2830 63),(R (R Z4859 u12 12) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z5204 u26 26),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z1017 u92 92),Z7237,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u121 Z2119 121),Z3443⟩,⟨⟨(R u71 Z364 71),(R Z5408 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z7535,Z1182,Z1182⟩,(R (R Z2450 u107 107) u127 127),Z4104⟩,⟨⟨Z599,Z5817,Z599,Z599⟩,⟨(R u65 Z1701 65),Z7831,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2655,(R Z4598 u107 107)⟩,⟨⟨Z791,Z6978,Z791,Z791⟩,Z1922,(R Z2875 u127 127),(R Z4891 u12 12)⟩⟩,⟨⟨⟨Z271,Z5298,Z271,Z271⟩,⟨Z1060,Z7289,Z1060,Z1060⟩,(R (R Z2188 u110 110) u122 122),Z3524⟩,⟨⟨(R u65 Z431 65),(R Z5467 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z7682,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,Z2489,(R Z4189 u26 26)⟩,⟨⟨Z647,Z6859,Z647,Z647⟩,(R (R Z1764 u66 66) u100 100),(R u60 (R u36 Z2674 36) 60),(R (R (R Z4752 u12 12) u20 20) u26 26)⟩,⟨⟨(R u65 Z847 65),Z7031,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1973 u118 118),(R u128 Z2913 128),(R Z4960 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5094 u20 20) u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u66 66),Z7080,(R Z915 u66 66),(R Z915 u66 66)⟩,(R u71 Z2018 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z319 71),(R Z5366 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z7437,Z1114,Z1114⟩,(R (R Z2294 u100 100) u124 124),(R (R Z3978 u12 12) u20 20)⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5728,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7730,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4292 u26 26)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6895,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u36 Z1829 36),Z2757,(R (R Z4795 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5165 u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,Z7167,Z968,Z968⟩,Z2076,Z3382⟩,⟨⟨(R u7 Z336 7),(R (R Z5387 u26 26) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z7471,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2347 u125 125),(R Z4030 u12 12)⟩,⟨⟨Z579,Z5780,Z579,Z579⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7808,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2632,Z4403⟩,⟨⟨(R u71 Z740 71),Z6935,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1898,(R u63 Z2840 63),(R Z4863 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5230,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1022 u92 92),Z7244,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2151,Z3449⟩,⟨⟨(R u71 Z368 71),(R (R Z5422 u27 27) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z7628,Z1212,Z1212⟩,Z2454,(R (R Z4130 u20 20) u27 27)⟩,⟨⟨Z625,Z5838,Z625,Z625⟩,⟨Z1712,Z7843,Z1712,Z1712⟩,Z2659,Z4624⟩,⟨⟨Z802,Z6985,Z802,Z802⟩,Z1928,Z2884,(R Z4921 u26 26)⟩⟩,⟨⟨⟨Z293,(R (R Z5319 u26 26) u27 27),Z293,Z293⟩,⟨Z1070,Z7298,Z1070,Z1070⟩,(R (R Z2210 u59 59) u171 171),Z3644⟩,⟨⟨Z467,(R (R Z5473 u27 27) u107 107),Z467,Z467⟩,⟨Z1385,Z7701,Z1385,Z1385⟩,(R u128 Z2500 128),(R Z4220 u107 107)⟩,⟨⟨Z652,Z6867,Z652,Z652⟩,Z1803,(R u60 (R u36 Z2683 36) 60),(R (R Z4758 u12 12) u20 20)⟩,⟨⟨(R Z859 u89 89),Z7056,(R Z859 u89 89),(R Z859 u89 89)⟩,Z1977,Z2923,(R Z5069 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5098 u20 20) u27 27),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z7119,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,(R u71 Z2023 71),Z3321⟩,⟨⟨(R u71 Z324 71),(R (R Z5373 u26 26) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7456,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z3988 u12 12) u26 26)⟩,⟨⟨(R Z519 u27 27),(R Z5753 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1553,Z7777,Z1553,Z1553⟩,Z2589,(R Z4298 u26 26)⟩,⟨⟨(R u7 Z710 7),Z6899,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u36 Z1833 36),(R (R Z2766 u118 118) u125 125),(R (R (R Z4804 u12 12) u27 27) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5180 u20 20),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z7191,Z1000,Z1000⟩,(R Z2081 u100 100),Z3388⟩,⟨⟨(R u7 Z340 7),(R Z5393 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z7480,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u63 Z2407 63),(R Z4052 u20 20)⟩,⟨⟨Z587,(R Z5793 u107 107),Z587,Z587⟩,⟨(R u1 Z1666 1),Z7812,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2644,Z4524⟩,⟨⟨(R u71 Z748 71),Z6940,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1903,Z2855,(R (R Z4869 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5270,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z7266,Z1046,Z1046⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3500⟩,⟨⟨Z387,(R Z5426 u27 27),Z387,Z387⟩,⟨Z1227,Z7636,Z1227,Z1227⟩,Z2472,(R (R Z4154 u20 20) u107 107)⟩,⟨⟨Z631,Z6790,Z631,Z631⟩,⟨Z1729,Z7850,Z1729,Z1729⟩,Z2663,Z4636⟩,⟨⟨(R Z809 u96 96),Z6991,(R Z809 u96 96),(R Z809 u96 96)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z4943 u26 26) u107 107)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z5323 u26 26) u27 27),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1075,Z7332,Z1075,Z1075⟩,(R u60 Z2245 60),Z3651⟩,⟨⟨Z473,(R Z5488 u27 27),Z473,Z473⟩,⟨(R (R Z1389 u89 89) u92 92),Z7707,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u57 Z2512 57),(R (R Z4255 u26 26) u27 27)⟩,⟨⟨Z663,Z6879,Z663,Z663⟩,(R (R Z1816 u100 100) u107 107),Z2705,(R (R Z4762 u12 12) u20 20)⟩,⟨⟨Z892,Z7063,Z892,Z892⟩,(R u7 Z1987 7),(R u57 Z2946 57),(R (R Z5078 u20 20) u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27310 ok27310)
