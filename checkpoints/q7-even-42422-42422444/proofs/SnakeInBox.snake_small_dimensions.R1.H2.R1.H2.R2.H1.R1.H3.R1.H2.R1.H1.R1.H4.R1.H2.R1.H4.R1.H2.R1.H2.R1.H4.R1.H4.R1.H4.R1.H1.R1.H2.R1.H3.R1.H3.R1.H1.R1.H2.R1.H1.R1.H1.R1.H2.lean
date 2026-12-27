import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39756 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117024658043895920) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 8486529193584326639668) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 1130494775330652172) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332567638062) (lf 82470352060438) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 614411) (lf 1026906483659063324) (lf 614411) (lf 614411)) (node (lf 97318121808009) (lf 9371981917422762115126) (lf 97318121808009) (lf 97318121808009)) (node (lf 5973385237) (lf 1103469879971020826) (lf 5973385237) (lf 5973385237)) (lf 2105589)) (node (node (lf 12147925139) (lf 7822338313941447966760) (lf 12147925139) (lf 12147925139)) (node (lf 131953274978448) (lf 963886874530332756) (lf 131953274978448) (lf 131953274978448)) (node (lf 630813) (lf 1130511269750145062) (lf 630813) (lf 630813)) (lf 3326235)) (node (node (lf 102265185861787) (lf 963864884297777196) (lf 102265185861787) (lf 102265185861787)) (node (lf 401441) (lf 8855464099248444571744) (lf 401441) (lf 401441)) (node (lf 1099004218327990436) (lf 138002266128458) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391851))) (node (node (node (lf 1335443) (lf 8486276978811053899804) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 8264979114614571089974) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388921925) (lf 1130525561656688652) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144045712696983758) (lf 8781623044573571514400) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 918828891648401540) (lf 8855473069064303984668) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129204227498147) (lf 1008908577555562554) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311441748119) (lf 1130522264061280282) (lf 119311441748119) (lf 119311441748119)) (lf 17249067249)) (node (node (lf 1237015) (lf 8855401018067335692328) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 8486529211176512684116) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162911) (lf 138000118448170) (lf 123710025162911) (lf 123710025162911)) (lf 3260715)) (node (node (lf 87971467575436) (lf 8412535051706494795828) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 9372063008604333998182) (lf 1613893) (lf 1613893)) (node (lf 127008761233574) (lf 138003608305758) (lf 127008761233574) (lf 127008761233574)) (lf 3424633))) (node (node (node (lf 11074084997) (lf 7896026204447548293148) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 8265096208204882935862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1130507970007253012) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 104460584615998) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 9150359772062875484200) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 9372026955618059157562) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769429) (lf 134700912476192) (lf 66526963769429) (lf 66526963769429)) (lf 3482023)) (node (node (lf 10805764245) (lf 9150611973642008690728) (lf 10805764245) (lf 10805764245)) (node (lf 34638576050203) (lf 1117010363385856086) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287299617) (lf 1103512762401538096) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 14966595743) (lf 8855355988668131672116) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1130494775062216712) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 7969786150348663422988) (lf 61030076604459) (lf 61030076604459)) (lf 1116978478555529244))) (node (node (node (lf 1630343) (lf 8412634117704157593628) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 1053942375477100598) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716465226540220432) (lf 1130493676490096662) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8523800663)) (node (node (lf 1543675923) (lf 7822239234749645635624) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 1080976068271882316) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 1103490771363348516) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 1035951066443415642) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 134703328591940) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 15100813469) (lf 8855401024664405458996) (lf 15100813469) (lf 15100813469)) (node (lf 127008023044291) (lf 1130525561388253192) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 693636811356061718) (lf 16175177901) (lf 16175177901)) (lf 963886877550231636)))) (node (node (node (node (lf 286731) (lf 7527028272577902870556) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 9371972909123995729972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385855918090) (lf 1103486371706159116) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203907735783) (lf 1071939182069088278) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 80999653353768227677749252) (lf 1116978477548650524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768366002312) (lf 9150666024534118629430) (lf 96768366002312) (lf 96768366002312)) (node (lf 1098997070630109380) (lf 1130494776270176282) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2089087)) (node (node (lf 117110136283283) (lf 8486421100596199784488) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 9150548947436481200212) (lf 3557187621) (lf 3557187621)) (node (lf 69825498701915) (lf 137999850012710) (lf 69825498701915) (lf 69825498701915)) (lf 3277089)) (node (node (lf 18143888236565) (lf 1116987273641672748) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 9150639026026098540640) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 134705073340496) (lf 61029942616135) (lf 61029942616135)) (lf 3285391))) (node (node (node (lf 1089541) (lf 7822230220953321111580) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 9150422830154240180278) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1130485979774369812) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 792724800862027814) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385035) (lf 9150638988642703196188) (lf 385035) (lf 385035)) (node (lf 128654404575394) (lf 1080966172667232314) (lf 128654404575394) (lf 128654404575394)) (node (lf 122609976631495) (lf 1130534358689366042) (lf 122609976631495) (lf 122609976631495)) (lf 17248952545)) (node (node (lf 10256777044239291965446) (lf 1026913080728829992) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282282134) (lf 8855473099850629562452) (lf 12282282134) (lf 12282282134)) (node (lf 140202699579551) (lf 134701583761450) (lf 140202699579551) (lf 140202699579551)) (lf 3440941)) (node (node (lf 2214846491) (lf 9150404814656219037748) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 1130480481410842632) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 8191029983444245594120) (lf 66527500755045) (lf 66527500755045)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 8633895967397272535068) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774371) (lf 9150539923744552026166) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449731143) (lf 134700107169812) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 972886377069412422) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 7822230227550390878248) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 8412670172889455689804) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101272279) (lf 1130525562998865952) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 14563942551) (lf 9371981909726180720680) (lf 14563942551) (lf 14563942551)) (node (lf 105015911211163) (lf 8634085150467459645526) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564909216) (lf 1130514569895690302) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3260743)) (node (node (lf 12819095703) (lf 8265096207105371308084) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1103486371437723656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 909804097522712588) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 963869285364187188))) (node (node (node (lf 9740061023700435124228) (lf 9371864809538799108124) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670245) (lf 8412724203990356328502) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 1130500273559961622) (lf 1728595) (lf 1728595)) (lf 8121032793)) (node (node (lf 10403094675) (lf 8412535045109425029160) (lf 10403094675) (lf 10403094675)) (node (lf 3288703017) (lf 8486511192379956658252) (lf 3288703017) (lf 3288703017)) (node (lf 6107521051) (lf 134701180911652) (lf 6107521051) (lf 6107521051)) (lf 3195157)) (node (node (lf 50031738724379) (lf 9150404810258172526636) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309471) (lf 1117018059967332442) (lf 105015911309471) (lf 105015911309471)) (node (lf 8634112179769926238370) (lf 138001997496390) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342687)) (node (node (lf 1335331) (lf 1026919677798596660) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 1130534357481406472) (lf 14564253833) (lf 14564253833)) (node (lf 8855504637150434525356) (lf 765694405394120726) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1144030862645379156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412471988117571960860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905424130211) (lf 8855491096656953032756) (lf 125905424130211) (lf 125905424130211)) (node (lf 129206375243971) (lf 1103490769752735756) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 891797395594592282) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112710479126669) (lf 8634085118581622439964) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827026571307) (lf 8486421110491804434490) (lf 58827026571307) (lf 58827026571307)) (node (lf 1098997070629994644) (lf 1130507970409906202) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1720444884563509310)) (node (node (lf 12147925125) (lf 8265096200508301541416) (lf 12147925125) (lf 12147925125)) (node (lf 134152566636692) (lf 1080980466318393428) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825364451415) (lf 137999850209318) (lf 69825364451415) (lf 69825364451415)) (lf 3260709)) (node (node (lf 18143888187405) (lf 8855491092258906521644) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 9150621013826612281444) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 134706147213392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441009))) (node (node (node (lf 4630585349) (lf 8486313007608072929308) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 918834385582129206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713499443340) (lf 1103472078591655956) (lf 112713499443340) (lf 112713499443340)) (node (lf 140753663541484) (lf 891809488611885104) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1302673) (lf 6641602578033813061672) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 8634103149472806371386) (lf 1417261) (lf 1417261)) (node (lf 999917878962176150) (lf 1103475377931894816) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195139)) (node (node (lf 14429642899) (lf 1144006672785293352) (lf 14429642899) (lf 14429642899)) (node (lf 450601) (lf 9150639019429028773972) (lf 450601) (lf 450601)) (node (lf 1144037465621381278) (lf 1130512369932877872) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391803)) (node (node (lf 4228112411) (lf 8264979113515059462196) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1130485978969063432) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 8191246156226359771144) (lf 66527500754985) (lf 66527500754985)) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 7527109337371195686940) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 8486466144289054965814) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040714443) (lf 1130525562193559572) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 972888576092667978) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 8412526037910170271784) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 9371900864724097204300) (lf 3288719403) (lf 3288719403)) (node (lf 16711885015) (lf 1103473179177041956) (lf 16711885015) (lf 16711885015)) (lf 3195149)) (node (node (lf 14563844233) (lf 9150666016837537234984) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 9371972927815693402198) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1130525565012131902) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 1318945) (lf 8855392017465150701620) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1130512367248523272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224435015574619766954) (lf 675621313334919188) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 837769590141796359))) (node (node (node (lf 1122437) (lf 8486457122796149047324) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 9371954895824997842998) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107619411) (lf 1130514567211335702) (lf 6107619411) (lf 6107619411)) (lf 140754200461528)) (node (node (lf 14161240211) (lf 9150404808059149271080) (lf 14161240211) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 8486529206778466173004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 745557) (lf 1130525563267301412) (lf 745557) (lf 745557)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 837764094731173932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 1144040757645852762) (lf 105015844192414) (lf 105015844192414)) (node (lf 1603338648727339044) (lf 134703462809670) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424613)) (node (node (lf 11208532131) (lf 1116991671688183860) (lf 11208532131) (lf 11208532131)) (node (lf 13289160840) (lf 1130485979237498892) (lf 13289160840) (lf 13289160840)) (node (lf 62129856929871) (lf 792716004769005590) (lf 62129856929871) (lf 62129856929871)) (lf 1035945568885194763)))) (node (node (node (node (lf 1597573) (lf 6641602571436743295004) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 9372062981116543303732) (lf 99517413531813) (lf 99517413531813)) (node (lf 128656686547147) (lf 134699570298892) (lf 128656686547147) (lf 128656686547147)) (node (lf 1144046262788374758) (lf 891800694129475616) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835717) (lf 8855464061865049227292) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 9150539925943575281722) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106488855) (lf 1130514567479771162) (lf 48934106488855) (lf 48934106488855)) (lf 1153061709118554302)) (node (node (lf 117108525670533) (lf 9150539916047970631720) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 8486511196778003169364) (lf 3691307031) (lf 3691307031)) (node (lf 105785658228184424664121374) (lf 1130511270018580522) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309863)) (node (node (lf 86322065875085) (lf 7527091336166825705524) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 8855491124144743727206) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 134704670769240) (lf 127008828350631) (lf 127008828350631)) (lf 3391859))) (node (node (node (lf 2483200005) (lf 9371756723147742019612) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 8633995060882726027318) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1103475377126588436) (lf 5436465227) (lf 5436465227)) (node (lf 140753663541424) (lf 999895880608383024) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1695903) (lf 8412490009113151242280) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 8855491099955487916090) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 1103489671583268896) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 100615985488019) (lf 8855446054063609479208) (lf 100615985488019) (lf 100615985488019)) (node (lf 991285) (lf 9372062998708729348180) (lf 991285) (lf 991285)) (node (lf 6510338129) (lf 1103500667773452336) (lf 6510338129) (lf 6510338129)) (lf 3440961)) (node (node (lf 6375858207) (lf 8265060178308352278580) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 1130491476527284232) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642281) (lf 675616916899020812) (lf 66528037642281) (lf 66528037642281)) (lf 3539327))) (node (node (node (lf 581639) (lf 8412553052910864777244) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 9371909859828724056118) (lf 2751782949) (lf 2751782949)) (node (lf 1071978770998051014) (lf 1130488178931875862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 999917870841004112) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 9150395800859894513704) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1008918473160212556) (lf 3154468903) (lf 3154468903)) (node (lf 1777877) (lf 1130500274499485732) (lf 1777877) (lf 1777877)) (lf 3326221)) (node (node (lf 118757994446996) (lf 7822230229749414133804) (lf 118757994446996) (lf 118757994446996)) (node (lf 4228309039) (lf 9150666042126304673878) (lf 4228309039) (lf 4228309039)) (node (lf 15772459235) (lf 134703328395332) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 10805829789) (lf 8265105214304626065460) (lf 10805829789) (lf 10805829789)) (node (lf 15503777987) (lf 137997836746760) (lf 15503777987) (lf 15503777987)) (node (lf 15906726093) (lf 7969786154746709934100) (lf 15906726093) (lf 15906726093)) (lf 102263641817146))) (node (node (node (lf 1384585) (lf 963856088204754972) (lf 1384585) (lf 1384585)) (node (lf 7046766601) (lf 9150611981338590085174) (lf 7046766601) (lf 7046766601)) (node (lf 14430134467) (lf 1130525562327777302) (lf 14430134467) (lf 14430134467)) (lf 2056427)) (node (node (lf 46732801122309) (lf 8486340035802906968104) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030800529) (lf 9150621000632472748108) (lf 132503030800529) (lf 132503030800529)) (node (lf 794701) (lf 1130534359360454692) (lf 794701) (lf 794701)) (lf 3162395)) (node (node (lf 102814874558611) (lf 954857685043019820) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019321196298398) (lf 1117024657037197402) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 125909316706469) (lf 138002265931850) (lf 125909316706469) (lf 125909316706469)) (lf 3424615)) (node (node (lf 15235080355) (lf 8634085131775761973300) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1130491476795719692) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 891795196571336726) (lf 61030076833871) (lf 61030076833871)) (lf 136348502523994))))) (node (node (node (node (node (lf 286725) (lf 6346436651858344083484) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 8634103146174271488052) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 1103475376589717516) (lf 58829979607107) (lf 58829979607107)) (node (lf 110621361578709332299202606) (lf 8191327228716233981974) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155085) (lf 1035913683048022044) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 8855491097756464660534) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311307530389) (lf 1130491477735243802) (lf 119311307530389) (lf 119311307530389)) (lf 2105581)) (node (node (lf 14295408787) (lf 918826689000734760) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 8265105231896812109908) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 1130512369261789222) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 102265051635858) (lf 8265105209906579554348) (lf 102265051635858) (lf 102265051635858)) (node (lf 175926021586976) (lf 9150612004428334268512) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074083391570215076) (lf 1130534361910591562) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441003))) (node (node (node (lf 1597587) (lf 8855211860285916020764) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 8486340043499488362550) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436448843) (lf 134699570495500) (lf 5436448843) (lf 5436448843)) (node (lf 1974385) (lf 765702103586127908) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453732493) (lf 9150620974244193681436) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129205167038635) (lf 1026922976333479994) (lf 129205167038635) (lf 129205167038635)) (node (lf 122610110881991) (lf 1130525562596212762) (lf 122610110881991) (lf 122610110881991)) (lf 17249067233)) (node (node (lf 10256632915856606773254) (lf 9150548923247225389096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104465886920854) (lf 8855464092651374805076) (lf 104465886920854) (lf 104465886920854)) (node (lf 140202833862863) (lf 1103500667370799146) (lf 140202833862863) (lf 140202833862863)) (lf 3326251)) (node (node (lf 86321998758028) (lf 8486322028001467220020) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 9150666053121420951658) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387475110) (lf 1130534363252768862) (lf 130857387475110) (lf 130857387475110)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 819740900128636956) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 8412670160794827784246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 972881980096708670) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 9371720700947792756776) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 9372062984415078187066) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709622509781) (lf 137999447359520) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 10134659209) (lf 8634112146776456478760) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629418) (lf 1144031961552732246) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025179297) (lf 1130534360165761072) (lf 123710025179297) (lf 123710025179297)) (lf 3162439)) (node (node (lf 10671579287) (lf 9150503893848021368884) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 1103475376321282056) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 792710507210866700) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954855489039663144))) (node (node (node (lf 1122313) (lf 8486421093999130017820) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 1080963973643976758) (lf 2751782921) (lf 2751782921)) (node (lf 101553901350691461298487312) (lf 1130494776001740822) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523800631)) (node (node (lf 1812111379) (lf 7896026211044618059816) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1117004865827717196) (lf 7449600047) (lf 7449600047)) (node (lf 2040025) (lf 1130512369127571492) (lf 2040025) (lf 2040025)) (lf 3293455)) (node (node (lf 32437673631771) (lf 9371756731943835041836) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705567) (lf 1053965465221333082) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (lf 3162463)) (node (node (lf 123705863938193) (lf 9150548929844295155764) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 134699302060040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 693636812966674454) (lf 15906676941) (lf 15906676941)) (lf 1008922873824018516)))) (node (node (node (node (lf 286739) (lf 7822176177757792567324) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8634112153373526245428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1130507969470382092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 720660609754202138) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000833945388945089052676) (lf 1144000075715526684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768365985928) (lf 9372026953419035902006) (lf 96768365985928) (lf 96768365985928)) (node (lf 1098997070630109332) (lf 1103475377529241626) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 69826438225983)) (node (node (lf 10537312389) (lf 9150503887250951602216) (lf 10537312389) (lf 10537312389)) (node (lf 3557072917) (lf 1008922871206723668) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701911) (lf 1103500667102363686) (lf 69825498701911) (lf 69825498701911)) (lf 3293473)) (node (node (lf 18143888236557) (lf 9150593961442522431532) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 9150666047623862812768) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 138003608223824) (lf 61029942616103) (lf 61029942616103)) (lf 3309935))) (node (node (node (lf 872488965) (lf 810733700873879580) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 9371783759039157452854) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436448781) (lf 1130488178797658132) (lf 5436448781) (lf 5436448781)) (node (lf 62129454063665) (lf 8191327237512327004198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 647199) (lf 9371999917527620468764) (lf 647199) (lf 647199)) (node (lf 128655344107691) (lf 1116994970223067194) (lf 128655344107691) (lf 128655344107691)) (node (lf 118211661586583) (lf 1103472079396962336) (lf 118211661586583) (lf 118211661586583)) (lf 1157564758855909600)) (node (node (lf 84023517546408279781031942) (lf 1053934678895706152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465886920854) (lf 9150621005030519259220) (lf 104465886920854) (lf 104465886920854)) (node (lf 1144037465621446862) (lf 138000118644778) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3522861)) (node (node (lf 2214846487) (lf 9371765743541136310324) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 1103463281693196296) (lf 14295802051) (lf 14295802051)) (node (lf 57731273498665) (lf 6494001586253917896712) (lf 57731273498665) (lf 57731273498665)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 8855256896282189807644) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 9371900852629469298742) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449862223) (lf 137998642053140) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 108858631127110) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 7896017203845363302440) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 8486457149184428113996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930391) (lf 134700912672800) (lf 136904298930391) (lf 136904298930391)) (lf 3293449)) (node (node (lf 14563860617) (lf 8855491090059883266088) (lf 14563860617) (lf 14563860617)) (node (lf 137451705688234) (lf 8855446079352376918102) (lf 137451705688234) (lf 137451705688234)) (node (lf 140752589668512) (lf 134702925742142) (lf 140752589668512) (lf 140752589668512)) (lf 3293511)) (node (node (lf 14966579351) (lf 8412670159695316156468) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1130507969201946632) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 8191327223218675843084) (lf 131407411765419) (lf 131407411765419)) (lf 1008905281637974068))) (node (node (node (lf 1188972292462395396) (lf 954848888949997596) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26940786647049) (lf 8634085132875273601078) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 1130507970141470742) (lf 5839167571) (lf 5839167571)) (lf 1693419988264484952)) (node (node (lf 14161191059) (lf 8486322021404397453352) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 8855446073854818779212) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909840411) (lf 137999715794980) (lf 52232909840411) (lf 52232909840411)) (lf 3277077)) (node (node (lf 50031738740763) (lf 9371765739143089799212) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866551) (lf 1053968763756265562) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 1103500669249847366) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 2617548835) (lf 1035926877187555380) (lf 2617548835) (lf 2617548835)) (node (lf 14564237449) (lf 1103463281961631756) (lf 14564237449) (lf 14564237449)) (node (lf 1957999) (lf 765694407004733462) (lf 1957999) (lf 1957999)) (lf 117656804606038)))) (node (node (node (node (lf 1106053) (lf 8486258964412544385052) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 9150639001836842729524) (lf 99517413499043) (lf 99517413499043)) (node (lf 1053955576194228418) (lf 1130512367516958732) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 140203773485263) (lf 972862187813601306) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112711552868493) (lf 8855446047466539712540) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 8633995063081749282874) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 1103489671180615706) (lf 1761367) (lf 1761367)) (lf 1720444884026638398)) (node (node (lf 14295408773) (lf 8412670153098246389800) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 1117009263874228308) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 1130534359494672422) (lf 69825364451407) (lf 69825364451407)) (lf 3162407)) (node (node (lf 2214830093) (lf 9371999926323713490988) (lf 2214830093) (lf 2214830093)) (node (lf 15235326147) (lf 9371999957110039068772) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 138004682096720) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 8633886960198017777692) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 8265060179407863906358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129756131049612) (lf 1130493676355878932) (lf 129756131049612) (lf 129756131049612)) (node (lf 1153054011731837104) (lf 7969885249331675054128) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695889) (lf 7895981175048344272936) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 8634112156672061128762) (lf 26941055131685) (lf 26941055131685)) (node (lf 972895731106496662) (lf 1130496975696117792) (lf 972895731106496662) (lf 972895731106496662)) (lf 3219847)) (node (node (lf 12282224791) (lf 8412724196293774934056) (lf 12282224791) (lf 12282224791)) (node (lf 991287) (lf 9371999948313946046548) (lf 991287) (lf 991287)) (node (lf 9371954918370892693662) (lf 1130514568956166192) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522875)) (node (node (lf 6375596059) (lf 8633913994989921583156) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1103466580228128776) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642341) (lf 8191327221019652587528) (lf 66528037642341) (lf 66528037642341)) (lf 3408255))) (node (node (node (lf 73735) (lf 7822257242551085383708) (lf 73735) (lf 73735)) (node (lf 1035927981128999046) (lf 8634040096878999814198) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14966972615) (lf 134700107366420) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 111057654382666) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 8486313014205142695976) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 963882476483821644) (lf 3288719399) (lf 3288719399)) (node (lf 15101272277) (lf 1130494776941264932) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 14563942537) (lf 9372026945722454507560) (lf 14563942537) (lf 14563942537)) (node (lf 4228341815) (lf 9150621006130030886998) (lf 4228341815) (lf 4228341815)) (node (lf 7181475939) (lf 138001460822078) (lf 7181475939) (lf 7181475939)) (lf 3260747)) (node (node (lf 6509830175) (lf 9150539922645040398388) (lf 6509830175) (lf 6509830175)) (node (lf 12027736550504854511622) (lf 1103492968507588616) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9224444022773874507946) (lf 675621314945531924) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 954863185621057590))) (node (node (node (lf 11342585993) (lf 8855392004271011168284) (lf 11342585993) (lf 11342585993)) (node (lf 3288670217) (lf 8486529194683838267446) (lf 3288670217) (lf 3288670217)) (node (lf 14430150867) (lf 134700241387542) (lf 14430150867) (lf 14430150867)) (lf 16712106200)) (node (node (lf 945840594210685075) (lf 9371765736944066543656) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318390276241) (lf 8855464088253328293964) (lf 97318390276241) (lf 97318390276241)) (node (lf 745549) (lf 134701181108260) (lf 745549) (lf 745549)) (lf 3277079)) (node (node (lf 85232590957989897477251082) (lf 8633913990591875072044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139650796044470) (lf 1080992560946430042) (lf 139650796044470) (lf 139650796044470)) (node (lf 1603336999258325028) (lf 138001997692998) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 11476967587) (lf 1144013269855060020) (lf 11476967587) (lf 11476967587)) (node (lf 118760544960648) (lf 1103466580496564236) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856929839) (lf 855766397941694486) (lf 62129856929839) (lf 62129856929839)) (lf 1117010364392734806)))) (node (node (node (node (lf 1204359) (lf 7822194192156302082076) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 7527109351664846848054) (lf 95119098552453) (lf 95119098552453)) (node (lf 128656552321218) (lf 137998105182220) (lf 128656552321218) (lf 128656552321218)) (node (lf 1080995317913796814) (lf 909815092638990368) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 112711552966797) (lf 9150611967044938924060) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 963872580879171642) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232641372183) (lf 134700509823002) (lf 52232641372183) (lf 52232641372183)) (lf 1153061709118423230)) (node (node (lf 117110136348821) (lf 963862685274521640) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 8855446078252865290324) (lf 34638307680295) (lf 34638307680295)) (node (lf 105785658223678075989245982) (lf 1130512369530224682) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162411)) (node (node (lf 88521223348365) (lf 7822239241346715402292) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 9371999958209550696550) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 138003205652568) (lf 131407143297191) (lf 131407143297191)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 6863008536317934354460) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546787) (lf 9150503894947532996662) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465223) (lf 1130496974890811412) (lf 5436465223) (lf 5436465223)) (node (lf 140753663525040) (lf 8191327243009885143088) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 113260302041222) (lf 8486276985408123666472) (lf 113260302041222) (lf 113260302041222)) (node (lf 1351106279510458404) (lf 9150639005135377612858) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53332287348821) (lf 1103490771094913056) (lf 53332287348821) (lf 53332287348821)) (lf 3285391)) (node (node (lf 118209782145171) (lf 9150593959243499175976) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120606761) (lf 1008923970718351446) (lf 8120606761) (lf 8120606761)) (node (lf 53332690018385) (lf 1130525564072607792) (lf 53332690018385) (lf 53332690018385)) (lf 3522881)) (node (node (lf 10805829787) (lf 8412634130898297126964) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 1103472077786349576) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960349040680) (lf 720652913172807692) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 819740903148535836))) (node (node (node (lf 1122439) (lf 8855274910680699322396) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 1008906378532306998) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 1103469879702585366) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 118754235842640) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 9371756729744811786280) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 1026932871938129996) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 1103486373316771876) (lf 16711885013) (lf 16711885013)) (lf 3162383)) (node (node (lf 118757323341960) (lf 7896017206044386557996) (lf 118757323341960) (lf 118757323341960)) (node (lf 8523341879) (lf 9372026971011221946454) (lf 8523341879) (lf 8523341879)) (node (lf 15369789635) (lf 138001863278660) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 123705863954589) (lf 8412679166894570913844) (lf 123705863954589) (lf 123705863954589)) (node (lf 14430101703) (lf 1103500665089097736) (lf 14430101703) (lf 14430101703)) (node (lf 15906726061) (lf 891794097059708948) (lf 15906726061) (lf 15906726061)) (lf 1008908577555300359))) (node (node (node (lf 106507) (lf 8265105201110486532124) (lf 106507) (lf 106507)) (node (lf 97318121824421) (lf 8634112154473037873206) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430134419) (lf 134700241584150) (lf 14430134419) (lf 14430134419)) (lf 2056379)) (node (node (lf 10182836931262867980292) (lf 8633913988392851816488) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318323159184) (lf 9371981929517390020684) (lf 97318323159184) (lf 97318323159184)) (node (lf 794653) (lf 1130496976098770982) (lf 794653) (lf 794653)) (lf 3195163)) (node (node (lf 102815008776339) (lf 8486457131592242069548) (lf 102815008776339) (lf 102815008776339)) (node (lf 516145) (lf 1144046255204073562) (lf 516145) (lf 516145)) (node (lf 130307497435301) (lf 1130522267282505802) (lf 130307497435301) (lf 130307497435301)) (lf 3457383)) (node (node (lf 15235113123) (lf 8855446060660679245876) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1103472078054785036) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324303) (lf 909809593470238742) (lf 69826438324303) (lf 69826438324303)) (lf 139647037456474))))) (node (node (node (node (node (lf 548869) (lf 6641584557038233780252) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 8855464075059188760628) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 1130496974353940492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090855) (lf 972859989864153110) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 24740152582149) (lf 1053928081825939484) (lf 24740152582149) (lf 24740152582149)) (node (lf 96768366002340) (lf 9150639002936354357302) (lf 96768366002340) (lf 96768366002340)) (node (lf 117112149942421) (lf 1103472078994309146) (lf 117112149942421) (lf 117112149942421)) (lf 2007277)) (node (node (lf 99516339626131) (lf 8265060171711282511912) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 8412679184486756958292) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 1130514568285077542) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 102265185853586) (lf 9371909854331165917228) (lf 102265185853586) (lf 102265185853586)) (node (lf 1597507) (lf 8855473106447699329120) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 134704670638160) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506539))) (node (node (node (lf 1597603) (lf 6715425576528734748700) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 8633913996089433210934) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 1103512759985618956) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 792723701350400036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828892453707908) (lf 9371981903129110954012) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129205167022243) (lf 1035930175722438714) (lf 129205167022243) (lf 129205167022243)) (node (lf 122610110881943) (lf 134700510019610) (lf 122610110881943) (lf 122610110881943)) (lf 17249018097)) (node (node (lf 10256777031044682629126) (lf 9371909852132142661672) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12752183462) (lf 9150611997831264501844) (lf 12752183462) (lf 12752183462)) (node (lf 140202833862815) (lf 1130522265135022122) (lf 140202833862815) (lf 140202833862815)) (lf 3375405)) (node (node (lf 87971467526284) (lf 8633895980591412068404) (lf 87971467526284) (lf 87971467526284)) (node (lf 11953868503918561476612) (lf 9372026982006338224234) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071983720075411622) (lf 134706147213416) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473785))) (node (node (node (lf 10000375941) (lf 8264961085922410414108) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8634031089679745056822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1130512368053829652) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 8781623064364780814404) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 6715425583125804515368) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 954875277229064268) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564384981) (lf 1103500666699710496) (lf 14564384981) (lf 14564384981)) (lf 3211529)) (node (node (lf 14563860629) (lf 8855473075661373751336) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814629402) (lf 8412724221582542372950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668568) (lf 1130511271360757822) (lf 140752589668568) (lf 140752589668568)) (lf 3211591)) (node (node (lf 12819095707) (lf 7896161325630509187124) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1130496974085505032) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 882782499758440460) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94564040146951))) (node (node (node (lf 9740061023700435124228) (lf 8855355975473992138780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 1116992771199811638) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078771728) (lf 1103475377260806166) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7986798679)) (node (node (lf 1812127763) (lf 819747497198403624) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1144026463994593356) (lf 1450033) (lf 1450033)) (node (lf 6376087627) (lf 1103492970386636836) (lf 6376087627) (lf 6376087627)) (lf 3326223)) (node (node (lf 32437539397651) (lf 7822239236948668891180) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216672815) (lf 1117015860944044122) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772442819) (lf 1130514570432561222) (lf 15772442819) (lf 15772442819)) (lf 3277151)) (node (node (lf 15100813457) (lf 9371909858729212428340) (lf 15100813457) (lf 15100813457)) (node (lf 14564253893) (lf 137997836943368) (lf 14564253893) (lf 14564253893)) (node (lf 15906676909) (lf 720658409120333846) (lf 15906676909) (lf 15906676909)) (lf 1026937272333533268)))) (node (node (node (node (lf 548883) (lf 756690505345335324) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 8855473082258443518004) (lf 95119098552483) (lf 95119098552483)) (node (lf 113813212455107) (lf 1103489670241091596) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203907735759) (lf 6494019610548032061466) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81000834017446539126980612) (lf 8412724189696705167388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 9372062982216054931510) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 1130496975293464602) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1720444884563640414)) (node (node (lf 12147990677) (lf 7896161319033439420456) (lf 12147990677) (lf 12147990677)) (node (lf 16376045732) (lf 1026937269984641108) (lf 16376045732) (lf 16376045732)) (node (lf 53332690001951) (lf 1130522264866586662) (lf 53332690001951) (lf 53332690001951)) (lf 3178789)) (node (node (lf 2214830107) (lf 8855464070661142249516) (lf 2214830107) (lf 2214830107)) (node (lf 13356277955) (lf 9372063005305799114848) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 16442523728) (lf 57731273252903) (lf 57731273252903)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 8264952078723155656732) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 7822338321638029361206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713566560397) (lf 1103469879568367636) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138928) (lf 792726999885283370) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81605370723245044590002182) (lf 9150666010240467468316) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944578930204834) (lf 1144016568389943354) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 122609976533143) (lf 1130493677161185312) (lf 122609976533143) (lf 122609976533143)) (lf 3162371)) (node (node (lf 10671546515) (lf 1080956277062582312) (lf 10671546515) (lf 10671546515)) (node (lf 450613) (lf 9371981933915436531796) (lf 450613) (lf 450613)) (node (lf 1008928926440472734) (lf 1130534359763107882) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178801)) (node (node (lf 4228128799) (lf 7822257255745224917044) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1130484879457419272) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642343) (lf 747672311913824264) (lf 66528037642343) (lf 66528037642343)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 9150404801462079504412) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 963870381855916086) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 1103500665894404116) (lf 13893198023) (lf 13893198023)) (node (lf 137455329886418) (lf 972886378143219782) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 3288604689) (lf 810740297943646248) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 8855392030659290234956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272279) (lf 137999447556128) (lf 15101272279) (lf 15101272279)) (lf 3326217)) (node (node (lf 10805747849) (lf 9150638995239772962856) (lf 10805747849) (lf 10805747849)) (node (lf 137451705688218) (lf 9150593984532266614870) (lf 137451705688218) (lf 137451705688218)) (node (lf 140752589619360) (lf 138001460625470) (lf 140752589619360) (lf 140752589619360)) (lf 3342663)) (node (node (lf 14966841503) (lf 8486457135990288580660) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 1103489669972656136) (lf 56630687883331) (lf 56630687883331)) (node (lf 9224444023324234498250) (lf 972854492306014220) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1053941277911760948))) (node (node (node (lf 1188972292932182022) (lf 8265096193911231774748) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 2751766537) (lf 8855446061760190873654) (lf 2751766537) (lf 2751766537)) (node (lf 6107603027) (lf 1130511268676403222) (lf 6107603027) (lf 6107603027)) (lf 140754200461528)) (node (node (lf 10403111059) (lf 8633895973994342301736) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 9150593979034708475980) (lf 7583703085) (lf 7583703085)) (node (lf 12765570287405265141786) (lf 1103500666968145956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162391)) (node (node (lf 50031738707987) (lf 7527109346167288709164) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551866527) (lf 1080990361923141722) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 1130522267014070342) (lf 57731139018789) (lf 57731139018789)) (lf 3375461)) (node (node (lf 2885984291) (lf 1053941275965472820) (lf 2885984291) (lf 2885984291)) (node (lf 14497136836) (lf 1130484879725854732) (lf 14497136836) (lf 14497136836)) (node (lf 62129856929895) (lf 792716003158392854) (lf 62129856929895) (lf 62129856929895)) (lf 1008923973335646294)))) (node (node (node (node (lf 1204357) (lf 8855193845887406506012) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 9371999930721760002100) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263389532354) (lf 1103492968776024076) (lf 113263389532354) (lf 113263389532354)) (node (lf 140203773452495) (lf 8191327230915257237530) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95118293049477) (lf 9150593952646429409308) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831894059) (lf 9371864826031473524794) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232775721031) (lf 1130511268944838682) (lf 52232775721031) (lf 52232775721031)) (lf 140203773386943)) (node (node (lf 14295670933) (lf 8486457129393218813992) (lf 14295670933) (lf 14295670933)) (node (lf 4228309031) (lf 1144030862041104468) (lf 4228309031) (lf 4228309031)) (node (lf 69825364418639) (lf 1130500274902138922) (lf 69825364418639) (lf 69825364418639)) (lf 3227943)) (node (node (lf 88521223397525) (lf 9150666019036560490540) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 9150666049822886068324) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1103503968992739416) (lf 131407143526599) (lf 131407143526599)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 8855247889082935050268) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8412634131997808754742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129756131000460) (lf 1103473178103300116) (lf 129756131000460) (lf 129756131000460)) (node (lf 132507124990128) (lf 909823887121399856) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302663) (lf 774711500924616744) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 8855473085556978401338) (lf 26941055131661) (lf 26941055131661)) (node (lf 999917878962077846) (lf 1130500274231050272) (lf 999917878962077846) (lf 999917878962077846)) (lf 3227907)) (node (node (lf 14429708439) (lf 8486511172588747358248) (lf 14429708439) (lf 14429708439)) (node (lf 8120623145) (lf 9150666041026793046100) (lf 8120623145) (lf 8120623145)) (node (lf 1144036915261587614) (lf 134701986218032) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3277119)) (node (node (lf 4228112407) (lf 7822338320538517733428) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 1130488177992351752) (lf 14295867589) (lf 14295867589)) (node (lf 62129454227497) (lf 8781623031379431981064) (lf 62129454227497) (lf 62129454227497)) (lf 3473791))) (node (node (node (lf 188423) (lf 837755298638151708) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 8855401025763917086774) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 137998642249748) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 972888577166475338) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 8633886966795087544360) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 9150548943038434689100) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 1103475378200330276) (lf 15101272277) (lf 15101272277)) (lf 3260685)) (node (node (lf 87970997764232) (lf 9372062974519473537064) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228341807) (lf 9371981935014948159574) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 6509830173) (lf 9371900851529957670964) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 1130514566271811592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 693635713455046676) (lf 16175177963) (lf 16175177963)) (lf 1116992772206690358))) (node (node (node (lf 1187977) (lf 9150539909450900865052) (lf 1187977) (lf 1187977)) (node (lf 7046832169) (lf 8634103147273783115830) (lf 7046832169) (lf 7046832169)) (node (lf 14295916739) (lf 137998776270870) (lf 14295916739) (lf 14295916739)) (lf 140754200461528)) (node (node (lf 1220629) (lf 837761895707918376) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 9150611993433217990732) (lf 132503030833321) (lf 132503030833321)) (node (lf 745501) (lf 137999715991588) (lf 745501) (lf 745501)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 918828888023990316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139650796044446) (lf 1117021358502264922) (lf 139650796044446) (lf 139650796044446)) (node (lf 130307497681093) (lf 1130534361642156102) (lf 130307497681093) (lf 130307497681093)) (lf 3359079)) (node (node (lf 15235063971) (lf 8412724202890844700724) (lf 15235063971) (lf 15235063971)) (node (lf 14497136776) (lf 1130488178260787212) (lf 14497136776) (lf 14497136776)) (node (lf 69826572574823) (lf 855766399552307222) (lf 69826572574823) (lf 69826572574823)) (lf 1117010363385823243)))) (node (node (node (node (lf 1335431) (lf 774704903854850076) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 7896044233139708969014) (lf 125905692598437) (lf 125905692598437)) (node (lf 128656686538946) (lf 1103500665357533196) (lf 128656686538946) (lf 128656686538946)) (node (lf 1144046262788374734) (lf 87967910199328) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 774704907479523460) (lf 9371972895929856196636) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884532267569981440010) (lf 8265105217603160948794) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215151126) (lf 137999044706330) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445881521099197104318)) (node (node (lf 117110136283269) (lf 8486466136592473571368) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 9150593983432754987092) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162959) (lf 1130514568553513002) (lf 123710025162959) (lf 123710025162959)) (lf 3195179)) (node (node (lf 720662262378037388) (lf 819754094268170292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 9150666050922397696102) (lf 15235375299) (lf 15235375299)) (node (lf 130857387704518) (lf 1103512765085892696) (lf 130857387704518) (lf 130857387704518)) (lf 3375481))) (node (node (node (lf 9463472261) (lf 7527091322972686172188) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 9371864823832450269238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 1130500273425743892) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 8781623053369664536624) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 8633850937998068514856) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 9371999934020294885434) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526426882133) (lf 1130512368859136032) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 118209782210711) (lf 8486529186987256873000) (lf 118209782210711) (lf 118209782210711)) (node (lf 991273) (lf 1035945568885227606) (lf 991273) (lf 991273)) (node (lf 53332690018337) (lf 134701986414640) (lf 53332690018337) (lf 53332690018337)) (lf 3547567)) (node (node (lf 10805829783) (lf 8486421107193269551156) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 1130493675550572552) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860044840) (lf 738667311682322444) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 963856091224653852))) (node (node (node (lf 1237127) (lf 7822338307344378200092) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 1026920777310224438) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078771788) (lf 1130491477466808342) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147447) (lf 999917871512141912) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 6863008542915004121128) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 1035940071327088716) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 1130507971080994852) (lf 16711950553) (lf 16711950553)) (lf 3211535)) (node (node (lf 118757994446984) (lf 810742496966901804) (lf 118757994446984) (lf 118757994446984)) (node (lf 34638576148527) (lf 9372062999808240975958) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 1103503967650562116) (lf 15369789603) (lf 15369789603)) (lf 3359063)) (node (node (lf 15100813471) (lf 8486466143189543338036) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 1130522262853320712) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 909808495569223700) (lf 16175177957) (lf 16175177957)) (lf 1053944574500093959))) (node (node (node (lf 221195) (lf 9150548916650155622428) (lf 221195) (lf 221195)) (node (lf 92919941079177) (lf 8855473083357955145782) (lf 92919941079177) (lf 92919941079177)) (node (lf 963886882651390098) (lf 137998776467478) (lf 963886882651390098) (lf 963886882651390098)) (lf 2105595)) (node (node (lf 10182981059645083369476) (lf 9150422822457658785832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 131953275011240) (lf 9150639015030982262860) (lf 131953275011240) (lf 131953275011240)) (node (lf 696397) (lf 1130500274633703462) (lf 696397) (lf 696397)) (lf 3244315)) (node (node (lf 837756402579759250) (lf 9150539918246993887276) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516129) (lf 1144050653250650202) (lf 516129) (lf 516129)) (node (lf 1099008066820260036) (lf 1130525565817438282) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3228009)) (node (node (lf 1017906985415508131) (lf 9150593965840568942644) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 58829040083011) (lf 1130493675819008012) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826438324271) (lf 909809595080851478) (lf 69826438324271) (lf 69826438324271)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 548871) (lf 6715371533333206204444) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 9150611980239078457396) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1130500272888872972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090831) (lf 999881587628425238) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217805837) (lf 1080949679992815644) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919873962120) (lf 9371999931821271629878) (lf 92919873962120) (lf 92919873962120)) (node (lf 119311307415701) (lf 1130493676758532122) (lf 119311307415701) (lf 119311307415701)) (lf 140754267570412)) (node (node (lf 117108525670547) (lf 8412634124301227360296) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 8855401042256591503444) (lf 3959840787) (lf 3959840787)) (node (lf 53332690034767) (lf 134701315129382) (lf 53332690034767) (lf 53332690034767)) (lf 3244321)) (node (node (lf 1286173) (lf 1053936877918961708) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 9150621011627589025888) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 138003205521488) (lf 1892455) (lf 1892455)) (lf 3539307))) (node (node (node (lf 873787397950718084) (lf 7527082315773431414812) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 8855274924974350483510) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 1130534357749841932) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 972867686445547556) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 8855491083462813499420) (lf 253969) (lf 253969)) (node (lf 102266125508770) (lf 1053944574500356154) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311441649815) (lf 137999044902938) (lf 119311441649815) (lf 119311441649815)) (lf 17249018081)) (node (node (lf 10256777044238822162438) (lf 1008898681950912552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12752183446) (lf 8634112170965712289876) (lf 12752183446) (lf 12752183446)) (node (lf 140202699579599) (lf 1130525563669954602) (lf 140202699579599) (lf 140202699579599)) (lf 3391789)) (node (node (lf 1302559) (lf 8855256909476329340980) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 1103458883646619656) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243941) (lf 138004682096744) (lf 62129454243941) (lf 62129454243941)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 8412535038512355262492) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707747) (lf 8855392018564662329398) (lf 100616656707747) (lf 100616656707747)) (node (lf 6375989319) (lf 1130514567077117972) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 909835983359918150) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 7527082322370501181480) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 8265096220299510841420) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564384981) (lf 1103503965234642976) (lf 14564384981) (lf 14564384981)) (lf 3227913)) (node (node (lf 10805764233) (lf 9150620980841263448104) (lf 10805764233) (lf 10805764233)) (node (lf 1414164371814563866) (lf 8486511197877514797142) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709958062240) (lf 1130512370872401982) (lf 123709958062240) (lf 123709958062240)) (lf 3227975)) (node (node (lf 14966579355) (lf 954862083089530932) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1130500272620437512) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 891789699013197836) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819754097288069172))) (node (node (node (lf 1188959098322862084) (lf 9150503880653881835548) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57727112241161) (lf 1144014369366687798) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078755344) (lf 1130496975025029142) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2039929)) (node (node (lf 10134659219) (lf 8264961092519480180776) (lf 10134659219) (lf 10134659219)) (node (lf 3288719401) (lf 8412724216084984234060) (lf 3288719401) (lf 3288719401)) (node (lf 6376087579) (lf 1130514568150859812) (lf 6376087579) (lf 6376087579)) (lf 3178773)) (node (node (lf 50029725442067) (lf 8633895976193365557292) (lf 50029725442067) (lf 50029725442067)) (node (lf 96114251522628260181950494) (lf 1144037459110920282) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 134703462613062) (lf 15772442787) (lf 15772442787)) (lf 3318163)) (node (node (lf 1008894837821505680) (lf 1008905279020679220) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277897) (lf 1103512759717183496) (lf 13356277897) (lf 13356277897)) (node (lf 15906480301) (lf 720658410730946582) (lf 15906480301) (lf 15906480301)) (lf 1117009264881107028)))) (node (node (node (node (lf 548899) (lf 8264898035527627112476) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 9150620987438333214772) (lf 99517145063587) (lf 99517145063587)) (node (lf 129206509478091) (lf 1130511268005314572) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485287) (lf 7969786158045244817434) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 81000834017453136398098442) (lf 8486511165991677591580) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32438747504683) (lf 918836584605384762) (lf 32438747504683) (lf 32438747504683)) (node (lf 1098995421161226388) (lf 1130500273828397082) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1720444884563640382)) (node (node (lf 14295474325) (lf 954855486019764264) (lf 14295474325) (lf 14295474325)) (node (lf 16376045716) (lf 1035944469373599828) (lf 16376045716) (lf 16376045716)) (node (lf 52232909938767) (lf 1130525563401519142) (lf 52232909938767) (lf 52232909938767)) (lf 3195173)) (node (node (lf 15944730714125) (lf 9150611975841031946284) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 8855473108646722584676) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 16845176912) (lf 61029808136231) (lf 61029808136231)) (lf 3408241))) (node (node (node (lf 2483101701) (lf 8412526031313100505116) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 7896125297933001785398) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 129756131049668) (lf 1130491477332590612) (lf 129756131049668) (lf 129756131049668)) (node (lf 1657386792259289136) (lf 891806191687614506) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187975) (lf 9372026939125384740892) (lf 1187975) (lf 1187975)) (node (lf 128655344099490) (lf 9371954898024021098554) (lf 128655344099490) (lf 128655344099490)) (node (lf 999917878962176198) (lf 1130494776672829472) (lf 999917878962176198) (lf 999917878962176198)) (lf 3187075)) (node (node (lf 12282159251) (lf 1116985074618417192) (lf 12282159251) (lf 12282159251)) (node (lf 8120623157) (lf 8855491114249139077204) (lf 8120623157) (lf 8120623157)) (node (lf 1144037465621446814) (lf 1130507971886301232) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3244337)) (node (node (lf 2080595991) (lf 837768492777685044) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1103464381204840456) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243881) (lf 792708308187611144) (lf 62129454243881) (lf 62129454243881)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 9371765730346996776988) (lf 13221798021) (lf 13221798021)) (node (lf 819747502366670982) (lf 8265105215404137693238) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14966972619) (lf 1103503964429336596) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 999907975907491910) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 8264952085320225423400) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 9150539935839179931724) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777879) (lf 1130534359092019232) (lf 1777879) (lf 1777879)) (lf 3178765)) (node (node (lf 14563942549) (lf 9371999924124690235432) (lf 14563942549) (lf 14563942549)) (node (lf 137451504222362) (lf 9371954913417183887446) (lf 137451504222362) (lf 137451504222362)) (node (lf 1859683) (lf 1130522266477199422) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 8191210140627843104918) (lf 8634031088580233429044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027664488512300269574) (lf 1103490769484300296) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234498218) (lf 8781623033578455236620) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1116991672695062580))) (node (node (node (lf 11342520453) (lf 8412670146501176623132) (lf 11342520453) (lf 11342520453)) (node (lf 7046766629) (lf 9150593966940080570422) (lf 7046766629) (lf 7046766629)) (node (lf 5704933395) (lf 1130512368188047382) (lf 5704933395) (lf 5704933395)) (lf 17181909236)) (node (node (lf 14161207443) (lf 8855256902879259574312) (lf 14161207443) (lf 14161207443)) (node (lf 7583703081) (lf 9371954907919625748556) (lf 7583703081) (lf 7583703081)) (node (lf 794715) (lf 1103503965503078436) (lf 794715) (lf 794715)) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 7822257251347178405932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833759) (lf 1117019159478976602) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603338648727339076) (lf 1130525565549002822) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391845)) (node (node (lf 2886000675) (lf 1080962874132348980) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 1103464381473275916) (lf 118760544960648) (lf 118760544960648)) (node (lf 69826572574827) (lf 7969786155846221561878) (lf 69826572574827) (lf 69826572574827)) (lf 1008923970718318603)))) (node (node (node (node (lf 1335429) (lf 9150341751067296202780) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 9150666023434607001652) (lf 125906229436579) (lf 125906229436579)) (node (lf 1053955576194228418) (lf 1130514566540247052) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9372026984762366017742) (lf 972862188887408666) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112710479093893) (lf 8486529180390187106332) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 954865381624414266) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775720983) (lf 1130512368456482842) (lf 52232775720983) (lf 52232775720983)) (lf 1153061709118554334)) (node (node (lf 99516339626117) (lf 8855392010868080934952) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 8412724220483030745172) (lf 4228309015) (lf 4228309015)) (node (lf 105784551419033653416149022) (lf 1130507971483648042) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711)) (node (node (lf 88521223397517) (lf 6863008549512073887796) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 9372063007504822370404) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 1130525566756962392) (lf 131407143526567) (lf 131407143526567)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 9150395794262824747036) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855876) (lf 8486421108292781178934) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695823) (lf 1130494775867523092) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 7969903263730184568880) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695879) (lf 8264916056523206393896) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 9371981919621785370682) (lf 24741897609229) (lf 24741897609229)) (node (lf 999917328870719638) (lf 1130507970812559392) (lf 999917328870719638) (lf 999917328870719638)) (lf 3252619)) (node (node (lf 14429905047) (lf 8634085125178692206632) (lf 14429905047) (lf 14429905047)) (node (lf 434217) (lf 9372026969911710318676) (lf 434217) (lf 434217)) (node (lf 1843297) (lf 138000521101360) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 6375596055) (lf 918833286070501428) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 1103469878763061256) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738601) (lf 675616915288408076) (lf 66527500738601) (lf 66527500738601)) (lf 3506559))) (node (node (node (lf 319495) (lf 8264979100320919928860) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 9150548930943806783542) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 1130534358286712852) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 8781623067663315697738) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 8855247895680004816936) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 9371909871923351961676) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 1130496975964553252) (lf 16711885013) (lf 16711885013)) (lf 3293453)) (node (node (lf 972865490509791368) (lf 6715425585324827770924) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8523341883) (lf 9150639020528540401750) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 1130512371275055172) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 10625756950164884652048) (lf 963869282344288308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14430036163) (lf 134699301863432) (lf 14430036163) (lf 14430036163)) (node (lf 15906726117) (lf 720657311219318804) (lf 15906726117) (lf 15906726117)) (lf 1144014369366392843))) (node (node (node (lf 11342585993) (lf 9371900838335818137628) (lf 11342585993) (lf 11342585993)) (node (lf 57727649128457) (lf 8855464076158700388406) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916691) (lf 1130522263792844822) (lf 14295916691) (lf 14295916691)) (lf 2089211)) (node (node (lf 46732801187861) (lf 8264979106917989695528) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 8855473095452583051340) (lf 132503030833297) (lf 132503030833297)) (node (lf 794709) (lf 1103512761596231716) (lf 794709) (lf 794709)) (lf 3326231)) (node (node (lf 102815008792731) (lf 9150503889449974857772) (lf 102815008792731) (lf 102815008792731)) (node (lf 139650796011678) (lf 1144042956669141082) (lf 139650796011678) (lf 139650796011678)) (node (lf 130307497681061) (lf 134703731048522) (lf 130307497681061) (lf 130307497681061)) (lf 3408231)) (node (node (lf 11476983971) (lf 8486511179185817124916) (lf 11476983971) (lf 11476983971)) (node (lf 14497120392) (lf 1103469879031496716) (lf 14497120392) (lf 14497120392)) (node (lf 69826438324327) (lf 891795194960723990) (lf 69826438324327) (lf 69826438324327)) (lf 126452897726554)))) (node (node (node (node (lf 1597575) (lf 8412490002516081475612) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 837769592289312822) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 1103503963892465676) (lf 1679437) (lf 1679437)) (node (lf 1144046262788341966) (lf 972865487422292000) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 918820095555379332) (lf 8634112140179386712092) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102815948431523) (lf 9371909862027747311674) (lf 102815948431523) (lf 102815948431523)) (node (lf 103367511405016791359471638) (lf 1103500666297057306) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17249067257)) (node (node (lf 7822230220957683957892) (lf 8634040089182418419752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65425170161703) (lf 9371954912317672259668) (lf 65425170161703) (lf 65425170161703)) (node (lf 140202833862871) (lf 134701583564842) (lf 140202833862871) (lf 140202833862871)) (lf 3244331)) (node (node (lf 87971467575444) (lf 8264961099116549947444) (lf 87971467575444) (lf 87971467575444)) (node (lf 8338874188302428700867) (lf 9372026979807314968678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857387704486) (lf 134705073422430) (lf 130857387704486) (lf 130857387704486)) (lf 3408249))) (node (node (node (lf 10000343173) (lf 7822239228152575868956) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 954863182601158710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 1103486372243030036) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 891817186803892286) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 8855211866882985787432) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 9150666026733141884986) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526963769431) (lf 1130514567882424352) (lf 66526963769431) (lf 66526963769431)) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 8855464068462118993960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 1053959967663145046) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 138000521297968) (lf 53332689952801) (lf 53332689952801)) (lf 3178821)) (node (node (lf 12819112095) (lf 8633995059783214399540) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1103473177297993736) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 765688909446594572) (lf 1925227) (lf 1925227)) (lf 1008892087498440732))) (node (node (node (lf 1368199) (lf 8265060165114212745244) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 1035927976699183158) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632502292496) (lf 1103472078725873686) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 1071975465952804952) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 7527091329569755938856) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 1053954470105006156) (lf 4228243495) (lf 4228243495)) (node (lf 1843417) (lf 1103489671851704356) (lf 1843417) (lf 1843417)) (lf 3244303)) (node (node (lf 118757994430600) (lf 8633886968994110799916) (lf 118757994430600) (lf 118757994430600)) (node (lf 69823216705591) (lf 1026943867054456922) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 1130525565414785092) (lf 15772475619) (lf 15772475619)) (lf 3490135)) (node (node (lf 10805813393) (lf 8634040095779488186420) (lf 10805813393) (lf 10805813393)) (node (lf 15503909063) (lf 1103503963624030216) (lf 15503909063) (lf 15503909063)) (node (lf 16175177933) (lf 81370840432660) (lf 16175177933) (lf 16175177933)) (lf 1053944574500093963))) (node (node (node (lf 352267) (lf 1008892084881145884) (lf 352267) (lf 352267)) (node (lf 97318121824393) (lf 9150620988537844842550) (lf 97318121824393) (lf 97318121824393)) (node (lf 5973385285) (lf 1130534358420930582) (lf 5973385285) (lf 5973385285)) (lf 2056429)) (node (node (lf 10537312403) (lf 9371783751342576058408) (lf 10537312403) (lf 10537312403)) (node (lf 131953275011216) (lf 9150666036628746534988) (lf 131953275011216) (lf 131953275011216)) (node (lf 696349) (lf 1130507971215212582) (lf 696349) (lf 696349)) (lf 3277083)) (node (node (lf 86871888846994) (lf 9371900847131911159852) (lf 86871888846994) (lf 86871888846994)) (node (lf 4228259873) (lf 8486529217773582450784) (lf 4228259873) (lf 4228259873)) (node (lf 1099008066820260004) (lf 134703731245130) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309929)) (node (node (lf 1351717) (lf 9371954894725486215220) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1103473177566429196) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291535) (lf 972859988790345750) (lf 69826438291535) (lf 69826438291535)) (lf 1144040757645852683))))))
set_option maxRecDepth 524288 in
private def p39756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3322003ccd9190e32b46788ce701ca03340034ec584d209b45e348ff8cfe1f14164867b0cee23fc1bc832118d209a463048ff80423c3c0128679017207340e4841d11fd22ee33d86771176091c1b948ff98d2318462c8c7118f20acc2e084eb130d23e677c8c669177005c33f87c505921bfc33d86771d920c8412688bb11fe23e46338f210142107c76280250cf210740108f0f0f8a32340d7801700be027405d8187039a06fc77c48ff8cfe19f433c86771286253c2fa8637129523e633d8677052623fc2fb88f8917719e433b88bd118617dc45d4ef9996634546468d271a3a033416b807d01ca001e22584eb000d1f1633d86791dd91bfe33f867b0cf21f1477c8f2f0dfe0b24776c1f7055d1bfe33d86770dfe0dca47bc78d0c591bfe7988f2f1dc6333c7768ef919f20c4c1908c7f00aa3ccc09186ed0d5e1b0c37f827f17d200bc06380648dff364c1898f2f064231fc02a8ee3199e3bb479981230de21adc36f8f310f8a1bfc1618d2d00fe19f433d86790cee033c1ba81cd1b46152c76e853f015a24dc14a88f69e73161c1ea4f378cf619dc79ac1c506e93cce06f80e51e1e32a2798cef919f209bc6d34f2f8cf619dc77981c91e113cb618983729e570c4c0914ef99de606fc77c8cce9e5306bc0914f25832e3c5277cc6ff0f8a0b1c77c4f118f521c4a37fcc270f8a3c8c7718ccf018201ec33f8f251a5a0b3437f8ef3016a07340e481c51b4631fc65481a10316039402a8edd1dda19e433b8f11015a0b64689827b049e0c4c09186ed0dde1abc35987030df6075c0b8816f0a120a5445546ff9de6309c3e28ee3199e00847878ca903163c94696867f059a07c468982d900ae00940608eed00f619e405c81cd039210746d18c7f1b063b7407284eb0dfd3c9e3d586fa9e4b309c3e28f231dc6333c0608eed00f60ac433d86790cee0b041578cf90042009401a8f0f1952062c04486cf0d5e1be41ba80b9039a072420e8da318fe360c07284eb02e13c8e33f867b0cf23c741654f218cf619dc78fc0b106e93c761678f1b83e60aba78bc7a90e851d4e21d8059036602b436d86df0d5e1adc3aa874708be14141e746ff82e202b435dc6fb0f561b72003c1710df61bfc35986bb0dba1d4c056800708091f163e28ee3837e3bca3e2c7c5046e34b46678eed1de602c40e681c9038a368c63f8ca91dba3b847718f169e331bfc3c487529e2f039402a807f0cf619e433b8f11015a0a3c1488abd02de2a9c37c85090d5e1c0c0eb4f1181ca01547884eff9dfe1b8a78ac67b03013b6602e805f06523b62789c0e5015a3c4636d86dd0dbe1abc35986b70e061bec37881d702e214140924f0f838a3b32786c6b71e171b1c0364f058de63bd63c487169dcb048c03289838dda1ea436149818f561ba23e2cef30f8a260c78247c58f8a3bd411b8d2d0cf2192405881cd039207140df8da318fe32a40728ee51b062bdc6ba84b709362602784c32906e53c1e3d887969e0b19e433b8649039a07240e28da318fe32a42758d8315ee35d425b849b13091c363868f0383da3c06185803904113bfe11e86bd0e31260e33e86790c9207340e481c5037e368c65485110a1213ac6c18af7096e152c4c14efd8f661e063d687809df71c6405686bd0dc53be61c08d429def19ec77542378cf619e4155422f845e005c11b4ef5834e3bce33d8ef18cee0dd2776c1a70cf606a40d58eec9ddf07bc11e4eed98fe32a4775c0ed03093ba6056872d1dcf1ea436d4ee59952333c7708edd00fa19ec33c84eb130e25c414a81710df61acc36e80ad1dc7033c6c94ee1830e06240c58c57184e3b7e022809c9dbb19e422384431db735d457b8d829db319ec33b80b506f122de33b8649118622d42888509116622dc76bc4cd09613b5602f8ed383e2093a768c05f03e209423c9c7b50c5a1b0636087929d9f195c3478e6d9cda19aa766c67b03093b2e22985349d9319ec33b83729d8f19ec33c86770c423b1605c83749d871a8430486989d6f194c75b41f983f21932760c64f09ae19b275fc6530d0d3af609b83289d77024421a4eb98cae1a4275bc3b509113ad60868eb38caa0c3a758c64f0d4a19b2339c64f0ce53abe0fa80269d5b198c3484eab821e067a754c65308e6131c087848a9d4f194c08a830e9d4b193c3374ea381ba0bea3aec7b10eb90d3633d834c8ad3008401185689d431a7c3374e9f869e39f60f982a895f30e5473e4af7889a0e5420e4af395e62bdc2d385b315f12bde57f85a915ed2bce57a8af30b5a2bc274ec901159e16dc56446758d4e19d21a7c67b069d3a6e22981cb095a14b274cc7491d2f1e243794e95816e009a0fac1f50c993a4e227841c9d2318c4747c45701753a36075847c87270e441c9864c9d1702bc05a81e69d13193c3384e878cee19e433d8abc9d0b037417f4e838e863a063d487549cff040410980269cfb113420a4e7b8cfa1532297cbd509d62f82295c52f017214aa73cc22b042e009a73bc1f7054d39d63cf876f8f5a1dba739c24b065139c60e181c5064d39be07580f1033d39b63ce8e6b8f621eba5a5c0f102fd2c1e5838b1b097a2d2a583c4bf09822c1a734c47508ee009a2f9c21d044e235a2f8c5f10be602b2317c2ed0c5d0d0e18283530685399e0fb82549ccb0ccc19e88e7097e238a731c333067a23ba730c2ed0575) (ReplayFast.packedGroup 6 0x3e9c64c48c3860a0d7c1a248bd81aa23e23d7c7b10f5e3ae2459c2e50cee19e47e888b30dfe3d3446188bd0bde3d2445f4fe3991a170464c4f4d85ca22cc003825f04ea3442459c6770cf622cc1ba452f8a5e2ed2784c677116b19f433f867908ae3f02459cfd10cee19e432480b9039207340df86211e12166c25b8f4d1fc6230c45a851111653f960728fae9fc709d41c08ccc9fc309d46d04fd18cee19ec1b98fd11fbf19dc33d8fdd86523f6e0e483749fb3191c33b86791faf16843104fd585a20b4c67d4fd388ae14c27e8c2e51f9f3d9c7e6c6770cf60dcc1258ec69f63111c2218fb09f9709ac6694fc981a620c27e3c0e91e1d3f160588ede9f873f0c7e28bed03122fd27e2c191031630aa7e1cc2f1906063c5fc4fc18c7618727d0cfa118b206a462e4f3f834e32cc0d481ab191a3bdc63345ff9e7e17fa7dfc12301ca038461545ff80ae1b8438b80ad0bfe091238dc7a90e353ef633c8d1d15ee346a7ddc1ef0b1e09127dcc12318cd3ede3cd86c69f3b015c1308f9c9f6b17046824fb38cf211142248fb19a0a2bdc6814faf80aa02b47a3812a9f5b19dc249849b0a6a343a7d5c0d101593ea618c8a7a9f4f19e47d2caf71ad13e8e06680c917713e860d581af19053e7e33c8677150e2a0c2fa8a7a9ecf3ddc7b34f9d805a01927cdc67b0cee06fc19483789f3334142c78d649f2f1eac3684ee99dd20bc27cac679191232642c78af7192d3e4e735876c9f2335a47b18d8a9f1f15c4783c63f1e0e1db27c6c5f50bda2dda7c5c04701393e2619c89ec9e8b3d1438a4f6388a63d8a7c3c1a9031602b40458f858db61ea43674f8380920282418c03d013920864108831040e225a7c0c67b0cf219dc55b85ef15651abe01586bd00d208fc361800f0d5e1d0c1e84f33888a11246b246bf8e9a02b435f86e48d7b1c4c38c86af0d7a1b0c3a58f329eff1b7c0564ec59d8a0b5c33d8f2b191a346c6908bc5089218a45b68ab502d61ade05686db0dbe1abc35b86c30e8e3cce79980689efb02b47bdc3d10dbe3de63cd87469eef07247794f75858a0aaa7b9cd2b0cd234927b8c05700b2340a5ccc07f05ae19ec33c8f71087e18a45cc8b6d156a0a4c178872d0d5e1b6c38980ad1ed605ac6444f718cee34246b48f6b08921c6435e874b07a20f4c1c584931af23dbe22785349edb07a41574f6b83de08fa7b4c38b07a13d9e0038f098cf619dc7844f658716126c1ea4f638cee3d627b0c58f07a13d7e01082ae9ebb015c33d8679047a3bbc0f482af1a293d6e7928cb49eb312b429a4f578cf211142248f559a662bdc6984f198b820e2c275840a8d672bdc6b74007800e3c8c11b86ff0cf619dc3598c051e9e3c627a1c6f102453cf606f80e51e1e323278ccd15018601ec16b867b0cee32cc1b983750642069c0e681c518ce349c78c8c8c8d671bfc0038f230cf619dc03f82dd1e7a3b8c1b9837506260c840d381cd038a3d547a6844b01860ad47a1805505ba01fc05686df0d6e1bc409186b301ca328a359c0550cf2048c094800b01ca126c3598c9715ee32627aacbf917e230845fa80cd00aa112c0728f409ea7019400081229e7b1bfc003867b0cee301c79e8f4f837e0dd279ec2dd00fe19ec33b8cb506e60dd40608321034e07340e28c691a76323c78cc44b03163c4a003c0070f8a1bfc33d86771de6069c0e681c9038a06fc1b983131e3209f479e8c5d070231a279ecf3d08963cac02a8f4f196a323c68a8bc701ca0b740638f409ea33d1c0564f4f9e560b5c1c0805519062ee407280c91e833d040564f4b8f361bc279ecf4d1a753c6679e87c503e2017c1288f4b1e313d361c08cc89e9719f433f86790c8e18cc2ce8af7070232cc6668cbf0c4e17044a54f498cfe19f43194f478de23d163cd86de9e7b1f140f8804700be095c1288f3d1e313d0e1c08c5c9e831b8479fce9702453cf612b86470b3a3cf4139827517c93cf633f86470c820f641f483e7004e05642be810104653c667958cb5191e34546348d3b05ba0154072844b02461bc435b86df1e3202b279dc1af036631e2799c00507a13cc62e08c709e5701f403f8c8c9d8b03440648bd8800f19ec33b800706e923e60cd8ede91771ea43764007800e19fc3e282c900be1bfc32380b1034e07340e481c5037e22ec03f82dd1e5623e412b82511d8a00f404e819f01fe009c1ec859c9e5733646308c87195a33c4066844b1e263c860c38189013a011461948f98dfe1f1445d82dd00fe06fc0e281c9039a069c058867f059223e465a8c8f18d234ec2258ef9178e00f404e81871e263c660678d369e2701547894ef980aa00bc0638ee780ca261e05688ff9dce1b0a47cc6ff0f8a22ec0f681bf038a07240e681a70cfe0b2415988ff0cf619dc1b9831311f123fe06680d1198523e616e807f0cf20e046418c5d1992039402a844b0d6602b465f86df15ee1adc65e86f1093604aa45dc1bf038a07240e681a70cf619dc68a8c8d18ce349c65982d700fa039402a844b019a02b436f86b70de23cac1b940078cfe1f1416486ff0cf2005c01080251e1e22ec77980b10172069c0e681bf0142027420e841f030e001c0e488f8800f0084787807f05ba23fc0038269191e34ec69980e5089613ac2e084091e3205c2359c2dd00fe19e422285c1130e0a6438e86b30dba02b40668c8309d6)) (q (ReplayFast.packedGroup 6 0x190433e8679067a0cc45428a8714c219c426884e114a614ac2888d50851f190433c867b051e14543dc81bb030a03a43db88ed065a0c3c46a47b78f6e0484193867b0a2a1ee40dd8ef08f7319dc33c828f129e19ec47d83570a2a3d3c64847a18f461e823dbc679051e145433d88fb0cee253c1ab8f4f0ebf324477b8c6a8a2b19e433d828f11f619dc4a783570a291cce3af876b0f6d145628a867b0cee0dd433c828f125619dc4a7867d038a073465185090a2224dc48f84cd0a9114566488ef70cf219ec14788fb0cee253c28a88c3064e23b228ac6790cee253c49586410cfa1ccc39e87b9064e23b475683330a22253448f84d10ce10a3e14783070a2a2ac455d8b9b174b2e9465b4e87883a35225d2c3811a5d2e6e77b86790cf606ec0c28f25004203a415786410cfe19e41658327061e259c196895e97270abc68b4abb9dee1f7e193870b8cf219ec3ef870b1d0d2ac61838c8f0a2a0dec648497380ae19e433d8eef047a3db46464515860e3cdc7e88c8e860f0a3c33b867b060e3cd414783070cee19ec1b9828f060e19dc33d837503920ca433d867706ea073465181c918b2069c7718c8304f609fc7e687c5190e2ed437f8c8d1e56112c16e8ef8860f0c1c32086470cee19fc33c8515192225cc17a87df06ae2e94192827b0496329c2bf8b9b0b4e2e4a4c9c24b064925ce28a8c91060e19dc33c835713251f7e1a986770cf20d5c54345159dee0c9c18386770cf21f7c17a899312ce0d5c28a8c6a8fbf0c9c18386770cf21f7c1ab8353150d1f7e19386410cfa19e4635851512ce1f7c10e866f1aa629d454285b315051f7e33c86410cfa0c344d28339150a19c426d84e10fbb291427b8a6a8a2b190433e867906320cb41998cff04f60c3480143078c8219e433d8e8712e60bd418385151dee0c9c512835b18d60c641968cff136609ec18646e98b3e1684289c4550c390c1e33d867915723a1c33b837306ea02e40e281c90c3a1bfc55885f504962aca147c6770cf6144c79a8513056208dc183867b0cf20a3c3ef87dd0cee32343748c8915620b640f781c9053a0de438f83130f361c5477746e98c82191c33f86790cf609ec643830d0afe1ba44d94ab198b219e433d8c8906520c645124513860e0a3c28985148e170d6c512451599223a1c320867d0cf219ec1ad8a25064a09ec186866f13660ce455d45138c8219f433c867b1dee0c9c51283330cde2aea183c28f060e145428946e9840e2ac228ac2b1046e3bdc74386790cf60c9c512835b1a5e400468b4513860e0d1e7fb8c90860f3d9c33b867b06e60dd47e681c906510a3e33b867b068e3cd433c828f0cee1ba454383470cf63f7432086470cee19fc33c8fcf04f63fec643428f85620d1c11b8c8d051e3cac76c86e91fe60c1c399873d0f72144c15982b7191e2fd477180d719063ddc62c8fa100aa1c2c3b387191dde322413f8bb5018e00bc77c8065086e1b0c05d87a9039a1bb4651851502511c2e7718c8318b201547d080d70cee19ec37a870b1f7e04a4022809d030e3b240eb80c706e62ed413f83289d93198428586908a270ac41a38237191a0a3c79586e90cee19ec6438fdb0cee19ec1ba8c590cf2069c0e681bf1946320c2898fef14c1144e02a85110a2604a437987890dc21c5c0568eef018e322413e8bb4868f1ba47f98c911dee31ac02a82b1046e345c1478ec919fe3bbc38c87670dea19e41958a61068e401476681a7038e35442888128a00b3fcc3748c911dee31ac02a82b1046e345c1478ec919fe3bbc38c87670dea0d1c18387330e7a1ee406f8123024e06dc33086909d930ac411b8d171dee0c9c7648d2f20030ad460583811e9a32da764c6410c8e19fc33c827b19ba0c342bf89a5040e29d2374cff31d921ba418990011dee0c646354feb9a9211146aa46e99dee0c4c8008c6b00aa0ac433c867b19fe401466e827d03e209ec5e582ad1a5e3fa468b80c9056a019460586c51fce1eac62086e901c20cb47f550059dee0c4c80082b10cf219ec8028ecd03760aac68b82b3056e34bc605827f1fce0552802c64103fe0c3418990010cfa19e40748c4106160ccc801c66f1425400633b867b038a0de2764cff319220c4c7644fff83d20ab2183cff3060d3fe607481849fe73fcc1a983571ff13ff601880689ff319dc33c8a871ff2321c32086470cee19fc33c8ffb861a28542bf820717253fe61a8832504f63fde1bd8c8e9feb0c546444ff386a63bdc1a88357068d3d360dd8f24868f19dc33c8327150d0c1e1a28347060e0c14181828f1e993fbe1948fcd04f6001a7a6cf4d1fde3cdc5da8ee319063bcc0d381c918b2015409186f30f121c5c7778381191209fc6474ff18cf60dd27f7c2b119222f2c7f68c0b1dee31ac0698831032e32dc0d58fe71882015409186ed0de61ea43c486e70e2e3fac777803919fe09f466e4fed856e0ad466e82811a5d3d367a68c911fde32dc0dd8f25181602fc7f64fef818e3fb277bc1c31ded3fb67f480530562019436186c50f521eac38986e91dde33fc7f58c0b056e0ad466e827b1a5d3fae33d8fe7188203ec0c38181030602c400a809c9fcf19ec7f34fe98cf600ac0168c0b18823f9e074819903053d36029807f0cee19ec79b8375034e07240e681bf18b2328c64180c702461bcc3c486e1015a3ae62238443087a) (q (ReplayFast.packedGroup 6 0x40d60e287b70f8a406c189816109a202e405a86770cfa19fc33c81f1049e095413d9035206617047e0902ea06b02e432386770cf22bdc2ce90310c3940ce18b8d48a06319f433f863a9edb0c4c3db81c500a63db418b8f38a04b02e4029867919ce2bdc20e8ce3070a126c1e74f39817202d433c8d4915ee10746a38025070a126c79c82549edb1f143db816109a207147b685c120370c5c68b4f6d86261edc0e280531eda406c81285871eca40bc2cd83171a8d40be18b8d54a04b02e405a86770cf2095431081f119f1406e04087c50f6e06ec0e281a7017219dc33c90250c4202043e280530b0e3d942cd8d47197a406c68d50259aaa333c696901b85b63be27b6c0b500a6095c127825303e2161c7b28f0519f209c46d34f058b36338c1388d728f6f3bdc0e28c6b03760ff61be8c5c8477161c12842398a7e1192054c16109a206ec0e381c51dee069c05c80530cee19e433d8239065602a411d8c5d18d631e406382df202a3c1480d87b7015a2fc436d86dd0dbe00ac3d487ab0f361b3c35887151eda096c63082ad18ce07bc1fe82450306161c0c38621011231fc149868b14553db633c867b1dde08f47b68c669e0b3bdc0e2823b18d606ec62e837f18d108ee0dd806304763c147d1c0c71f4632d2782c23b01523bdc0e282390656058426881bb038e069c05c80531e0a098412d8d2f1a7632d466c900f0f12409c8154f058152069c81282df0be13b9633c867b1dde08f47b68cb28be3014c7a987670e3208f400580031dc908ee05481c7034e014c33c867b0476409416f8f050be23d4c3b387191dde08f4816cf6d1a4d3d4e02986cb0dea3d4a782c23b204a0b7c05481bb034e014c06380bf17f23f9c8038c2f196603847778a4f9e0a048a2f8c23b204a0b7c05481a70172014c33b86790be21e243708717047a090c0048587015a18844b5c44b1db917c611d902505be02a477b81c504720cac0b084d10376069c05c80530cee19e48169027149e23cc3eb896b05ea18745458ccf0bda17c47a2cf45048525ae33b867b145608dc4b582931965293e0548ef7038a08e419581bb038e02e432386770cfa19e434585110a12333c31085a10a960f7c527502d847640940548ef7038a08e4195902aa04b02a477b81c504720cac0dd81c7034e014c33b867b1fd232dc6a880c700ca1b0c36386c90f521e6c3c486ed0e0e409c091812914ce037c2859024847707141338d530376096c133823b01523bdc0e282390656058426881c7034e02e40299023201e1e2481581bb038e33348138da0a05719dc33d8a6706ae287a814ccbf15ee32f2813c7090de6069c029867b024604a406f8505204b060c0c381d6a04733d41568d2aa04332cc1568cac8477031c66640a9838a08ec18e80a9203f099c6a9423b8376071477b8c5d18d608ec1bf901084773bdc3db8bf10056071c63c9015038a31ac16f81bb18ba031c0d38053203602b436e87ab0d621b6c3d486c30d9e058426880b10cf6019412b823b07fa060c0c38089203b0ac417d43fd9dee06ec62e80b90cf2008c06f80e9083a00446148c7107fa064404547b79dee071c63c9015038a31ac16f81bb18ba031c0d38053203602b436d87a90d863f9c614802d00ca095c12d8c610f6e2a1280dc07f00f6319c80cd00717e1405633c8443088e31c457b8c6e815306ec0e280530cf219ec18e8fe9196e031c03286c30d8a1ea43d586db0dda1b4480a80a905a60b646978d17046e401c15782b1181600840448187030540560e281bb196e031c0e38d51034e014c33c901518820384092849b1a8e2bdc6a48081202f110c0565015838a06ec65b80c7038e35440d380531fce302c03d80ad2027110c21e84471f4e3522808cd2f063a31a23dbcef70f6e3182807c2d903de01fc33b86790dc21c5c05682450b0e17e43108edd1b453c6e07281af00fe0d0418e816f1f9a3d2c37e4cd98cf219ec66c8f1b1a2940368068ca8855b07cc156500d868234b2805c41d1a65402639b874ca00f19e433d82c3055540167c280aca00707cc11646bb868202b435d816ea00302b42328e810db53d3606380bf195e3d346004ffb834e3c547d04ff39a2a0d0469742ad8cf219ec16082ac9fdf012c7e8c1f104591ba632386770cf21ba244ec34102dd216633b867b113a0d5c42c4c3380a602fc7e84bed805600b46198bed150a30f27edc0b105f53f4604480671f9f3edc3694fcd81ca048a7c5c341052d3dde3058f378cfa19fc3184f358cf60bec05880d703023b3407481a49de319fc33c867b11f70abc16647318f5a1cc2268c28f1dee145433b867b1e6a0c9a147c4d1185614541478151028623ec193428f851e2ed276cc6f30f121d241e94ead8f361d1c1e84b9b8eb61b6639b86d891f7328433b867d0cf219ec3248ee319060dd40e481cd18b2328c258854911f50a3e1478ca68daf1d9c36b4b49805600bc5fa8abb990e2ac606b82c705f50a3e13c828e89a30a3c19b84d0950b035c1638f8a89a303d4320830f051e19e4268833d1425253e26f84cf0a55134633c89ed0cee2854320867d0ce2134427089df0a561444651493798f21a2c63f492b8c9212dc0a484ae923f02b447fc8ff00cd23ee24b853d1691230e1c583ce8a2b1c2c28a47b987be12da3dbc0b103760bec16381a48a2b0a3c33d867706e6) (ReplayFast.packedGroup 6 0x1b2356c0a91922039403e81d10242073c06381a70172014c33b867d0cf2019c36187a90d5a1bb40088125070a124c20e852b1a9215341c4838b1a8a0f946a34d5b8cf219ec0f481ef17252d3e06381a7030e356c0eb87070f361b1c5a74d5b83a202a433d867706260dcc18e8c9101ca04840e781a700a614dc2958493024a1bb43d486c3169f074405481a1030e19ec33b831306e60c746488121039e140c063805300ce01b4017825704c22d3c80847058cee1bf437d879b0f561bc438281250bf3075c173c4930a6e14aa148c67b0cee09041898373062e33fa120c0c7024202a40d3805305220904644807d1f9a1bb437987a90f121b3c36186e10bf202b41738cd31a0300bc136806485cf031c058805305ce0194014802b18022a1404e8cfd058a3f52173c0a9191201f406380b104ae0b9c67e8a8505f6300415887b78056356a2fcc0b90c8e19dc33c8fb31f62344c6878621039a0cac67f902b0e1610046828af70b41090606380a9034e3c6c2fc8c8f0482321c1568c8d05b217c41338ca68483031c05481a70172014c33b867904b607ac2f88f5305c21d9c6548719048117e60d38f1b0f6e031c029807d1f9a1bb437987a90f121b0c37087170bf2301c680802b04b6019278dc0c704c20b4c2f845f980a6069c7e686f30f121c5c37687a90d86031c05c86770cf217e478d85f100ca0b84001802f157609061208f438b0e188278dc25b04ce408a6adc18b01112aee69682ad19f117e602981a71f9a1bcc3c487210e2e1b8403e80c7017202c433b867903de0b6405685f1048a095c2c382fb0c420ac414c8297201e17e41a081cd1aa91ede06381a700a61edc03e8fcd0dda1bcc3d487890d861b8438b8abb04ae098412d82671a022ac467a4d01834e02e433b867919b207bc16c80ad048a3d5c2c383558c42350a148c1d10152068414887b700fa074405481a100a6069c3db8fcd0dda1ea436186f30f121c5c55d825b04c2095c378879b0dfa03940c3835502e205bc2758b4f19b234ec14681cd1fe52d3e8038ab119e2335c0e68f1b19b92aee06381a70172014c33b86790be2019416982d905c2000c0178cd90482401c2c386211a591ede06380a9034e1c242f882d305b2323c8038c8c8e1302a412b826104b61b521aac187018e02a40d380530cee19e41aa87890de61c247e6812903ae3264249853715ee14ac64b849b19450d5606386c906aa0d6236acabb191d0d5637081d10152068406381a70172014c33c867b00620d5457b8419085a026c6ab8d5b055610ec68c82d901590d560178ce70daa095c13083548dab031c0d385f105be3cbc6a4435980a6019a1aacab11a650a460e880a90342061c0638121034e02e40298679191201f40728fcd0dda1bcc37887a90f121e6c36186e10dfa05bc0b882911a0a106421690371a010a4603e81a709d6343c0e6832b19fe1c2c1aa8401015902a605c86790cf63bdc0e281c7037602a43db835905220cac7a68cff1a1e32bc81e903f19f608dc15782b1004200940c1841d030e3414040837f205633f481390070f12300436a808885231edc0dd81c71dee02e433b86790f8a41243f7903505211fbe33e86790c9201fc0408cb31a3a3ef457b849b096e152c690853f0fdd0a4682487c506b21edc0dd81c7038a3bdc0d380530522345c65980c7169e02b436f8fa30f3600047a14b4f8f8a32cc05c86770cfa19e433d864905c634b4310859b0a96348425b8d1b0a7e126c5a7836115393e8e3db81bb0f8a32cc06381c51a2e41241ac81a70162014c33d86db0dbe1ea43cd86cf0d861bc4032812304ae037c1bf81831a2a061c17d905105620222148d04f06b21edc0e281a700a60a440008fe902460b6c7a84291a09e41241ac87b7038a069c05c80b500a619e433d82910306008401180df083a048c37686f30f521e2436186e10e920194056825705b60b741288d491aaa161c2cd8f651a8d0a460dd806305223e8c0e2829120a6061c82483590f6e058426881bb034e014c05686db0dbe1b8482887a90f361e2461987030de21cd415a8293025232d469781d70a160d9a829c2db05a234ba148c18720921edc0b084d10376071c0e28ef7034e02e402986770cfa19e433d86490522413c82880ad05b60b7414a8cb71aaa18842cd854b1a9a12dc6a3853f09362a72828c3590f6e06ec0e28ef7034e014c33b86db0dbe1b843d4879b0f121c0c378812302520384828902703ae142c1938a66a0a32fe47f38c2ea09f06ec826c0c72097032c6614291830e058426881bb034e014c05f8c3305620a4405686db0f521b0c03282571e6941260dd81c7038a3544823c37d19910d663db81c7038a0d6418b8d50a08b02e433b8679088211146b78da32087166c3104f6d8b8235f21acc0a9037607140d380b900a619e433d8f6d1e9a33fc6578fb1207a40fc67d8237055e0ac40108025030610740c38d0501020d643d586d101123004803904186fe33f21acc6dd06b202b281fc0a9207a3ec40e28cff1e9a069c029807f05b6247a81ec02b005a30047f38c36a077014c81bc03100cd3ec633c8fb09edb02e433b86791eda40d6225843d088e3b74310859b1ad13db60dd81c500a63db43a187a90d8640d40179037196e031c03282711aa540e61718d2ca06f0c5c3db50358f6e071481a831719b9)))) (q (q (ReplayFast.packedGroup 6 0x3b9a0c6cee5120606f40e481a700a6112c3db818d1d5a01f405686df0f361d1c7cd8fd5195e410467f4fd5a0323f54130825b19b140660e481bd0cf219ec0f481eb1ab60abc66c900f86fe32ca7eac44b034e014c03e80ad0dc21e243b286df0f361c5436d87a90e5a07240de8ef5047a163c189900f1faa32fc80ac4eb1ea5403e2c3844b034e02e405a86790cf635246a38d171a5e13ac15782ab004a0ac41f182f1092617d428d4fd586fe3d4c2758d329d5b240c0e481bd01523ab20c6c903039206f43db80a9031a3ab66488c8306fe323a3dbc44b1dca02a40d380b900a619e43db84d119123f547958c8d1fc602b42e08af7083a1b7c7ca8ead192d3f5605481a700a6401c1568bf5190e01ec015825b1dcd3ece36d87a90d8601a23dbc44b1dca240c0de81a700a601f405686db0f521b0c0c687b7195e3c6c81047b788963b940d3805300fa02b436f879b0e8e06347cd86e10f121d9436d87a90d861b3c48181bd039202a433c867b1f66403c3458fd509d63474155900705621edc60b500f80fa19e433d8d170556401c15887b718153f567728903037a069c28c853f1a4202a433b9007055a0684445818b1e362ff27d9c67719fe341467d868b09d6401c0d08c010316222a7cdc0b900a619e433d83f9083a00941c282af19f63d847de418d88963b940d3805300fa02b436e87ab0e9e1bec48181bd0392191c33c818d15ee169405c8679120607240de844b034e014c03e80ad0dba1eac37d874f031a10741c28af70dbe1e6c3a38f9b195e3d8465e4f9b94e2240c0de867d0a9619e405c81c90896069c029807d015a1b743d586fb0e9e063420c841f0db61ea43aa86770cf63e6c3458341156e2abc29f8fa70b1e34227cdcd4d0a7e117a0c6c07d0896069c4938f9b1a9213ac2e0818c9f3719dc33d868b0682139c55649278cf219ec4938cb69df717045534ee5920606f48264927997e0d042e084eb154d240e53882410152069c02986790cf631646318c7900fa240c80a8ee518ce0abc0f98c6104b6249c63f82e11df63bd406480bf203231a277dc58b18f9249e12080a918b229c463c80b90cf219ec7728c67055e009420e8c7109d6318c0f98c6104b60aac80a890300fa069c02986770cfa188430e85871f463bd416f82d318d631a47cd82f518ba31d42a5853f124d3bd677d823e9dcb09045388c79202a318c48180a918b201f40d380b900a619dc33c82d91dca31fc31085871dea08fc38c87670dc602b47d1c0cb18e93bd61338c7c9dcb090463182d914e231e480a80a918b201f40d380530cee19e47728c7109d617045bb868b18d63e6c62e80c7015a1b743d586fb0e9e0636205800d031a05c2772c9030172014c33c8af7083a31bc1c2858f07a21d2c3b3871904c608fa756c3851d5929c612081cb039a31ac0e083fc944310e405649038cf219ec0f481ef055e319a287c679088a11248144507855e32ca120c241024202a428387d70a1e32447cd8c828faf07040e68cb68a1f3e8c13181210482141c2878fa30fae0cac18c89028f331eb43cc863e9207356c072807d034e014c33c8903047a1c643b386e30dea04ac24d8d4715ee352422180ad01963532481c0b90cee19fc33c867b05a60b641708d2f1a2e355415782ab200e18740128c0b05ea10746a684331a92109446f47d781ca3e8c12081210172014c33b867f0cf219ec7cd837306261f5c65f84eb14420b4c16c82e1196a32cc6678237200e18745fc82f5198610cc21289029443014c07287d7197e110c03e81a71dca1c643b386e3209602b23ebc1a7017219e433d8af7083a32f4012849b055e04ac65986f305b23bd4777450f9aa23e6c66445079f46090409080a9034e0d4416f831d065640ac38585070a1e1f5c4b98a211a7603242f84a2192e60c7416f81a70172014c33b86790cf628845158a710ece1c6412185870bee18846d14a7180a61bd47e64a2180fa0b7c02986790cf60d040b48d27055e0aac80381e90562308411e80bf00561b5e04486d70e3123ce33b867b11e60d5c46e497384ce36823ebc07d063a0b7c0d380b100a607047e686f30f121c5c3908ee504ae098412d8cb520420bec3dcc1ef06821c2615882968a1f328c0e08c828a0f1c2c18e902b05be048405480b90cee19e433d86490a06141c287868b06ae14446548a1d0f721882287c0a9034e014c33b867f0cf21f5c538849b0a1e325c57b8a21193202b41ff86df147a1e6c21987150e1225ca538c6770fae140c09080a9034e014c33f86790c92296425b8af71932110c1ff8a3d144202b47d786df00161e6c38a823d0e1210ca510c0a901963272283c351024202a428181cf2056069c33b86790c9201f407284eb14420d5c0b4884f03b629c4282850714b23ebc25b80cb1daf2bdc6bc4a218a06048433b867b0c9228ac284851114423b5c50e4fa38482048405480b90cee19e433d8649191232bc7cd81c1065633fc6878f5309d6341457b841d1a0612dc012849b055e33ec1a08a1d06b62a7a7a9c6770cf640ac1a9835b15593d361588fc49e37014c12d802f00c92d3e7db872e8523039403e870502dd090606381210152069c05880530cee19ec120831306e60a4418e8c9100fa2d3c6ad8d4d0d5a00a4015802f0062302c66e8d45013e2a1421690111a9209841698439130e) (q (ReplayFast.packedGroup 6 0x126c20c812b1a3a0d941ae84eb15593ec602980b9034e06343e280a91e5619dc33c86210b0e1ab47b0861d0c4640ac0e08d271f62362a815d00100a602e40d3818d0f8a02a479586770cf218842c386ad1ec218743118cb319863ec616d8465015a14dc37290091f61400602980b9034e06343e280a91e5619dc33c86210b0e1ab47b0861d0c46400481584650a6e3ec43a387490f361e2436f86f3015a0b6c6468d27039614ac6339035892640b607281249f63014c33b83d307a2124c1c5852b1f6140ae80086ad06aa02e433c86770c42161c054818d0f8a3cac0d380531b16348464e81cb06820b6c63a86b704e20a44675818703162a1460d500180a602e40d3818d0f8a02a479586770cf218842c386ad1ec2187431182391a420b6c13c86b69ec319e43ac875b0f361cdc3a386e507a202b41c2838b05b6107468e4ed99e56323464e82db153b14fc80046ad817219e433b86210b0e06341e580a90f8a3cac0d3867d0cf6192435684d1192232346538c9d037e07240e68c830a9612dc62c8ca304f214fc24d86b7052a2a72356c0b90cf219dc3108587034e1ab46a981c9039a31f47b08da08d5b02e433c86770c42161c0d380530d5a3a1c8158cb7037a31ac0728ed8a057069c02981bf0392317413c80e5093601b44c181249d0f1f5c6a881bf19911ab605c86790cee187431186210b0e069c0298e870a0607344818d4d01ca1ab41e887430e921ea43c487550de6119417381248d5b001400786ac9d0f02e433b86790c42161c0298e8704f201b436187a90e860f441c58fb09d0f02e433c86770c3a188c3108587034e014c74381c920563d860728f609d0f02e433c8d4d0a7e11943ac879b0e8e0f441c2838b1d0d40ae05c86790cee1874311805318ea14fc13c846500da40a67db87589ec3014c76c4355831a02a40d380b900a619dc33c8f61191e0d5469781c9039a001c6348d3b0c42408c07285871a62111c76cc49b1db204921aacf61017219dc33e867f0cf20d547ab8fc11a850d560c687c51ec234540548c8f068202e433c867b06aa34c457b8d332046350c2e0902789d22a9a811c6770cf2410a805c2db06820034007817508060a721aac0a9031a1f147958f611a2a0b6c0d38053015a1b7c3cd8747017219e469f835507a20e141c5900a86ab02e433b86790b0e16241aa502186fa32d280cc0e5062e048a54fc49b0d162a7a7b0c0b90cee19f433f86791f823d82809c2770d6f014c35b450f888a143a7b0c053015206341c080070f8a09041bd8f609f6302e402986791afa2bdc20e8d6f070a0f42287c6790a1e112c7d84fd58d160394275817109f614627d8c44903821aca7cdcaf71af93d863e28f2b034e1f5c65b8c911aaa345c6a881bd202631ac05680e50dba1eac37d874f1e66170427581711e7314042044f33834e404c05686df0f361d1c33c8d491e722bdc1898d471dcb126c7d74a71831a1f1468b80a91e5602e40298679005e07b40088299070a170474349739e6635d42208d82920735440e58c6a8f6f1b6c056450780a601b2120d05305aa345a0c6c903037a090465780c70152322403e87b7034e014c5388d0f1f6202b436d87a90eaa02e433c8677031a187431182391a1109063db80b90cee19e40c686210b0e240c0de8a710152014c1208ca3199201f406389730a0e3ae605c86790cee188432385a11b162bdc21c8d7c92e7090453889728a0f069c05686df0f361c5433c867b1dea3dac81642418f6e02e433b8679031a18842c38903037a02a40d380530cf609042838c83018e3ae476e82af004a07a420e8ef50102326276ecf2b191a07bc77a450784821edc05c86770cf206343108587120606f40d3805300fa3b74283904b1dea110c22390288a0f19e433d81e903de141a76ec07d04821edc05c86770cf206343108587034e014c323867b018e16841e58af71dba07a400181ef055e3ef42218ee69dbb3bd421e8cf5888635e2120c241031a240c0de8a710152098412d8267199a329c69f80b90cf219dc31086470cfa19ec2d08cf50a96363c57b82ad0a7e360469584eb1d5b0d0455042418f6e02e433b8679031a18842c38903037a07245388241034e014c3af8cb71ab6354403e80c72026407c77a47b7817219e433b818d0c3a240c0de81c914e20904054867d0cf63ab416f82d305b21d7c65b8d511a2e34bc155900705ea354c0d08c0b0a96353413387b69d5b02e433c8677031a187448181bd039229c4054867d0cf632246578cff1a1e0b6c16a8cfb19fa0aac80382ad05ea34440d08c0119a6152c68482710f6f062c29f880e831b240c0e4818d0ea71d4c17082e319fd1d4e68982df1aa906367728903037a072453880a9034e014c33c867b031a344c6548ccf1aaa368c76e807d015a1b6c3d486c30ea634b415781f31e3633e23a9c0a9195201f40d380531dba02b436e87ab0e3a1bec05c80b10cf20d040f7829705623b840b78173001a13ac6c18af7083235d420f87531b2506367728903039229c40548679031a343c6a88ca30f6e349c1a08ead088a1124359c6b31af93ab63db8d2703de02a4651807d034e02e40298679015a1b7436f87ab0f361c743a3829d0b8235f457b841d1ade0e147b047b78152328c03e81a70172014c33c867b055e00940f9841d19e235f412d802f088a) (ReplayFast.packedGroup 6 0x2a40c687c51e56069c029905b20c602b482c83cb0cee19e432484b7039e17f437f5063815206343e28f2b034e014c36d86dd0f521eac36186fb02e241760008066a0b7059478c80a31f620d94054818d0f8a3cac0d3805302da3cb4056904f20b30734828cd1705ba3552827c18d0f8a02a40d380b900a619e40e786ff05ba319c693849b09d6418468e86f3083a1e241c28749079d3cb605181a70cee1b6c36f87a90f361c0c3788f2d0a0607343eb85f9920617e48304f2d8dbe1e6c3788f190152069c02986770cf6073c11d8c6d9e5a3f3211dcf191f62063405c80b50cf231e42758c71083a08ec1c78c6c9e33028c7d88365015206343e28f2b034e014c09081c91206345c6aa82dd015a1b743d5874f20723c646a45039815206343e28f2b1f62069c02980a306ca355468b82dd015a02e405a86791e67107411d838f1a8905960518365079602a40c687c51e56014c33c864902d2059481c81d1037a06fc0e08e8718d612dc68b8d5509360b7459f85c11e6540e653881cd06ca29c437f81c9079606343e286770cf2192425b8c0f0bfb0b746338d2709362cfc2fe8b42981f29c40e48355031a061c0518fb101521f1479581a700a602b436d86df0f521e6c36186f1181e062c6809061093630845428cf11df309b477c4d0180a62fc45428d0118c1303e0d380531d0e31745f6c49b024929c60c380a31f620d941aa80a9031a1f1479581a700a6345c6aa8cb705ba06240c580ad1882302c36e8a851f8a1eac66e82b10d621c7453840a39f620d941aa80a9031a1f1479581a7016a014c1a8902b015a1b7436f86e10f561e6c3c486fb0e3a1d1c3b28f2117da06f40e089370146303c0b790690016038c072829718520ac483288bd18c20adc5f84c0f838206f40c687c5015202e40298679201a0d0481c8c671a4e347424d841d070a0f3a49bcf2b0cee19ec6078aad02ea039449b4c0fa01a0d046338d270d16126c28d40a3830e02a40c687c51e563ec40d3805306ca40ac0568f2117da07040de86e10f121cd436f879b0e8e1b743d5871d0df60d5405a816920d2303c8289059209e028c1588297204a07b463040a3817202c433f8679013a028c00c8049083a10ba827c649079612dc33b867b209e309c54f8bf0a0b31f14815827b150a3b4c8278c2706261a2c1b350518c920f2c25b86770cf6020c0c7904f18ae2a7c6144c0f816a02c40d3818d01521f1479583551f620d948158053015a3c845f681bd038241a482886df0f361d1c36e87ab0e3a0d4405c867f0cf24194835905b20c6417481282b11f8a303c82c8432a04b02a40c687c51e560a5c14d81ed19f233c42e09024a0d702d40c6835506ca0d4405487c51e563ec40d38053205602b47908bed037a4194058867d0cfe020c166863105fd41a632483cb096e19dc33d8d2d18ce2a7c693506584f60c9c7694f219f620d940c680a9017202d433c904b083a08ec1c78c9497db02a40c687c51e563ec40d3805306ca40ac05686e10f121d9436f879b0de22fb47908d2d1a4232cc83290411a4e1a2c29f85189e432fb4054818d0f8a3cac7d881a700a60d9481580ad0dba1eac38e86fb06823c840b7506597da02a40c687c51e563ec40d3805306ca40ac05686df0f361bc436d87a90eaa02e433c8d211966410469384eb0a7e347422f905f883e106282ac04901393d36659818918752fb65f680a9031a1f147958fb1034e014c1b2902b015a1b743d5871d0df63d341a081751e43002c14b82b11e413d360c380a9031a1f147958fb1034e014c1b2902b015a1b6c3d486c306aa32cc0c58c05150a340466b4bed830e02a40c687c51e563ec40d3805306ca40ac05686dd0f561c741aa82e502d2415482f9065000600bc5f68cd717fa3d3414b5067883e117a832c0a9031a1f147958fb1034e014c1b2902b123d418e6338bf118c23f14384c1ed0e1141860298124a0bf062c6598cad03da0adc14b505d817202c433c8419013e305c2758c20a0b706343e2836520563ec41aa80a91e56069c05880b5009a01146029051181d41661c7841ca0ab06341e580b50c8e07c413d9054a0af095c03450558b3a0942790c0a9031a1f147958fb1034e014c1b2902b015a1b743d586fb0db61ea4361835501620bec12b827b00d20004015802f02de32b47908bfca0a3014c05686df0f361d1c36e87ab0e3a1b6c3d486c300620e1c1e880690b0e095c12881e9203a0a5a800c053002e00a4800504f98f2314461080e5031e05ba825c18d0f8a02a4824c4d11fc632a2821c5c108154106054818d0f8a32340d380530396319c7e68353052140fe33b868b09d6222a81cc1a7037a07046338d2709361a2c275851aa0570b6c81c423b8dbe1e6c3a386db0f521b0c1c2802500a600c403483d104ae08ea800c06904ae09427d8c365089210ec6c94365879602e4031867906ca110421d8d790d5b10741c783f086cb02e433c86770c3a188c3108587031a02a43e28f2b034e014c35683651a56363c16d80ad1ec21b7c230879b083e1d1c20c83d1071636021b2c6ad017219e433b861d0c4618842c380a9031a1f1479581a700a63d848008fb106ca0f4c1e8849b070a0e2c20e8c71037a32fa1b2cf2b034e02e433b86790cf61d1c3a4879b0f121b7c37980ad05b632cc6468d21037a1184633841f01ca))) (q (ReplayFast.packedGroup 6 0xd543848af7113a3fac0728341155a2a9c0ba85fb0dfa1e6c378902f1f991c266ba8973087e3e9a1aac9270a1e02e40c680a306ca07342fc81cb02da0d5405487c51e56069c05880530cf202b436d86dd0f521eac36186fb0e3a1d3c39a870915ee31b4072817506823524796904298db31ac638900b20851c266a383410e11249e28780b9031a028c1b281cd0bf2072c3e28f0b124d143e05c818d01460d940e685f90f8a408c68d87051a8e0d04782436582da028c054818d0f8a3cac0d380b900a619dc33d83650a1e17e40e486ff05ba319c79e8d0102e21bf43cd86f118d934060c687c50a1e0d9405c80a30bf21bfc16e8cb30392319c1aa81a700a619dc33d8187031630145428cd7005e09b403286c30f521bb4636450f86ca06341aa80a31db605b405487c51e56069c0298679015a1b743d586fb0e9e143c0e486ff1a0205c400680e518de319c57b904318e1340633c8f2115ee0d5478c80a9031a1f1479581a700a602b436e87ab0e9e1b6c3d486c302da340465f8f312085340633c8af7030e02a40c687c51e56069c02980ad0dba1eac3a786db0f521b0c0b68355031634047989043182e2a1477c8ce69e63014c796c00500cd3c860c380a306aa02a40c687c51e56069c65e8c6f0316304c5428ef919c53c660c380a9031a1f1479581a71966319c0c58c05150a3be466b450f8dc21e243b286dd0f561d3c38e86fb1e56069c33c850f02e605c40068f190682351c6aa8af72086352278cc6e10f121d9468b8cb31a4e34b434585190a7e3482287c1a7016219e40c3850f0e6a3c646a38cb715ee06240c58d491882302c2e080450812107c04f4f198cee19e433d83410e122ab45538af71dc31a2c7b64735999e35547708341056205d400582968a1f345c6598d271a5a1a2c0ea851886cf1b94056416d814602a40c687c51e56069c05c80530cf205b40de81bf038208ec2fc81651db60d0405686dd0dc21eac3c486fb0e6a143c1b38af70fae13d4072816e8faf31e42758c708e07368c27585fc86cf1f140b283411aea35bc637868b062e0d9a287c0a9031a1f1479580b9014605b40df85f9034e014c0e08edb015a1b6c3d487550cee19e430e90230c4635bc6b484eb08c2417c6b2416d814606340d380b90cf21f5c0e681cb09ea17e40b687030e0a2bdc8118feb06822274148850e913b31fc2228c708523014c14847058396073405180a9031a1f1479581a700a632f4637889d01ca1c12381c7c51a36408c78545f98bf20b6c16e8d47204635522fcc7c51a2e346c811902a82db13d43eb81cb039a028c054818d0f8a3cac0d380b900a619e405686dd0f561bec38e889d15ee408c789816d02de002c072829d1e6231fa0b6c7d709ea3c4c36f879b0de21b6c3d48703039a140c0d3867702da0d042fc8cb69e271b7c3cd86f1039a06343e28d17208232ca44ecc6f1a36351c072889c8a1f143c66746b58f361ad2785cfbd088a34b2782c18701460d54054818d0f8a3cac05c80530cee19e43109023197a346c0c5870918261c7c542879b1e0a3c2a786d02b20a11c260c38cbd0312062c6228c13150a3f143848ce2924f02a40c687c51e56069c02980ad0dbe1e6c3788c6720363f323ebc0a3015206343e28f2b034e014c33b867b02ca3b6c3eb81cf06ca1bfc16e80ad0dbe1e6c378892718da31e2493c927031a1f14051816501521f5c0e783650dfe0b7476d8f2b034e19e42758f0d15ee32fc7898c709e1b028c054818d0f8a3cac0d38cbd1e2631ba493c0a9031a1f1479580a31db6069c02981650fae073c1b286ff05ba02b436e87ab0e3a19e40c381691e1a249c6b74f0d82d2061c054818d0f8a3cac1aa80a31db6069c02981650fae073c1b286ff05ba02b436f879b0de21d1c36e87ab0e3a19e42758f0d15ee32fc63881890316311c60b8a851f8a0ac48124f0d82ce05a40d386770cfa19ec63790610a0a14442a58aae86cb06340518edb0172014c81183651ae61d6413c8f0c8faf06340518edb0f8a05940548f2b034e014c0e4823b06820b6c05687d70dba1eac37d871d02de00040058297056202a40c687c51e56069c02980ad0db61ea436183550162415c17d4edb817219e4607896b1ade41147cd4c0fa04635bc21e8d688faf061c0c687c5014605940e4823b05b60d040548f2b034e014c33c80ad0db61b743d487ab0eaa1c741b287d71ade368c493ccc915ee06240c58d7d18a230842e08fc505620a6a3ebc23b0cf213ac2fe837d197a2bdc49345fd8cf23b6a1b2c0a3031a02e433b86790c3a408c3118d6f197a08e46b4423b8cf2351c6a88af709d635220b2cfbd09d6349a051c0a9031a1f1479581a700a60d947d880a31952323479082dd0159028e0518365031a1f1433c867b0bfa059411d8aa70fae073468b8d55207229c62e08d488faf17f40b286790cf608ec5538677155a3c641b283cb0152191c0e786ff0bee1674552423b8bfa059478c80a3034e014c538823b039a1f5c1488c6a847717f478c8fb106ca02a40c687c51e56069c02981cf0dfe08ec05682dd209e2cfe0728c66847729c42fe8f2d01ca08ea538c5fd1e323ec41b2816714e207348278c0e8bfb3c640518365079606343e286790c9207440df81c11d0e345c6aa903918d612dc24d8d490b8213ac59f416582ca3c640518fb106ca) (q (ReplayFast.packedGroup 6 0x33f283fc53509260f3a669c6db0f521b0c02986790cf60abc0f98cd3005e09ac03443fb80a602b436f879b0e8e19e433d858f1e420abc69b81e91dfd059e03e8053015a139c05186790cf60ab480382ab055e0ac400e81e902ce41041fd8d64a08319dc33e84530a6a41042984bfd81ba15321fdc6dd0f561ac436d87a90d9e01f40298ce3182600bc1fd416780fa014c05686dd0f561ac436d87a90d9e2ff4017907d1a0a30041c58166a0fb014c2c7825b1de92ff636e87ab0d621b6c3d486cf00fa014c6738bfd071600ac0b3c167011141e6171807d0362014c05686df0f361d1c05186771a3a33ec83c8d1b1ec6114c7ba8c66a0f3163c7908d209187139c4618351014634b46c187c520f225cc200907b9ec60cac38550799a5a1f1468983510ea606c403e8053015a1b6c3d486c320ce350c67cc26119f13dd629a80e5063a124c7d74cf980a619e433d8069005600bc6138f7519f1419e36d87a90d8634b43e28d131e362aea461c1b100fa028c33b867908ae14c429b90670f8a408c30e8d1b20ea188c46187430f521d542328d20a0ef0c742f85075a0e23594839c4391ad141c6220843b1af141be16a82df19f9419e05190671e1141b633b867d0cfe19e47e0506b80a619e433d8d031a3634c4834c2af04c207a411f48c38cee028c22b85350926014c461818ca0cf19dc22b90658a6a14c4323867d0cf218842d0906380c24106251854d1f47037405d4f3d81ca249e18e8fae89cf19e47d184e71e7a2bdc6b7904120c62adc6a8892703523b8c66449279b460b74224807d0146014c33b867b015a1b7c3cd86f1124e343c1bc831306423f3463c492785ba11244934ab7a0c601f40d88341156d418e0658d8a958319dc33e867f0cf219ec3148637158217dc55c4ab78cf22bdc6d18d6f08920b7402980ad0db61ea436f879b0e8e1b743d5871d0eaa362c55b8f190b12368255bc2dd0cf20e14007841b053a107c55b85ef08c141067d184e71b4619e479e8af71ade112403e8d27208235546a881b1015141862d2905b8b1e2aca493c07d0146014c33b867b1dc60de466483130352249a6aac0a31de50fee457808907f6059e0b380108c033554314860120b3014c33c90570bda416282bc0530cf2415a82cc46508c2141420f83cf070a106a82bcf1907a60e142829067083541467718cc2a09f028c33b867b06ea33fa826c38f2097035c21a4a9f953e10726aac0530cf2144428483cf08be0e1420f841a8dff1bfc6aa48ab8cee19e44554ffd80a6344c6a18d6304c23ff255bc67915ee19f433f8631156d41162c48d2aa083032405f80cb1a4234dc8038c1a915f00ac04648ab915e22ac2f688a4a073163c12d86b6a05f0dec69950258b12360255bc6770cf219ec55e8647158217b42ce8ab6a027360c32386770cf616947cc8ab6955f35e433b867d0cf6152c65f853f155d05b602986790cf61f141578d0503e60b840b64fb3862a34127d1c67909ce3cf457b8451083210746b7841f070a3e8c6c54fb19f6e1c7a7d1c43b019619dc33c861d0c42188c2c384611d063c627b6c58d1b413da6064844120253cf627384e91af93ce61338ef49e4310e40298f689db719dc33c86210b0e10e4065807d00a60b6c05686dd0dbe1eac3cd86fb0e3a1d1c38a900b1e3235bc8118d0f1db6368278cc05307a13c4e1588f828153014c33c867b0f8a0abc68781f305be02a46784f0b819202fc6034f058eaa118277fc2611de93be61bf8cbe9db7099c7b54d01887a032c02984650a0a0f4a636cd79087a063254fc01f017529c61ba8d48924f07bc1318eff01591f7e33d8679055e0094228841c8523035405d418d80a619e433d8d1d1af21f1406582af1a0a07cc16f816d99ce02a6056825b005e3eca051c0a90146032c64e80a30196063405c86790cf605b40df81c105223e9c3ef8709124e29c46a88d7d1b460d0477d4a71924e1f7c05180cb05223e9c0b681bf0cee19e433d8a9f154e2ab4636868b14e131b605c818d0146032c1488b3f8e12364a54fc16d037e028c065892706823532493c18d0146032c44ec7c51a411f7e14880a301963e9c6bc829102da070405c818d0146032c38487030f8a05940df823b037a17043ef4709a04635a2382cda3093631fa287c649079612dc33b8d1718ce349c696849b0d162d0a1b2c6770cf62a7a148c64902da07040de83cb096e06fc05180cb031a1f147d18d21052219ec6a68d8b0682126c54d429182da028c05c867903820f2c06580bf00c6362c60d84eb1af2106421683f082db4134051c18d015202e433c80a302da325c57b9023209505b605180a9031a1f1479581a70172014c0b68291037a06fc0e085f91db602b436e86e10f561e2437d871d0e9e1d94287902306ca05c44938b3e86cb19e42878af70e0a0d9463680e502ea0d046a485c11e710d9663f83651aa91c1668b8fbd18ce349c7ea8d2c8a1f31bc68d8d4706cb03941aac34102e90a460b680a3015206343e28f2b034e02e402986770cf219ec1b281cd039617e428783550e0a2bdc38489270df61eac36e80ad113a3fac1a08aad154e0a442fd8cce924f05c40b980e5068231aa384c0b9031a028c0e685f901521f1479581a700a63c2c78980ac86ab143c1b281cb039a05b405180a9031a1f1479581a700a619dc33c867b124e) (ReplayFast.packedGroup 6 0x19248118d4706f20c8484ec4c909652ff627380a314e2059c5fe86ff087e427484f50a18eaa119284fc7532135427633b85310a6a19f433d8ee306f215342528328a137104c2738677014629c429a849302ce01f402990659a8e3d8c63580e5035e3e460568f4702492ff653884e70cee19f433f86791f822b0633b80a320c9104e538816717fa104c7c8906d000e3532372c38507163e9c6bc441397fa139c33b80a314e214c429b85350926059c03e80530876104c3e290930dfe001c68b8d2f05ba18a423287590eb61e6c39b87470dca0f4c056816b15813e860b086770cf606a47d08cb721330c841bc5097899215325feca7109ce19dc05185350a623e4433e906109922ff284ac0d720c1424e21d86770cf2187431086231d07161c7414f91879629c40b384e700fa014c7ec86ff0892104c7c88f750e8e1e6c36f80ad0352421e8279051196d413e7718d4c9eeb11241e58677014614d424980531eea0e141c58fa71f320f4a7d3c67908393e461708d089eeb11247ba441382ce0f2c5388fd90dfe11242738677014614c429b8535092601f40298fa708263e442c7908719fe0b7477180ad035232ba7c8c05314e2139c33b80a30a6a124c298853702ce0f2c7ec86ff1f4e104c22486470b4a01f47c8904ea10f0f2c33c867b1f32163c20e8cfb004a0aba827c4491f023a0e1e98e8308c9104e22483cb0cf21b6c36f87a90f361d543a3845f079e0f4c20f838508263e627d3c167079629c47ec86ff0892191c2d284e70cee028c29885370a6a124c03e805307160f3c3a187470f521e6c3aa86df08ca117c1ff8abd1f2305ac05682e1209d2af631186770cf219ec55e85f515293b164a2894b0bee254a5ccc0a300a634cc6828f9904c22e6255ac6df0f361d1c36d87a90eaa014c33b838b1e420f3c2c7849319fa14ac314908694e3139c2278167014619dc33d84e914e12a5633d8f8115690fee54a807d00a60fec6998d0504c218a47744a9585ae0b8467e4a9380a6018c68a8cfb04c2163c7624a918cfe020c21284330cee19e433d8a93152a17dc54845fb80560e2c212808b0da61b443cd87ab0e8e1d5c461416789ce028c0b380bd019202fc0658d37208a0d042fd904b20c23e9c7c8507b863a41c62e08a249f23412c1a885030cf219ec6b48d791f224234684806106560c7481a8a250b82364a825c4531ad117ee2738167018e02fc0658c1b019234dc8228341017a028c03186770cf20f2c2fd853120c2412c20c8cc3085a150c1f7506180be02ea2fdc4e7089e17ea825c3cb1fb20a766bc8d930b820a72822cc1b200e34827ebcd2d200e309a2fdc167019613a46bc429d8796191c33c867b20c234220b3c4e7014619e414e83f915ee113c0b385fb0be235a459fc6770cfa19fc33c843f1f8217f22fdc16709ce19dc051829d089e19f433f8679089210ec6c985f11f81059e273867701460a7422785310a6e14d42498679083a0e1420c841f02ce0b6c0d8807d00a602b436d86df0f521e6c3aa8747208a117c7d345f18cf210741c7801f083219fc82580ba853b059c1a081b109ce01f405180530cee3f5c21b8535092641c459f8d6500c23d8c63880e5024a1bcc3c48721053a408c6c1843f1af10a76638843705b60d4405186770cf6341419581ef063a0a7451585f10bf609846c190351a652cfe2738fd720e210dc222843908022cfc1a880a320f635a281ac6470cee19e431090410b413f5e0b382db0362139c03e80a300a619dc05686df0f361bc47eb84e91aca3d8c229903518e1424633b80a30a6214dc847508b8cee028c81285350926014c816908aa11f19dc33c87090c3a188c232508d9f2231d2845cd751ec631fa79ec1b100fa3cf2844c06120813ce602986770cf218842c38f391b1d409622984571ae93f5e0b382db1fae13a403e81b100a602b436f879b0e8e1b6c3d486c31e62409478c507f808e02927ebc16705b601f40d88053015a1b6c3d4875509ce028c33b86791fae41fc6c184570c3a14c43118d79210f14dc232507f80be059c16d807d0362014c05686df0f361d1c36e87ab0e3a1bec36d87a90eaa1b0c1a084e7014619dc805907f1e42230c1e78587083e0ffc212849320020a6c29a82b10166115c0508c269faf0f2c27386470cee19e48438d8308ae3f5a843c16705b601f40d88053015a1b7c3cd87470dba1eac38e86fb0db61ea43aa834109ce402c83f80a300a619dc46183cf07fe124c14e853503de115c689507f8146014c33b907f210b115c6c948c380a619dc1e782e708bd059e27386790cf6059c227841d004a230c15783f91f7a10ec69048c3889e19e420e80250cf60abc461504580a60f3a461c6770146113c29885370cf210741c28419083e0fe47de8f750e861ea43aa845f1a41059e4618167087e11146bc416791860b8c0d884e700fa028c0298677015a1b7c3cd87470de2059c3e28d1d19a6346c7b18453206a319a7bac0a300a619dc83f4cd38f8a34848228f2082cf230c171807d0362014c05686df0f361bc427380a30cee41e40b38cd3210613a46b28f6308a63dd463850838146014c33b8d031ec6114c6319035a06a14d2840c493024941a60299011025231a2669c2e300fa06c402980ad0dbe1e6c38a86790cf60f2c1fd8d051f3241a469943fb80fa014c05683fb19a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b62205d0891fb106360d880a902ce01f4029845308ae113c3a980ad0db61b7436f87a90f561e6c3aa874f0e8e06346818d051a260e2c7f288c2831b01f40d88053015a1b743d5874f0e3a1bec36d87a90d86115c229844f02ce06346b2840b079a10120c6c07d0362014c05686dd0f561bec36d87a90d86059c0c686b7868241740ba418d80fa06c402980ad0dbe1e6c3a3906720f2163c15686b71e42096c67340a982ce01f40298679031a02a47988d571aa233fc6a381b300c22bdc6a4909b0ea61bfc05686db0dba1ea43d586c30e9e1d343dc509b814619dc33c861d0c42407c2c38d1705b2428a798c679087a10e43594d57836202a40c6816700fa028c02990a50ea602b437087890eca429c0308d571a1e344c34585190a7e3e8c6574d5780fa06c402980ad0dba1eac37d86db0f521b0c0d8816700fa014c798909b068205d40008d56a13719e457b80610dc21e243b286dd0f561d3c0d8816700fa028c33b906721361a2c28c853b215205b480f840508b62dea854cfbd1a4a10141f284211a31429e32386770cf219ec6b78d750b4a1a2c5b88aad16ee1fec2f6834116f6407c68d50a58362059c03e80a300a619dc33c867b1fb2187431080610c46161c80f90a51a1e33ec16d8341015a2ab436d83df0f522a6c3aa850b08c942960d8807d05be428e131909f80a602b436d87a90d8601a40018ef4a03f19e433d82ab19c70bdc05d40a9831a059c03e80530cf210dc0548d511a8e06cc57b84551a921d4c37f80ad0db61b743d487ab0d9e1d3c3dc800519c6345c204c5c108461022671c6790cf6401c1558c0b0562109404647b9a086101468b8425200e302a3a6c053000a407c03440a9886e06340b3807d00a619e40d887b90ea602b436e86e10f561e2437d876519c62bdc054874ca13735f46938405200e10946104d638dba1eac38e86fb036201f42fe90672016358a3a6c1b1086e01f46878d051a261a2c28c853f0a763f543a68cae815319e457b86dd0f561d3c0b386770cfa19fc7988d6301521a2c5bb83dd16e217b43188b7a815306c421b816700fa02a26b1c6dd0f561d3c37d81b1086e02cc0b3807d0bfa419c2028341083e108421281731ac6309c0c390878092027a054c0a91afa410c693507d8d16146a798c6db0f521b0c02980051aaf098c0344ce382ce191c33b86790cf635bc6818d750b4a1a2c5568b7716e20d042f68d1b16f60ab415582f519c6096c49847b9836210dc03e86790cf6114422a8d651a060b7c05686db0dba1ea43d586cf0df61c743a7840b080a00148058d1b200e0aac60982b10119102e16f80b300fa107c21084251aae304c80380491a361ee405043cd836201f40298005201601a468d825b055a338a0c6c16700fa014c32386770cf20f2c21d818d1fb21d4c2d283cd1aa233fc37f81b30b1e02b45b88b6b0db61b7c2f787a90f361d543a384650a161b621e6c3cb031a3f643a9843b00fa028c0298679036202b436f879b0e8e1b6420580dd153e1b7c3cd87470dba1eac3a783cb0c8e169421d816700fa0f3478c8f311f32163c2028fe5a08610947c6ccfb200e3002798c6df0f361d1c21d81670796191c2d283cd1e32344c756c58d1b4d0f3633b838b079a35f46c18c378d162dc2205c43b07963f6436f879b0e8e1b743d5874f0db61ea43aa86c302ce19dc33c8bfd0816106420e841f070a11847c68f18881710ec1e5816700fa3cc478c8f990b1e102c6878caf0bda08e25fec67d0a96059c33d8da3199e419c29f8eac8db30f2c1e783d3070a0e2c7d38f991b05063621d83cb02ce01f402986470cee19e40c68d5119fe06cc36c86ff0ea616942c780ad16e22dac36d86df0bde1ea43cd87550e8e119428583d28db310ec0b3807d00a611446a4838b0db23c8449bc58d1aa51b663a287470f561e6c3a786df080a02b421282d90947302c8038d16831b10ec03e8053036206343a980ad0db61b7436f87a90f561e6c36186fb0e8e1b642498937094605040338005005a3c6462b858f186d128e05b81670146128a49bc07d0362014c05686e10f121d9436e87ab0df6059c0b086790cf624dc38280a9055a0abc24d8c6103d241f463146d98dbe1e6c3a386db0f521b0c21d80531e5a0f3a0c6c1b1087601f40298bfd031a1b6405682df1a1e126c24a874d98c6052468646d9831a2ff4228843b0796018c36e86df0f561e6c37d874708263c64538814907e9063622881b1087601f402986790cf63d3405682db05be063467d838b200e0aac1e78c0105621d3421286d9115d3d3602986dd0dbe1eac3cd86fb0e8e104c1e74bfd88a206c421d816700fa014c33e867f0a962ff405682db05be06346878cfb195e401c29f84331802109456c4bfd88a202dc21d81670146014c36e86df0f561e6c37d874708260f3c78c8493094629c6538858d1a1e126c6314a719b42126c63e44e7816e128e2518325027d128e0d8807d0cf219ec01080df01ce0abc0ba817106823d32209c1b102ce01f4006838b02ea0d040c6416782ce104c06380cb210d104e6aa81671a9a059c53884e70cee028c29a853108262ff484f86ff087e1f14249807d0cfa19ec84d83791dc60c4c1908fa10a9a128c68d8c6f05ba3f9284dc16714e2139c33b80a30a6a14c42098bfd213e1bfc21f85f92135427e05186770cf6) (ReplayFast.packedGroup 6 0x14fc7d18cbc86ab058c05487c502ce01f405180530f721ab478680ad0dba1eac3a7800d1a2e1bfc3b185f11a91003636f879b0e8e1b743d5874f0df602a43e2816700fa028c0298677156e14d424985f1079e1adc0068354956f059c03e8da31a4e2adc3b18d7c8d5b0f2c05487c51a561ab46a84d2b8146014c33b85350a62124c29b90928d5b018c33c8d271db61ab46be47b982c602a43e2805f02ce01f402986790f723c3405686dd0f561d3c5fe8d170dfe1d8c7998d4897fb058c054805f01463e8c37087890eca140c05487c502ce19dc33d8bfd0d162ab428c83410a7e32ca3dcc16301521f1402f816700fa028c02986770cf2187431187b919ea3e8c65b4cf58a060a5454e47b98152058c33b86790c42161c30e86230f8a017c0518fa3079601f402980630cf21ee446180ad0d5a104a3dccf610471058e05186770cf60dd40b147638716410a3a8c6770cf62ab4550850b1535058e0b1875103621fdc2298d468ea3058c05487c50ec63c340b3807d00a619e405686dd0f561d3c3a884099a2e351c37f8af7081235223a8c0a90f8a1d8c786807d00a602b437087890eca1b743d586fb02c6059c33b867d0cfe19e433d8d630b121b1c1a08aa7155a17bc3188aa88d8f349c2298d1a8b131f1403e86770cf61a2c5568519068214fc29d8fbd1faa32cc7ba8d2482c71d8c05487c502ce01f405180530cf219ec2c481b11f421fdc68b86ff089e35241c585c10f722a9c3a881630f3617ec44286c71816066c6208cd3805a019a2c4c0a90f8a1d8c786816700fa014c05685890dba1eac3a78cd31aa21bfc2278d4907161ee2669c0a90f8a1d8c786807d00a602b436e87ab0e3a1bec36d87a90d861624059816718da0d040ba8001001601a414b8257203931b63e28d27089e1ade36f879b0e8e1f148338cd31a3916263b1807d0d6e1bfc63685891aa531b602980ad0dbe1e6c3a386db0f521b0c7968f188d6f01f402980ad0dba1eac37d86db0f521b0c0b386b70dc21e243b2816720ce1a2c29cc5390a311d8e05487c502ce01f4029845708a211543fb87631a8e346c6b2834105b602b436e87ab0df61c743a78d568fef06c40d98d508ec7115c05487c500fa014c67a80ad0fee01f40298cf5015a114422b80a90f8a059c14a88c30ec60b6c6a4838b1aa609e463687a90e860f3c24d849518d605246a74c6d80a63b823b1c0a90f8a01f40298cf5015a059c22b82951186114433b86791a2e31b41c58f450c32188c69582790ec614ec69285070d861ea43a183cf09363dd60a48c668ec701f402984650eb21d6c3aa879b0e6e1ea436387010ec601a428c800106c205d214ac67d03a214fc2a582949e8b1f1402985871e4234ac3a182790f523b86361806c99eb114422b80a90f8a017c0b3807d00a619dc33c86db0dba104c3d487ab0b0e1b0c3aa86fb0c324004311846108ca33d46a88d271b420d0413c8175000201a267ac41f0cee19e422884130b0e186436f879b0e8e02cc0b380531dc23ce46a48d530716109413c83cf1816142c67a4f3982ce19dc33d8f4d0682142c5564ee1883e19dc33c84510826161c30c80b302ce01f468b8c6d1a563d3421282790a16301467ac93105ea0282461ccb705b632ca3fbcd5105b6349a14ac6770cf219ec5508b6716c60a541b08d1688271b7c3cd87470dba1eac37d8f211e32104c6a440a9814619dc7f880a88db33d14056416d85b23bba054c0a902da3532205c6ff0716163c7be416d8152059c051816d086e1b6420587f7118635a23fbc4491b251b6621b86790db225ac6d18449088a3e6c85346d9886e19e47ec8af719ea362a0b6c1b1015201f4051805302da1fdc2058753015a1b7c3cd87470de21b647ba908302da02a43fb81b100fa014c051840b0ea602b436f879b0e8e1bc436c8f750cee14d424985031e7a4232461cf6306563d4a36cc677014614d424980530db2422a3fbc1670c8e19dc33d845308ae42148258d090b4a163c552835716e105b60548d09036201f405488c31e72059c33b86790cf61fdc57b8d9302da0d045538ee1155905b633c8af7079606c403e8d8b207e05b47de503f80c2028c05d816101ae03748228cc30342062c81f505d80c2191c1c2859f07c51fde05481670146191c33b86790cf616948538d930b1e1fdc5b58aa516e20d0434585ef1a4e407c5b64f39814619dc33c8fd90c3a018480f8d091a420b7c0f78f38918706c4054816700fa014c33b867b11861d4c05686db0f521b0c6c58d091b261a2c55683411a420ab478d8cea9fcb0d046abd00b158305cc2808404918706c4054807d00a6114422a8d791a1235a41c582df015a1b7c3cd874707a206362c68d8e815302a40c68437087610fc21c8ac10bf906360c68cff0152059c03e80a300a619dc46185350a622b0424985370ea61bfc83286470cee19e41e5874d0b1e16943a18b7116d61ea42f790a09187059c03e845308ae113c6a386ff1a92163c1c58f210f721d141e6c7ab0e9d063605480a3031a10dc21d843f0872102c2fe418d8152028c33b867d031a14d4298840b0ea6418c33b80a30a6a124c205807d0362014c05686df0f361d1c3a686dd0f561d3c38e86fb0db61ea43aa86c30a6214dc33c8d031aea117c20f83cd083235921e6c16700fa0f3421290431826401c68d474d80a6)) (q (ReplayFast.packedGroup 6 0x2b437187670f161b843c487650dba1eac3a7806d02ce41f434584930a32180c22d905d0809108e00687c519fa0a3417181b102ce01f402986770cf219ec22982af19b234ec0f4825b0d163bd416acb770bda2dea036cd55000e00340b3807d00a601b416a87c520da090422b845108aa1fdc6b28d471a3602b436e87ab0df61c743a7900b084610123a6cf5918d50b56006800700da41b4006816700fa014c33b86790cf6115c22a87f71a06351c16f8261015a1b7c3cd871505aa161c30c86231dd20ac47a982ab06263bbc68d42d59a06014c7b5906a80db0034698845520d9001e00682d51ece003433e867f05aa18dc00381670146014c33b806d0f8a2a4c3a681b10fee1bfc29a85310c522e6424985371d051d3616a806d0f8a3c340b3800d0cfa19fc31b8a93000e01f40298679015a1b6c36e87a90f561d543a7874d0dfe345c314876308c2417c6a4474d85aa01b43e28f0d00fa014c05686dd0f561c7437d86db0f521d543618167001a19f433f86371526001c051874d06822ad23a6c6771a5a18a45bd84650d1614dc2988d2680db003433e867f05aa18dc00383cb02ce01f402986470ea6169403680ad03621bfc5cc8d2e80db0f2c32385a50cfa19fc31b80a30cee1b6c36f87a90f361b0c3a3874d092614d45b6806d173318a4552406d80a6344c130806c96db0f2c32385a50cee34bc67e8d431a76104e345858f16e10b56006800720d902a6006867d0cfe18ec55a4007801a059c33e867f0cf202a43e282d5000e18dc549841303621fdc37f8d17089e18a455bcd490b822dca209c167001a02a43e282d5000e19f433f863715263c3403e8053015a1b6c36e86df0f521eac3cd86c30eaa1bec38e874708262ad41a086ff0c52119427c8460956b059c03e80530cf605d45548001001601a41758296952719dc33c867b1fe6350c5538aad0bf317bc55444138cfa19fc31b86770cf2345c68a8d2d0c522dec5b9868b0bee349c790844f1a390b5605480a30cee19ec22b82d50fee426479d42d5814619dc33d837505a90fee69d849b18d10b56228800d00fa014c33b867d0cfe19e416a905308250b5622880a90f8a003403e80530cee19f433f86791a2e345416a841281530f2c006816702c2191c33e867f0cf202a431b85a515260fec0d881b30dfe2a943148d2f19fa34ec2fc858f089e2dac2e08b98954b19dc33c8b7b16e617dc5b645f980a633f466c85f90b1e096c35e43fb9e5e00340548a9307f60a3403e8053015a0f2c32385a50cfa19fc31b8167156e2a945fe8d0f19fe344c2278341156a3e6454a4aa58796191c2d2867b19fa3fcc6a1858f15492ade146800d1526059c55b8bfd19fe1b946894bfd80fa014c05686dd0f561bec36d87a90d86059c0b08261213e01a42c780010dfe40340ba4ab79a5e1b946a14a939e5e1d4a1fdc67f001a19e433d816101522a4c15582af03e60b3c158802500fa014c05686db0f521b0c3aa8ab717fa0fec67c8d1297fb19e420d841f085a11843148ffc95270f2c32385a50cfa19fc31b8a931a592ade67e8cd92072350a054c0a30cee19ec22b80a906ea1fda054c67b014619dc1ba80a88bf3028c33b867b06f20c4c67e8cd904b63d72054c457001a01f40548d0f1a76354416f82611eda427a054c451001a01f402986790cf617e405482af03e62adc67f8d2f19ba0b4c130802f1dcd2ade006807d00a619dc33e867f0cf241bc209c0ad0826161c47cc63b0c3117e622880b3001a01f402986770cf2414c05686db08261ea42c387550c32188c23284611e72107c67f8d491a5e109421082611dd2302c7898d4481531144059800d02ce01f405180530cee19e468a8d1719f60b5413080ad213e1b6c36e8f4d0b0e1ea43d5849309361864361872d0df6319c311806905e2139c015802d0562301447c8c3a801b028c054805f0f8a003421b81630bf21c2455b86ff088a17c255bc96b02ce028c35b90411ad117e60b18437088217c62f88d7882c710dc21d843f087217f481185f11ac9003605480a302c600340d8904f1f41003605186770cf60dd4006816301521f140b3807d00a60d5438485f9015a1b7c3cd86f11a9a2ff469086e51b250d5682583551a421ab46a686b70dcb19dc33d83410d162ab2356cd9306ab11546b4400d9aaa058c05487c500fa014c1aa86e51e1a02b46a6800d00fa02a43e2816306aa1ab4372c0530cee19e43108d210b0e353437282db1ef90d560b180a90f8a01f4029835515823c340568d4d0dba1eac3a78163158202a43e2816700fa31b455b844f210a1d8c6bc4ac188ae362a1aac16301521f140b3805306aa35340b186ad82ce19dc33d86ad06822ab43458d928d5b058c44e80a886ab01f42288d791a9a34841c582db068202b436e87ab0df61d3c56041638152017c051816306aa06c47d18fa0881314d484e853086ab35540b180a900be01f4051805306aa17e405686db0dbe1ea43cd87550de210243568bfd1aa241046a34bfd8f8a017c0b380a30cee19e433d86b70a6a422c2f887b906822a9c2e090411ac91ee624980531a3612b48168c668d6f19e433d8d6f1a4e368c57b83411df635f2356d023212235ba204c07d00a6058c05483550bf202b436e87ab0e9e1b6c3d487550f8a059c33c86ad17fa1022356c1630152017c0519023211e) (q (ReplayFast.packedGroup 6 0x9c403447b9800e115c0dc8451086e2ad4051867b14e234143b18c991afa0b7c03f87b894e3001c22b81b9086e028c33c867b15523bdc0c28021055e29c416d8bfd85be33ea538c38b01022ad402980bd015a1b7c3cd874714e20f3a554c00708ae06e421b8ab519120b7c05e818d8b1a329a0b1cab5000e028c33d816319223c540c2801b01d21afc003875f19223fa42688053086e114422b84551a9235445548d4682c72ad400380a30cf606340b18b6d993a2ade78a8185003603a435fcab70175058e55a818d000e028c33d86bf02c6408c64b8f15030a41840748ab682c719e455a818d1fb22bdc03086bf0cee1874310858702c60b6c03f80070146014c81a81b91e6202b436d87a90eaa2db48518d0496db188c55a800709a20ffc23046bf8cf219dc55a818d0c3a188c310858702c60b6c03f800700a610ec69581b9015a1afc36d86df0f521e6c3aa87471a02118482f8d7c956b001c05180c7017e032c6618c1b1e4a32720c6c00708ae06e422a8451086e02dc0b182db00fe028c029867b015a1b6c36f87a90f361b0c378818d16f62db464e8ac11dee061455a8c7496f7001c05180530cf6325c77b818518de008406f80e9188a00b45bbc06502462dce12b8313049d2db600380a300a619ec35f8c991afa3bdc0c28c71156b037c5f6418d82c601fc16d800708ae06e421b8053015a1b743d586b108aa114455a889d1a1206346bc4ab580fe001c26880a300a619ec64b8d031aca06140f7840301be03a4008802d1889227600384570372114421b80a30cf61afc64c8d7d1a0a1ee677b818518e2037c18e8ee482c7001c051867b113a1ee43e28d21191a058c78a818501d22ad48308ab781ae03740d24ab5800e323477b8c670cf6028c0c280e9187600b4268805308a2115c22a87631a4e1f64554c40300cf126c0338a93879e24ae78b86c28e9b001c05186790cf632443a68d168f73227400380a30cee19e43dc8fd90c42187403083cb0b0e407c7de8d2119f6020421c82df208206e485147b9913a001c228845708aa1ee43ec876303720b7c0c6489d817e032c822418d810210dc0038053015a1b7c3cd87470d7e3274560818d1dee3d9463a47d9800e028c33c867b192e1d3468d47b9800e028c33c867b19121d3467d4763800e028c33c867b193234743a6cf5f03091afe00384d107fe1aca0dcc1b5037231e477b8ca28d67020402986770cf202f405685870db618643d486231e0917c668e82ad19cd02f602980810d7e3c82003c0bd000e032c063905082cf33fc37f86470cf216946a3858f16d502f60518167000e032405f80cb017a19e433d8d371a9a364c82283410dca2a9c6c585c11af2113c2f845f99e4e1d1205ec007019602fc06480bd02ce028c33d8d371a9a41141a087d90176115c22a8ac1000e032c0638cc302ce19f44958751001b137c2a24007801a001a16ac6790d65001e16a80070cf2364c22484450b133b5c6b445199eae350a006c2d5001a10dc83642d59aaa001c6a682d50b12001c0068167068219dc33d8aad0cf22a9c33e867f0c6e17e46c942d585aa14643e2837b1a2d1626003858900fa014c16a800d0a321f1412080ad0dba1eac38e86fb113a3534003800d02ce01f41a0817502e6002c0718187052e0ac415a82b31896306c675906d009602cc04e46039f6a344a2c4c1b11a99146600381671a9a10161928f5285ab001c0068d36800f003433e867f000e18ec21f843b087217f421b86770cf21872054c341063a287a036c6791ea9001e006806d1ece003433e867f00da18dc003816700fa028c02986770cf60b5405484050f8a3c3430181b1015a1b7c3cd86f10a3218a42118aa90d6e0d043dc85348a3301b420287c51e1a01f40298167000e003433e867f0c6e0b5430181b1015a1b743d5871d0df61b6c3d486c302c21d8a202c0a905aa003433e867f00da18dc0038167014619dc2028519036206bc3a687f68a3301b43a982d5001a19f433f8637000e059c03e80530cf219ec28c86ff19fe180c3148b9904c2161c7748ef505623ffa28cc06d05aa003433e867f0c6e059c33b867b0a3218a45bd835715511466036875300fa014c05686db0f521b0c16a8d1304c201a4001851881530b54006867d0cfe01b431b800702ce02a43e28f0d0c0606c42c446038cf21bfc6a38d170c522bdc55b458980fa014c05686e10f121d9436e87ab0e3a1bec36d87a90d861f14006867d0cfe01b431b800702ce058430184530d6e16243b1cd2d201a2ad2301c67b1aea346c3148341155102a616a800d0cfa19fc0368637000e059c20284530fee19e40b3800700da003433e867f0c6e0b542028af70ea601f4029867b01521bfc67f8d490c5209845b98ee90b820ac41558d168153059c003806d001a19f433f8637080a114c33c867b01520abc0f485191a26108c687451980fa014c05686df0f361c540b38261047a0c4c7a940a980fa014c05686dd0f561c7437d86db0f521b0c006867d0cfe01b431b800702ce058435b84231a5a403405444238cee18a43458b7a880b191c6ba85a517310b56006867d0cfe01b431b800702ce01f402986770cf234bc6988d43152606c457b82e30f8a34cc0568cfd0dbe1e6c37884230a3234ec34582d50809146605186770a6a12b42499068880b06c403e805305c6) (ReplayFast.packedGroup 6 0x2f4033875306c2028c356825a874b014c63f8d2d1a2606d418e8b490de61e2438b8eef04ce369a18fc67b0146061406f8ef7000e13440298081088a170467d8c67063a048c37987890dc202b406380bf19663c94602431b800e06e433d80a3030a037c77b80531a5a368c5a4807f12d61bcc3c486e10d6602b212dc00709a2028c02986770cf219ec64b8ca9191232642c480610102111415690070556407c8208c8717ea02ec0dc8ca303d6096c05f82f30d163bd42f68952817b019c3a98361000e028c02986770cf219ec05e853509261ffc1fc8419083a107c0128023070a0e3c7668c95195232247ca803108920f543a187450e961ea43d587670e7e1ac438c83a7074a0abc00384d10aa6014c7958c8d03de3dac7dd801104ce096c18f831b08de3e3a3ffc3610cee028c05e8535092614c41e580670ea619243ff8ef721391ffe1e58973000e014c6548c89193216242c7838b055a0f54643874b03d6096c3b38719047d02f60338647079616943a98361000e028c02986770cf206e405e83f9083a008c1c28ecd1952328c7ca84490d160f443ff87470f361b7c55a80ac817b0d8405180bd0d5a2dea3ecc67b0146061406f8ef7000e06e463f87051a260c747d786b3818e02fc49340bd80ce001c0dc875306c2028c35680cb079625cc0038ca9191232642c780bc8d5b19ec55b4589800e41221b0c00709a219e41b087d90f8a1acc3568d210b821622359c0b700ce2dec77b86b296f7001c64e47d9800e0d8455481b900ce028c33c867b0ea61f6464e8ef7030a008406f82af1f4a2ad45b64aa9800e134405186790cf642142278c9d1af206142e08021055e34823ecc0670c8e0f2c2d28361000e19dc3248d93193a34246c5858f1dee1a2c63a84b709362d5229cc6470796169469386af0a710d8605b8067000e028c32386790cf60d843ec81b916f61f148158aa91dee061401086d5186e2bdc2ce4c3787ba11625bdc00706c21f640dc80670ea62dea3ecc0b7000e134405190252082113c3ec85c11ac92dee06584370146014c33c867b15523bdc0c2802101be0abc5b683f915ee3ef46818c6f00fe0c747a04b6d886e001c26880530ec601fc05686df0f361bc45a485c11a0a143c6384b4980a631fc2878d128ec710dc029876319f6319c040831d015a3d1c7dc4aa9819610dc00384d100a619e433d8c9719522bdc7f18c99055a401c1558081190e2fd415880ad005e10947c2808c9537032c21b8053017a1d8c538cc470f7301fc016891e86c3019c1b08ef7011e02dc359c67b0146061401086470796167436a4163864e093a047c67b0cf2028c0c28021055e037c77b800709a20cac047844f02c6180e0da8c7f18e217fe2e08c6682c740ac0658437000e134402981630d5e01fc05686df0f361bc430180530b1e31fc287c31d0245058e1e586470b4a032c21b80530cee02f46c18d050ec631c40f7807f0bfd023e77b832b0796191c2d2867b0cf2028c0c28021055e40ac06f80231e2a061c0658437000e134402986490372116425b841b083e1acc0b1850f00fe02b436d87a90d9e1d54230845f0a6e14fc3a88293011e1ee42f68927999e3c9461347b98cee2dc42858b3c8d67001c0dc83cb0c8e169481580530cee368c6938d0f18f201fc2c781ef0bff0c742ff8a8082c740ac065800709a2014c0b186af00fe02b436d86df0f521e6c3aa874708be41642828c7f124e344a357cd2d0b1e33ea0b1c3cb0c8e169481580cb00a614e403f81628a7319dc6968cfb18ce1a2c18e8a8086c3032c21b800709a2014c65482e306c21f147958fe3089e06e465180ad0d161b6c36f86e10f521e6c3c487550e8e1d9482c853886c3001c65482e30796032c21b84d10c8e19dc2d28c890b1e1abc7f1844f19460d8461b46af800e014c1569007190e2fd412d86ae86c3001c6548c890b1e0f2c32385a505c6032c21b80530cee06e422c8ca30d161ffc0b1c0ad0db61b7c3d4879b0eaa1d1c82b4067800e028c33d8ab502c6324478a8185003603a435f80070ebe32447f48053086e114422b84551a9235446a3838b00cd058e00380a30cf60d845b6836101461acc3dc8fd902c601848208f308f7319e433b861d000e028c8119061192e037417c82f71e69058e33c867706c21874310858702c62ad400380a300a63f640309041203e06e47a9832b1dee322465382df04ce3b72359c6790cee187455a83cb08763f64695800703721f143118ab50146014c83080dd05f20bdc79a8ca31db2320a1b0c163156a001c05186770cf6192421b845108ae11540dc8a710d6632745608d791dee06140408c75096e037c24d8b4315360d843dc4a71800e115c0dc8455086e02dc55a80a300a619ec3ec8c9700fe0b6c77b8185015a31bc06f86db0dbe1ea43cd86c30de2048c5bd831d1a051ace003845703721154228843702c62ad405186770cf619243598763193235f403f82db1dee061463884b701be126c5a18a9b0f730d7c7d746b38f721f140038457037210dc05b8ab50146014c33d86b31dee061401080df0daa161c79080bd0e920b6c3c48d2718ce1bcc5f646d5864e0952359c0810f721f140038457037210dc0598ab505ca014c33b8679191a0b6c35980bd015a107c21084250b0e1b6c64a8bf50c321ea402480a10d860bd46538b490daa)))) (q (q (ReplayFast.packedGroup 6 0x14c33d86490486023c78a818508de008c06f80e9083a106c21b844f083e12dc12d826106c202b403f807b18ce349c6028f250fdd0d8602986db0dbe1ea43cd87550de20c7c63a8bed1b150c7e314846084c3014c69687b918ad096e0c3800709a219dc69d8c6907f630f468a8d430d160d94016807f052630cc4c2809b180d023e00380a300a619dc6478c591e5632a40648449015a1b6c36f86e30f521e6c3b387550e8e1e2c0478fa7070a0f3c249849b0a6a328a121c00700a63bdc6478f2b1952032422480ad0db61b7c37187a90f361d9c36187550e8e1e2c0478fa7071e40dc64a408f800e32a42248c8f019219f433f844f193a18dc6518601084501a6228906c801319e405e8af700ce001c05180530cee002405380ab0372113c29a8fa70d66124c1c2838f1dee32546478c97191200c41308a9300d10026033906f0cf202f457b83f9000e00240368c971a06032477b82610e95002603380bd20de090c33c8af7014619dc33d864900123bdc0c2832b00461074047844f18ea34246c98d8b096e0c74345849b14b10026837824307f2001c0298ca9191e32247ca84490192098484f86bd001208fa121c67915ee001c051805308a21f7c7d38023071e3b3464a8c8f192e322464680310192098403486c30f521c4c0c68f6a817b001c26880bd04861f142c48ef70c0602f412187c50b1219ec051818501d2019c237902b04b6014c18f8c471a3a00b403f8361015a10dc59f8d7886c3014c47f431f817a090c3e285890cf6028c0c280e900ce11bc815805301020c7c1d280ac863f001c26887c500a61b6c3d486c3063e17041b0431f8db61ea4361805319a6315a121c25b017a019c00380a30cee1d4c1b18ef71e2a090c0da81ad037231bc62e845303c214c2121c067017a096c3a9836308de3bdc121873f00d9090e05e875300ce096c1b18ef706560c7c12183a5888a10e46c94243846e0ac4040867b0146061406f8f15030e11bc77b8053015a1b6c36f87a90f361b3c36186f116920e94121903d0112300403282c51f95090e0408053015a1b7c3cd87150db61ea439686cf0562001c268826105e217b47a98ef504860ffc00181eb063a023463082c517e10e960298c690a1e33f218fc67b0146061406f8ef7063e0e921b1c007014632a42c48c8f1932325c6448081088a0d8c0da81b91ec631621b1c0c900a602b436d87a90d86098406486790cf63d7c030800700a63c6c0328c87005200c40f98027071a325212dc0bd00ce001c268825b0f8a162477b846f0636180c2c4867b01460614074902b079625cc029836307aa29c468e43d58cf6028c0c280df1dee40ac00384d100a619dc0408409015a1b7c3cd86f107aa420429a43d5a056014c04080ad0db61ea4361800709a219ec051818501d23c540c38aa907aa17ec2e0837f124d0d8e2c4867b0146061406f8ef7079625cc00384d100a60d8c04080ad0dbe1e6c37884090a72170438281248a73014c5f68d26881317fc63f436380a634746388d7d00fe126c7c8431b9a6634542e08d4284b70f2c05e8067000e1d4c1b18ef704b606e4359808f1551096e03380bd0ea60d8c33d80a3030a037c0108ef708de0f2c33b86490ec6102405e875300ce0d8c77b846f0cf6028c0c2802101be1d8c1e5897300a61f6405686df0f361bc435680bd00ce1d4c1b18ef70fb219ec051818501be0cac23783cb12e6096c18d8237056214e23ecc649079612dc32385a50102360c6388d7d1f32126c3f8453984c20f2c32385a500a61f64774858f1f020d4c36c431b9a66404463483fb01023eba12dc3631dee11bc33d80a3030a008406f8763079625cc029825b0a720c6c699807f03de3e6477f47638cf219ec1578b6c86c70f2c32385a512e6001c33b867d0cfe32a46478c991912163c3b18637193a2a543148363173d1d8e2c78081000e323c13080c900a60c5436c474ba0ee31ba39fcd0518e2098483b46b3800e028c33b8649036a06b40dc8c5d0a6a14c42a184b288df028c06380c91eb63c2a12dc38b08820204837867b0146061406f8ef700a602b436d86dd0dbe1ea43d5879b0d861ac4378871504b611bc356cc631f5a0492237c67b0146061407480df1dee014c0f78011005a30f46148261063a3bba12dc67b014606140748d1518763e7467d40bd817a019c83640bd80ce001c05180530cf219ec05b843708ae115455a81b9017a3bdc0c2802101be03a4157824104b634c46b28c6f188a020401680ad0db61b7c3d4879b0d861bc47ce806502462dcc681425b80ce19ec33c80a3017a061401082af048203a477b800708ae06e405b825b0daa161c2374241a0a6090468a446f9536363c6908d791a6e01fc7b443d5956a014c1b0ccd31875096e33d86790146019c05e818500420abc07480df1dee001c22b81b9156a10dc029906f0ec601fc05686db0f521b0c12d8ab51a12312c7ce8d3684b7019c837800708ae06e455a867b0cf2028c05e818500420abc77b80df0ec601fc195889d1ea502f60038ff680cf001c26880a300a619e433d8067017a32443af86ff030a3fa4011825b00fe0b742e08d49083a10dc2278ab51aa206dc48f425b8e9a02f603380a30cfe19e41b080bd0f8a1ab42c48419083a413483040bd86c2001c05186790cf602f412d8af7083a325c011818484b7) (q (ReplayFast.packedGroup 6 0x13ac20485c1080603946898da3204a07bc29a84931e7a04ac37986f10f121e6c35c87210dfa004414b816f005202141588187013a309a273c0a900da01a419586470cf216942738d4919fe351c37f8c6b0b1e17047d444e780da191c2d280a9209201a4195867b0682139c6828c711b063e6418e8a2289cf02a4036904900d20cac1a084e70c8e1694287851b862e318a287c6790cf60c746378c7f0812416a273c6470b4a19e433d8a25144617046898ead1ae9134600386790cf62f045d8907b17d102a6036904900d20cac68b8d1d19f6319c696831d01520f2c05e8007178a016c820429d87ce10ba05ec6771a4e05943458a668153191c68d85a50d5e13a452f406d80d20cac003806d192232645da805b01b602f46448c59063a19240048c97096e328c24d84e5149901b603486770cf201b414e806108aa188405483df0a6902a61ea80a8853b0cac3248009096e02a414e8d4919fe351c6a88c6b093613ac18c8a4c853b192400484b70cf60d047a987d7053a34146b28d7d063a126c50e429d8c9212dc33f86790cf61f5c2758d0f1ade0c745128a1d07fe126450d8d9707d610ba054c32b000e19ec5e08bb1179614bc054406d8656001c5e28d171a3a33ec633805b01b60c7403680bd88aa02ea036cc670c92002468d84b71a4e126c2758a4c80d301a40369049053a02f2237cd51196e19f433c854b1a9a14fc5b143659b4619f41b240bd817a036c02e80ba86cb152c1b28d92853b01b403480bd028e0a7222cc5c108172af455c4355862a344a14ec06900da10dc0558f2b06aa3d8c7b8829d1a9234146b283a51b0602b436f879b0e2a3ecc7dd429d80da3cac03483551ec63dc4281843701560a7467f8d4706c2102a14ecf71086e02cc09086790cf60d0414e84e9154e170466780cf015a1b743d586fb0e3a1cd40b9429d853a42321aac45907960d546a48d7d1b060d043458aae86ab19f42a583551aa2108e27486b686ab19e4275835506ca32dc37f853f0b822d8a1b2c67b06821b94550853f199d02f600386470cf219ec5e08bcb17aa2fa41a085c1154e14bc7b185a520b62f42036c05d00da037405d806d000e02f40a38bb4817b115c036800706ca02f40a38be086cb001c0a38bd4817b01b40348f2b017a1eac3a2814709d611547b88457086e001c33b867d0cf62f2c5e8834107162ab41b28aa1029215121b2c50b079d02f621b81470e9e1c7437d84eb000e3f945e5406d80ba02ac003806d176a327464180db017901b603480ab1e5619dc33c806d1fb218847b1858706ca343c6be8cc91b16368402b81ef08720fee13280cf1de90d967b1805d000e0d941ea852e86cb19f47b1854b00ba001c1b2834117960f5606d80ba86cb0174003867b15421d4405d84a701b62f7429d8bd880db01a4055845708aa01b41b083a506ca33240678ac0874b35e40678cbe86cb0d0418f867d0a961924275875106c7052c25743619a9a033c65b431f800e2ee40678bd880d3001c5e2814700d109863128a7c80d309840038bc501b6323402e8f2b017632cc68e8d2d088a33ec02b80ab00d202b40678d2080d334b42228cfb00ae1b7c3cd874700d21b1c1c586af07a101a637087890eca1b743d586fb088a345c34584eb00d2146a130c007178a036c02e80bb1a3a323468b845704b7349c121c4eb080902f6067806d017502ae05582db05b233fa055cbfd1a2d01b622a8f7108ae10dc79580ad00da02f40558ff5192102ae21b84551ee202b436f879b0e2a115c0558257031a33fc6a389371ed506361898f531f6613ac18a8d0e815710dc22a8f71015a1b743d5871d0df61b6c3d4875508ae02cc18082fb0c460ac405583411a9a32dc11c8d50817b10dc22a8f71015a1b7c3cd8715017a322464b81ef031a091205ec43708aa3dc405686df0f361c5436e87ab0e3a1bec22b8325017a095c7778cff1a0a405468740bd88aa3dc422b80b305f60ac4055834119fe351c6a981ef0b1a0912055c297001607bc0ba8d0509d6343a051c6e90c3101b637087890eca1b743d586fb086e345c68e8c8d1a42349c65984eb0a7e145c034c49309cd019e3c486ea8013115c7ec40079aaa001c05180530cf219ec0338009192234bc3af8ef7030a11bc010802301be01a46a48af7083a106c6a3843708a2113c20f874d055e3c3437f8d5100fe06dc1b080ac80d3001c004875f192219ec051818501be006c010806708de3fa42688677010201a467f87c51a2e09042e086ff011e01b40db88b51aa101b6029806d0159023e21b84412046351a036c0530db61b7c3d4879b0d861bc45bb40698102001c004875f192219ec051818501d2310478a818700ce11bc7f48d2f1f3a1b143d586d100d206ac65b8d4d1e4a302c212808a80d3019c0048d2f000e1d7c648867b014606140748c4108de3e7436187a90dda1b6c169808101be014c33b80ad024a10dc22184930a6a3542004c067000e028c02986770cf202f457b80090f8a0904034806d014e02ac0dc844f0a6a3e9c20c86b309260e1420f8ef7191e325c65483cf193a1d0c740831e80db19e457b83f9000e028c02986770cfa19fc33d8649011e17f40368c971f7a032477b818500fe008c20e841b086e113c20f80ad1ad218dc16a84b70db618a4211868b0f522d6c3aa850508c5023e33c8af70146) (ReplayFast.packedGroup 6 0x596014832b0012059c03e81a70162001c33f80ab02ca07042fd86b306821ad46318bc11a1232bc02a80e5007a10e406780ad0dba1eac37d816f030e0a7614e809e8d6b070418a81ef00ae02e433b86790c42161c0d3867f0cf613445128a1f048a10bc20087190ece1b8c05683e7063d1ace0e086770cfa34846598cfb18ce10e40678f3d092614ac356c4df0a9917ee33f867b08660684356834109a21abc18e8d09195e17ec60046af8cf6317463a85fb17e11ab66908cb319f63014633842503160c7441e416580520cac0b383cb000e19fc7a9852f02ca02141a083fb853a1342014c00902ce1904323867f037a072c1fd82ad200e15fc0d08029064a050c1f38f531f8613ac42c8da119e215b46af402980fa001c5e08ba917c22f645dc831f177a015c16f8443084a00a21fdc009039606f40b383cb00fa02ac1928603202a343c0f78057039606f405c86770cf218842c381a71d7233246c583fb1b41180e33e854b0cee19ec6908cb302ca349c29f8a5b16ce0d7c55045fd8cf630846648d8b0bf7062c212885089d319f42a580070cf614bc5f08bd9177214fc55044d18cf219ec5128a1f07fe286a0b3c07d0012069c05c8f711fb225cc3a984d11a9233fc37f8d471ab60e2c2c7816718d6039427485c11a2e128c1568cdd006a004435887ab0dba1d140568f6501823a1a274c16718d60cac67f80b91fb21bfc6a3858f0c8e169433c8fa882cf33fc05c8fd90dfe351c2c786470b4a04840de8903196e13ac0b385c11a2e128c803818b0342220a268c00901723f6432385a50cee19ec2738d051b063e6426880b91fb2360c7cc86470b4a19dc0de81cb1afa1a2c8098b71068205a468e88a5200e0682273c32509d23d4a268c32b18e20c74511835715010b561a0907080d3001c5e2834109a100a601a8f868013001c33b867f0cf219ec0149007055e00740048069192232645da8c8919522fd406d80bb05aa41041ee8c9d194610cc65384250d16162c57d42d58012191c2d280691952322464c8c910052401c33f832508660c542fd4069801219ec0148679055e0074003867d0cfe01a45e586ff01b602ec16a83cb20820f7411d8d4d0c62354c3128aa485ab00a4146806909460ab466e803519fe015c0048feb1a9201f43a9867b0cf20abc0f48d4707160b5463580e5035e004435887ab0dba02b40628d4c85ab33fc00486ff1a8e163c32385a5000e2f2c014828d09463524803867f086635340a18147084a068c7e1886280d301f4004867b005219e4157801d05560ac480382ad051a19dc33e867f036201a41e590410bfa036c27380bb06560f7431886011b0234146c18d7905aa18942c5868b173d180633e867f0c6210cc2c486010a1e021418e8aa51a121894688450f8cee143c7cf85f70bda2a2a300cd13063a364c7eb8703084a28c22fec00701522f52273c0290cf619e4157801d00d2410480383250286051c0d18fc3031a104a054c00717d211145e08057015101a60d8807d001200a480386470cfe1694034832b0866139c6828c711b063e6418e8a5f09e628da273c67f200e10cc33c867b05560ac415786470b4a3dc40f4828d09ce17ec28d867f086619dc18e8c7517e231bc2128a910b1e0d7c57d45fba00e0a3433b86790a1e17f47c685fb1a11143e33c850f14bd17f633b86790b1e35a460985fb884a28e42fb8a3c8a1f29ec1ff8a3689cf01f463f8d931fae2aec6ba80e50bf501a600489731ee219ec0148679055e008400e82ab0562401c156828d0cfe01a4219850f01b602ec192813f0286052c0a3851d03463f0c20983151f1a34346848caf0a82217c2128fb2882719dc33d884f06ae20ea034c0090cf600a433c82af09ce191c2d280070cee2f045f48bd10a5e104c5f040098cf600a433c82af200e001c33f8649086601a422b84550012328c64b8c9119322ed46448c9d17ea139c212832b18b212dc18e849b145d0026014806908aa115c33f9007086619ec33c82af051a001c3248009179635246a684a31aa2351c273842509d631ac25b849b15a501a633d8679055e007433b901f0c39002603e80690cf200a433d82ab05620abc80382ad1ee2002483a850f09ce17f46828c711aca35e460b8d7d05be0c7407285ff893603147d745fd80120cac7b8807d200e19ec33c82af03d20aac15882ad0b12039480a8d8b1ade33c461085fb871600d421280c5011a004435a86d28b1319fc21986770cf61f5c63a8bf1084a2a3c572835f1461143e00380a917a9139e010801d0c920c941b1813e8153001c5e08bd9177a2ea416f8035084a0314036d005011900a632386790cf600a40349049036206bc3fb8d4919fe345c37f8c6b1ec617042d28d4702ce163c0b58ab280d301b464881b5037201a462c406d836206bc3fb8c6b00d33d8c004402981563cac034832b00da412405484e70052352467f86ff18d6170418c850e8a730f2c11d846e8a1f03940f78057079619dc33c8a610476114c29a849302561bcc3c48717048a162c6a94029865602ac33b86790cf60d040148d0518e2360c02b81ef01ca0c745158a250d1617dc6be824508a614d438c84930ece1bd40954029865602ac1e5834109a2036c0148403862a146a1aac0850d6e1b941aa408589d61f5c18e8d0e80530d0433b86790cf61f4450f8a250802))) (q (ReplayFast.packedGroup 6 0xac4212825a847b34bc11e8cfe852f298c1998b78847b097c6a887f7000e2f2c169805700fa353414e86df0f361c540a38c6b0632356c11e4261805200245d2425b9062302a034c62b1aa500a603e8009000e06c4837802900d2139c5ea8d051a66360c6bc8057087e034405686df0f361bc40a38c711f663f32121c67709a20d5c51e4173800e2f1429786e517c101a6004835f02e6002401486790cf60a5c0e58243055601a412d837b1969096e1bf832b1ea619dc33d8cfd1a86404438584f304b628ac2f79031144d096e7a9867702d20d5c209809b1479090e19586790cf606341bf8caf1966333c62e831d05a9063618d870a82e700241af800900520dec33e906f036201f433b8cfd0a32350c1218d3b02e6015c2298d371a6206341c5858f1ef501a633f86790cf63c741554029801201a4014902e80d319fc00486790cee19f412d40298cfe002433c80690cf60aac15781f3059e00a406a801d0176115c1bd8260805300241af867d001219fc33c80690cee00a412dc0b91f8100a633f86790cf60aac15781f3059e0074003825b08ae02ec069802886cb19dc33e867b196a34ec275854b1a6e14fc550835716cd0d7e77c8d3280d319e433b806901721874004903080d30024034902e853b034421e80ac852f002412dc26104b61012130c2431a75096e275816786fe332205ec007005300a45e34069801201a41bd8cfc80d3002403480bd1e12059a11dc4391f55073e31d85a10c2d059e02b906f0362059c12d834103de090c6c5843901b201f469d80d1015a1b743d586fb0e3a0a5c1588831117a061c62880e302dd059e33f867b059610cc0b383410476073c69b8d8b056a13ac4b8423b848630820e7c67b084a25b454782b509d634ea0b3c6770cf630146938d2109d610945478ae506be0c9451840bd801201a483786770cfa02f40b3845702e714c484b853482cf034c02b81b100fa02a41a081ef019a1b743d586fb0e3a0a5c158883102ce061c0b9816f01ca1f5a066c18d1a6e330c6c580cd202d063621c80ad01a2033c65a416781a620c40a1819e817b19f400486770cfe10cc0d080bd08ae14c429a854d094a0cac2fd40bd8cfe0b2c33e867b0a9602a41a085fd09d621545478aa112e2021c0ea8bf88153403c68a4069a0de06c403e800717822f645e28bc700ae034421c834103de02b436e87ab0df61c7414b82b1056a0acc5d48bbd008e01a445e80d5175a0274071818702dd01a6003802986fe2ee2004c6790cf600240d3802919223264644808100ae0b7c034904919520ab480382ab088a321c5fa82b1006a02a403680c5193902a62128c9c80d3322416f8057193202040d380b90cee19e433d8621194e32742c3843900d20ab480382af190e2fd40f4825d017901a664c8c9d087202e433b86790c42161c6538fd91912001c5da81a700d203140678bf5031a320a034c2df00ae099476e40298012069c03e802919fe015c6ad80690ea61bfc7f580a91a2e128c1568cdd1aa6162c12e8d4d017b031477a40a9805201a437f800919fe35240b386470cf21704054832b18d6167c6a9858b1f5102a60de81cb0a7101a60148cff1a92001c5e58167001202e432086470cee19fc33c867b0c3a35346a98069051a0ab480382ab094633742bf843305ea109412e890707ce15b46a24069805235246a68439001202e433b86790c42161c6a98cff1ab6015c03e81a7015601a40e08361015101a6055802900d2002405c86770cf218842c38d531a9a33fc6a480071796059c0e780bd181606360ec803d016219fc14e40bd8872356c02b807d034e0314054c2651de901a60148d491a9a10e400480b90cf219dc30e86231aa633fc0b383cb00fa19fc33d8121037a072c4818cb706c208ec034828d055a401c15584a319ba10cc0d082f5084a062c12e880880d333fc02b81a719e900a6323802900d234146c180a9065631c418e80bd0b3e36042c5816504c235e205ecd830c8e19dc33c867b068228ac51285f70b3e288a054c02900d2360c00481bd03960c9465f8d7d0d1602a41a08d1d200e305c0d0818b1f66104a054c6770cf63ecc51540698cf6002433c806905560ac405e81c1200e0684156828d031a0cac014816700fa069c32086470cfa19fc05484330c62167c2bf83e90cda0d9428783fb0d5e0c746848a911f190fee0d0835f115605a47a943658cfa19fc3188d93184e369c2128af280d3002405e818d065600a43a9806902cd0d562e0870a80d301a4323867d0cfe19e433d86310b3e1acc1a084590cfe344c63f831d07f502f60c6832b0052059c1e580bd051a401c1e586470b3e180205ec0bd06820d541b240bd9a5a33ec633831d01790d9633c867b144a287c2e08702831b00240e581bd0052059c1e5867f064a0d948038433034206342c443658c06108c042c4eb0dca0d92014c16700fa00240d380b90cee19e4310861d0b0e188c0148d051b02015c16f8085065631c4072831d02ca07bc527824482cb19e433d8d1d0be20aac12e82f511e502166bc83cb034e06f40e58cbf074a35f47988a9c8053002433f802906560594156900708663d4c04281c10342162428d831d06a61aba2c4cf5309a205a4209408589d602e433b86790c42161c03e81a719e2162461080851d72343c6c58da104ba015416f80c50db1) (q (ReplayFast.packedGroup 6 0x3284338830d185619a4137830b11b1021602c86770cf206b406780ad0db61b7c3d4879b0eaa1d1c1e885870c32188431184570472328a014c0090f8a001c320867d0cfe00a40548bcb1a92345c0b58d2f02e609f43378cdd05920c34159818d09d6354478486ff0b8202120c6c95d067226220b9c0a9001200a40b587c51a2e35240038bcb028e0c9c0b986ff0b821bfc33e8d2f000e2f2c32086791e92054c6a686710c52398c5d141739a5e1f1468b805f0cfe093c0f88cdd05923c241598269116e35420b5c0071796190433e827f048233740a9814d1a9e19c41868c410616354c137866911b102a600487c50c8219f433f816b02e60d04054818d04fa19bc817829b0c763c241bd86790cf634fc18d8d431a6e189455c429b8c820c341a0837b1a7613ac14d40a982e60d040b5802900121f140c68147064e02a41938f531e1240bc33d84eb05aa34ec7f088dc831b05ac003837b178d05ce00487c502d60dec68a416b836200a400487c51e56017c0b58f0d031a05cc13f82e70562051c193824f03d23e2c38f879b0de20d7c1aa8c71206601547e6435f836231fc02a901885cf09fc751417386821f1402f80070c8e19f433f86790cf62f545f481730b82070482086310b3a102a0c6c02900121f1400386410cf62f141208cd7028e319c0a6805501ca406c7e6830d064e30ec376803906161ea44cb899d0dce05a407d416b805200243e280070c8219f433d816b1b022f5468e8341028e31c40a98d7b0ce240cc1938669145105ae004802901ba06c43e28f2b00be05ac16d818d04fe051c0a68327049e094c0f482fb06023d4c1588f771f1602ec38f81c10f361f5c16a86f100aa3efa16ac3170fad0a560de80ba84b700941e4424184fe017c7698147064d06361a0806904b6037400386410cfa2f44120838b052a09ec337830d031a0a6e33d8aab067226ba14ac069000e2f445f2805906820b6c06e87c51e56190432386770cfe19e433d82fb15620ac45de857f03da3e2c38f879b0e8e0f442c3862108ae14bc47a85ab154509060038bd901ba19fc33d8ba908661094547818d8a5e070422b906082d7002401480070f8a2f140348d1b0c8219f4324814718ce054c80d8d250ce212cc19384991ee6295a042c6ff0f8a345c6978007179619f433f867904fa18cc6a98cdd0592189c1598990805302140148ba4810b00a4042835e819b04bc07940bd83e208c2042c029017a01e404240a986f60632042c009005219f43e280cd010a017c33b80a902ce15342958e9b07be0c9c12940a98f8a19f405480850cee19240b3854d0a5612cc09b818d06aa0e0466741678cee253a042c0a9010a059c69d40cd801201a4014867d03621f141208f2b0cee19fc33c906d08ae02a40b58365019a1b7436f87ab0f361bec38e8747201623e43e2806902d606c42c3825b07a235bc6b48cbd1ae613ac068862b19e900a614a80090052001c14d8bca852b0a540038bd5001200a414d42958052002414d8294853b0f7c259429b8cfa19fc31880db04fe0c0214ac7c5000e19e433d8be9178a17041a09026805300a400480070cee19e422b80690c3a18843118587052a2f2c6a48cb7011e35341b08d4700b20e2c1e887430f521d5423284610a8210846a783eb1a890a5600486770cf200a422b86210b0e187431180690f8a3cac0d882951a3a35e41d28d6505b6016421d80ad0db61b7c3d4879b0eaa1d1c23282e707a50a560d880090cee19e401484570c42161c30e862300d21f14795823d04fe036c12d82fb05620a5416d829d05360b546618cbd018a0e2c5fc83d115621d1465687ab03da1c747c542d585b60ac4034825b0cee19e43108587019e030438482d5071607b47c5872320120f4214dc34105b60ac412d81b10c4602b436d86dd0f521eac3aa86fb0e3a0a6c7c5800b000607b40ba83ff00da118416acceb058e306a14ec06908ae015402c8c6f0396418214ac25b0f8a32cc6908d1b019e01641c583d10e861ea43aa846508c215042108d2507d63462130c261198603145fc4261819e030460d425b888241ca11ec007178a0c7c5ec8bd105b610e402c838b1ef900a600487c51e561fdc0148d491a2e3544275823d0dfe1704237423d9aa2110c0038bcb196e1f140348d4d06c2351c14a853f00b202b437087890eca145c24d849518d6052c6a74029805208ee1be8cbe805300243e28029208e13ac0e786e506fa333a0e7c37d196500a63fb80090f8a3cac320867d0cf600a406d806902d6073c11d827f05f60c0415886230cde096c11e80cf196633241a084eb15560cf447a425b86fa330a11ec0ad0dba1eac38e86fb0db61ea43aa904709d608f411c8cb2847b0d047c5800b02e908ee16d88c31a4e34842758294839f10dc2208c0e82d719f42a5867b00b2346c6b78d69197a0d0429f87da80d311548114029800e2f141a084e8801300a4004834680530024003867d0cfe01f40148bcb1a9233fc697805705a60984034823d0382353431b816b04761b7c3cd86f1028e31ac18c8fcc82d71bfc67f8647035e31ac7b185a51a8e2e642c7816b152901a667f8d2f05a6015c03e86470cee19f433f8679047a070422b825f00d206bc6358f63039d01a633b8457038214c429b8d4d01a210e40038bcb01b208ec36d87a90eaa01a4774846303c2) (ReplayFast.packedGroup 6 0x1dea1a5c7b106950e7e3d8877486ff1cdc3b443658e6e1d6a1b0c7670efd00463d5801086bf1eac3a043558f561c3a1a5c7970c7d0046358801082db015c0b6434781ca015479440ab835202aa18fc6771d850c763278ea08637193c33a43178ca215fa127c05f049d0c4633c85ce84ab017c12a425180be0942129c05f04a50c3e33b869c861b19dc34c43078cee1a5a173c6770d350b56329848a85a719e42e8413f80ba04fa156c6510af90a6e328858484c319442c042458ca2160a121c65309210906329848c847b194c244423b8ca6123a0f5c6790ba5073e33c85cc8373195418841b58cf60d2a034c3f900d1062621d8f3082e71954186416b80be399a003c00717a9059e0038bc682cb001c5e24163800e2ea2061c00717c902b63518686815701f4071818902dd02a62b28026811f179c217408580c20f8a036c1c10a6901a600486770cf60dcc7ef8008806b0ea421740298f521be2004c029001240bc6a440098012058477b83270a2a00a4003867b010202140dd8f251e2a06140c381950042006c01a875f179634bc6058c4100aa0364061803300da1f1468b85c1056a1bfc0448069011e1b4c05d82551a8e1e6c22b85870e8e3d946a8406d801202140dd8f25006a302c78a8195188200cc0b0875f00aa00a4697867b030a00840c380810cf233fc18c825f17260b4c0618eef056a1b5a01ac0091dee00a404281bb1e4a05841938515015201b418b803481530dec634408580522e94014837b204101b633f84328053002477b8161000e00a43e280a904ae0c1c13f832717962f545d88bc5010a0b6c2e0831703763c9406e806d17d102a6014805f00123bdc33d80a9037606140108162815300a43e2805f00123bdc0b086410cfe02a43af8d491a2e0c9c79a85151da6093c16685c119ba0c340108fe71aa61bfc7668159188209bc03481c7099e0c2c6a38d510936232a054c0290f8a017c0048ef702c219fc33d83271e6a1454769824f04a60b3404280210b0e3f9c06b8ecd0306056418080b9034e071c04d83e90c4608ec0b085151ea602042008035062e3bdc63a8c5d18f231bc067823900b23d82042c0290f8a00240038bd5178a02142e08be88147008c1e44085800e2ee40d680810f8a017c77b86770cf219ec034823d0b0e188436a80b900420612014c0091dee058400386410cf60cac01481bb1e4a3c540c28195004202a405580a3010a1d7c5e58cff1816310468b82811fda0c3c66e8ef1063202b2042c67b0376061401080a9010902b61858956815319e433d82ae8147002401481bb1e4a058477b832b0cfe02ac051875f1a9233fc60583191a9a10cc2128d5304ca237a051c67b03760614042c0df01ba3c940b085151dee100c036816b0cfe10cc0b28d1d1b0631c46bc8c1700fe06d4091843f018a3d42036c67b030a037c00d81610a2a3bdc33f80bb086610dc22b8455037200d468e8c711af2305c6be8d6500fe17fa01ac1731ea500a60048ef702d6058400380290ebe2f2c6a48cff196e06ac040803504ae0a0466e8d53063207ac036828d046e128c17a80c1010a1d4c37f8feb0b163bd2036c08119fe02ac68b8eef0e321d9c3718d4d06c2288201ac007179632dc67f81610ebe3bdc19586410cfa19e433d8649006a401c15780211d9a060c0e381a51aa205446a786710a9212c418c8e650a7a29ba01ac081196e05843af81ab19fe3bdc0b5832b0a2a02ac68b85c10dfe35341b08439015a1b7c3cd86f10e2a0c6401a40298012058477b832b0a2a00a4803867f086608ec0548f52805300a412b80a28053002477b832b00da00a406d867d0cfe18c418041659ea610241ff8243063a33ec2e08d1280db01b412b808505ea08dc051c0091dee0cac055823b1ea63bdc0b581610a2a19fc040840107fe073c1fe81b5062e090c2198fe702ca3bbc38c8767014505961be8cae81471b8c37a80ad0246038461780cf1895021633b8679014501b60048ef70656058428a86770cfe19e433d806d051a401c157843300423b3405c861d1ea60214054c3ff07fa0c5c12140859a0a3ecc0b28d8080db002477b832b0052036c0b581610a2a191c33f86490156021403f806d03fa0bec7a982cd1fce00f40ac83eb02ce0fa41cf842f03723f6474a843701be02a418b81230de61e2437080ad074a05ce1ff8242815301fc0b58c6318ea31746308c7d18de07bc067825d0b1a3bd2036c0091dee0cac01480db0156021403f81610a2a0c0417d8ab10c460ac411d82611ea605ac20083ff07fa06d405680a90db600043d4806d0eaa118460d416b80aa015c63140a9815a1b6c36f87a90f361d54378846102460c7468440859dee347467d8cb31e7e319c690808100ae0c7421c80cf015a1b7c3cd86f10e2a00d609180570cee19e406f800b1d9a091405c8f428053058428a8ef7000e19dc33c867b17822f545dc8bb100ae0b7c04081ad063a00a45f484450b822f1411b82ad200e0abc1588bbd17520084060803500da3b341ff81c714ce1a2c5f040298102015c00386790cf62f6418f8439015a1b7c3cd8715005209140f481ef055e2f12014c0070cee19e42c3862108aa2f942c68bd0801300a41a38029193200243e2904900d2325c1c584411922323416d8007176a3cac320867d04fe32746538085190609046438153029a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367c29f8d8c943b287429d8541198d287e26084bb13c526ae19989aa943b331429f8d94943706ec0f348d5867a235222fc0cb08bd26be33d86868bf706c42fd448f81ce123a4cbc0cb11791c0e2d3870288b31a1422c45918cbe1642095c1b7025505d60d981748e9f1a8c3a74641806619024c8c6a90c7526162ef863a8473033c11c444385ba110a211c0590845104e0158412929f09f44a74983838e05fa4b9c5a70e09060e33d8183004619e40c080b9083a071400448dd838e2372265c6a709951dfe350877e8b1f011c11a40578b1e015a4b8c207057925b6262823c92d7133c25a495d8042005411949538ab2175c18b494f80823f4249bc27b1da903ee07d815e80af000c02b492b88ae073434a8530924f012c08f46658cca196c3308ba0923f035c16382fe9207155c2ce48ff8502036c18048f9869e0b0474f48f5895a0ca2254c4a91d9523ce3b3862c91bb03c40c248c380b6034c74748bd8a821192319c0d30c6522de0f98230916b19341c988af8ac6009a455c6571cda1a32452c1f7055122760638064903f0c1c1ba48198bb2159420881ce9007200c44e8819040a207a44ec201040620ba401c8031022081c402488385f6178418047038aa21c142fa87028fdb1fb43f184bf0fc11fb626084bd0fd9216632284b690a3065c04f484f88fa193241dc1b709360492418c0610026007431f8ce08a2f018402f85a086ff145c1bf86f686870a4c1a145918bea16420b7c41f02dd1ffe05b805f00b6007c7d38069000d1fde2ab83168fe3192c25947ef8caa1a1a3efc5510add0b7e16f90768cdb195c346400f8bce026c21a4003801e000c33647d989c61f623edc41f07910e9e2ee82ac86bf0e9c1af86c48fb3018402d83f48c6f0e1c31b47d1969e0bc23dcc06100ba016c6d98da9093236c23dbc05f00ba0dac19547b1844e05ca3d7c05f00ba0ca23d6c5570b41116631f82cc80af116402b44638c9607f222fc45f08c61d623d5c019003e009473482408be31a842f847a9885a1e8e1c784148f3703740f3854302b505d627581748f2f11e431cc39d0c9918d631a86830c711e560d08ff903491e2e28f86a3098615123c4c79f0ede15ba3bfc609060d1df632c866a8ef7154c2b747798cae19aa3bac55705591dc62a986ed0b851dae1d683bf004d028e00a80a28ed3080c17482be8ecf10243c8476580f20a2a265c4cb1d111d8e2ee86868ec301e40ad475f89b20b523adc5eb0d1d1d5603c815c8ea7130c36a47518aa615c2337c4410cdd1d3e28f85488e9b00ac1ac8fcf02dd1d2e0fb82508e8f09ec17d474383e209ec12841fb83f619323a0c6810cfa19340fd834e8693035c16180a082fb07141a4817c8e7f197c347473d81ba1cee0df80ba8e6f037439ac1c1017509ce1398daf04c638a2139c27504be09cc6d6472d8f5e1e722b9c5530ae51cae31686c10f491c9e22a83068e47109404547218bb20c4238fc04f004d1c762b0864c8e330b440f682b305311c5e0e180ed027d1c562e2871386a20a340da470f81360692385c70b0e1e23642da8a068e1f16e42d988d08e17285c46b85b714091c2622b861e89c3138418d47058aa215c2381c593073e1db237fc5b70cd51bee3528ea48df317bc34746f5876a090a379c64b05591bc62ea86868ddb15bc20487828dd71a9434346e98bba18ea373c78707f63982372c4d305a91b8e11381b88dc304dc25b46df8776090a36ec0dd0a8a070474846db8d521a1a36cc6a90a991b5e03c815e8dab11cc16a45818d521602368c1e10a8d1b3e269823c8d8f0f0412246bd826e0c9a2e3c5ef0b8d1aee03c83f68d73133c25846b7826e131c25846b5823208ea359c55d0ab6009a358c54b0d5f078c0ed80ba8d3f043c16a469d844205ca34dc4d30a891a6615183108d2f1e843c145c98aa6172233ac015045919c620c841d071e10d2337c38b0cdb0f4449580648257015424d84231d3204aa320c191011118fe32a8651046518de01883d112560d62319c03d013d185e26f85468c0719340fa80270ab608d2300ceb3045d00de062803708520232287c5d70a1d17fe35185fe8153159c05445ff8992147c2a245fd87320e5c32645fb80fe0b6c35d45f18c1a0c1a2e9c0e30071174622980848b9f01740e480ba8b9b098c283458b8d46147c17345898bb20b4a2c2c55905590a5602e82948b0700ac1ac45818bbe1a1a2bfc1cd06e115f61a081b100f914e61a783748a5f3acc119451b839a3a3a28cc4c508e63ada28ac607017503ee073813e807300e418580fa8a1f156416944e98a82075a273c1f50461134620f8460894b0e3404244a383ea08d2248c5d90d0d123e0108eb3046912367d88064891701944c1834689131a7c744446f8d46147c18344639f6e019222cc0590d7911160888e7e847310f411c444380b23eea211c4431ec9104e03d8c32880f10ec78c416f80f622ba032c05300c901ae029806a80fb01f40b7408d80f6023214cc07f053105c603e817082eb01f40ba43d180b20f42044c07b01110f4e0408406879f01641e7423f80b20f4a02bc057047d04ae02a812a824b0154092412780aa049a094c0550251048e02a8122811701ec045440b8f461de2204c7a30ee110163d6872688071e6c3be44018f521eda1fec73d0e750fee39e872a87c71dac3b043a58f2a) (ReplayFast.packedGroup 6 0xd325f6c64b17d91d0611d81990e8134664fb84ef13d52fa62ef83c10aba0ab25f2c0930bbe2e8468c8be515de026c5f484349a370cf44654c01980203a41a74d1981261ad45774d1793e613bc4ff46b58bbe2e8468981790d6a39a468ac097078610d235ac6b5004e0e3c21a81990475344e154834e93d327a427789f495df024c19c8d0f105b2bbc41684f513cd2bbe27784fb10552b9657784ef09f22b92577caef09e62d9a688ce750cd5343e2ef8653186d34362b181b506ee2fb612685a497d32fa45f64d098aba084418b4d058bba1dd210ac55d042a0c5a34dc6a90d352b9e573886709f22252573c50109f62bb2430cae709f213ec4304ae795ce14044464d039a0626e4280882c9a0713e427d882699ff26ec280882e972717745c94cb58672273a049ccff0bbe32d40494d0189ea271a587cb0f09e62b2a39fc5f718c63bf439f4cff8126106c1cd839d185d33f658a84f315a130be327867b0c992a6e54d82a890db28fc2778a4090d721ac27784f510d921ae58584fb10d51bfe28486fe8d63177457b855712060ab422883b10839024e61780930d622c4c55484f503c221d267dc4f3159d1ac619c86b0985f024c358833916f72c4c2778b1c8d63024c61786a9138e33ec2ef8aa916f619c4358809b09ea20a25bdc5df16f51a5e63185a90d2d33ee0498cf1938e13cc4da4c2f81262ace4e48aa789de271a37fcc631dfa33c2375c4f116e9024e37f80930cf617c420c85df0dd5024e55386ff0d4230bc2ef809315522acc3584c2f985e1bfa67cc46b168130be3508c2f09e213f4518833315c533d6350863099d707441c14aa78dfe2b645598ba1083a0e3c43f85df154e3aec05d487f89fe21fa049c5df0d42024a559c5df0d422dea548c5e10c611bfe37f8ab3152233ac37f85df19f133ae37f85df198f13c427e89b695671bfc2ef8ad891530ddc0da46ff996a13fc37f8ab30d5233ac66388a899d71aa419c8833198f07842a54a9b8aba2a6a559c6ff198d235655988d4998f13c427b8b628dff1bfc65ac67b0dd521fe27884f710fd1bfe67586a9196a1bfa3d0c4f109fa2b9237fc6ff19d61aa455486b108a22ad2358cba1083a19c400c80d50d62027237fcceb0d5213fc1fc8cc719ea33e42a284b90c6217ac2288671013613c444088890aa6195c2e187830f421bfc40682f5132133e6278833919ad33d667586a909fe13c427e882b136e026c5bd867099e317dc32f868c99d7334c19c8ce789ee13c45b24cdd866e24ba66cc07907e9335e27e8ae299a713c427b89e6999f0cf44664ad989e213f427b8ad8998f331c65f4cc989e213dc5b34cc78672330e2788b7c997f13c44f948db867a236a65bc33916ea13bc5c44cb597262dec20e4cb381aa0272600c34f180205fa657c6430b3932b627e886695231a0c54849bd89fa26f2654c4f71089329e19c884c993b0be431d4c9989f6272264acfc907ed180e32883b7086a0ab414d864b008e180a648c4f71129323e27b882c991b13dc5c14c89826e12c2643c2f90175320e1ef84ae98ff22941924ac98a022b22638c501136931b627e886098d713f44134c6989ba3ac2633c27f01b60bea31cc39b0c71255e199895698c715542fb85c28eb71d6c318485f88a202ea42ec85f18c6217427c886c98c713ec2808ac690bf13f427b84ff10bd318643a8501159d315e5d88c519836274a5d8c3391761303e19c8c0e982f0cb453748cf919e0ce460b4c4b97fa20da556c3391559311e17a821d0591311619c8a2a94770cb451d4c41851618cc1674c3d866e242a61dc33d118d30de35489ae98671dac1564c2f86d60b9a615c67b0e3930a61ca844d082d010e1f6804307e9309e228862098430cb419c8a4898370cb45244c17866e24ea607c32d1099302e1968a64980f236419889a8980b05fc1a74c0186d206d25fec337102d2fe61da800e97eb19dc3264bed9cd208f416a838f020e009a5f4c38f090e009c0bc81a297cb0f0c04c843497c3114431a46b587861ad2049cba10be20b9c20e836d071e02ec049843497bb0cdc4a84bd9867a23225eac33712a92f4600c823297970ccc53b4bc7867624c25e2c3b7001d2e8600f8ba08d230d443484bc18c9e1a9c3434bbd88f2009a5dcc13712d52cb659689fc976b274c5d8c33313352eb6199899c9753076405d4ba58496168a5d0c0b708392e7e1ce841c97330e84007425984b2164a5c9c39d071e0ab25bdc4510c612dde1db877496e717d42d68ece96db0c9c5adc1c301da05fa5a7c32d15112d26199899e967f0ccc4d34b2f8b6618b2596c4ef13e12c9e3cb841c95f7087414d4af38cbe17d43464ac195822cba569c28905820a1a560c5f5164d2af62f785f716512aee2f785f714192ade23d864c956b1aa431848cf919e0cf44fe4aa786da2a9a559c33706722532557c33d11a12ab619e88048dd7193c3754aa98d52152a553c6a105cd235646a8a1281f703ec0ae4aa5865a1f52551c5ed16592a762f785b311552a6e0f98244952b1de4335865b13c92a4e090849c952313742a24a8b8bde3b3a540c339065a29e2423c333108d29c61db83f094c70ce45cb4a5f867a235a527c5f50e7d0f161e28434947b17d445546978d2e1df251bc15907d60552517c333104928ae19989a4944f269c1998a1694470ee421a4a219996)) (q (ReplayFast.packedGroup 6 0x18f415e84f116110af631e866109e2020c354897d0fce0af44e9463d81061aa44c487f9168227c433082bd8c7a081c1a6834f06a20a3415e87251cd61d6a373cbc1183613c41fcc98916822de417686610bde3ad44f8820707f21a3c1a881b5051a1b9c2e24c1b961225f459a86611626144455381ff040e05cc4e94bc199862ce231ec177032e3a4455443e38bbe10cc1f1844f0ce1171e2f7863d09ca171a26ec4e10e650e76059853483eb07d41ce847188e213c467d447199ae2c4a1cec4dd0e6507d623881f509e22f0475a89d283eb1fe460d873317d219ec3588c0b13e219547368d311cce19341ce8bf903ea31a608681b898370db40bb834c97831ac460d44dd8cf62f0463485e88913078435644718e661374244446d88da11c4584439d87260e747324e6d822e3aca733c1770cf611f400f8393073639963518431032e02442a58523017538a619c8a0893d30ce44f44da989e2296a3afc10f0ebd1cce3998da89b671934457c561115d36be2ef83b5085d2a9e2f782ed07f21a32454c56304921682399c3391b5e2a9c39988a89b632e4c0134daf823622a675a8aa719a62722399cd3f11511276399849c9b5b0a343c085c4985701e41434aa7954e0ce46d44aa79d6a2a9c69f8c2a954f3ad45534da999ce1cfc69f841c9b4f196c32e8a4c9b470e845724da1841e087c0134d9f849615841ec85a091cb0ccc4724d97866623826cac33913e5364e19c89aa9b170ce44ea4c8d991a2c926c1ca19065a2a326c0c3df07d9339e39f8b7b99ce2dea6bec5df086935ee23c871c96f71cfc5bd4d759d6a27d619c89f49adf0ccc4d0c3391341359619c89ca9ac70ce46694c17982e27f24abc33912ad357e19c8bac969f2d3c50b4d5b8d4218243184a3b9476270a6abcc0b13e1355627889889a9f16a42db89349a9b0be431a4bb18d622ec26a4c33912b1351e3358e750ea1332608781a491e716d417788f30ea12c7e6648b1e97d300845f443f98aa61ecc3b784050f0215cc15f83f90b85351634184349a87025c0d2498b89ee262a1fcc08307420fe421845c58aa61712553c4f7154d34fe1da8ae49a77009423e4d318cf6344c1a780211a6134de1f88d338bfa0212698c02508fa07ea697c4b10966114c2984d2d88f239e2695c33314d9349e0f981729a4b0cf446f4d2188f22fd268ec4790c9934661fc83a1085d2bae58882ed12f11e364b888848f0b0ddc1a6471585da18b2349c4fd15d518f63c7878d0f0239ac34686930c7a1c52389c3b7085d171e3c7878d0f0239ac2e387130f09345e27e89d2936b13dc27c89b49373272427e89b89a2b13e45674aed89fa2bb2687c44f082d34361ef83f499d7155c1304ad98bba1fda442cad911092b160cf81a301aa0282442c88509f213bc5624cb78ca2155c3264c7f84460a6a462c333067a23121e2c5e3012e0f12631c19f0e2e05622f6c05d00b6056a2aac5550bda171208dc11b1d65142628489f30a0a2792284c50b0a12275a617c5b90b622832615c4f909de26da5fcc02717d305e46894be583be06940698156974313e42778a30972f178c1564b89865a0cdc4784b878d060c32358c36b0d612dde1b58326961717bc336496d88e625b2572c10f09b2090a56dc24b0aae167a563c339182d2a6e1dd8d0493f307341a6498b89de2c524b8c5e316ed221658584f3158d1e1e52d84f31465136e26d86728f0b17bc2e1863d0d1d1ce617687290e72398415f828d010606d40d2835119d51e0e1b5834c8e830dac0da473f89c619ca37fc4351f920fc22e4c19502fd024e049869b0b920f8c35245c98b920f8c19c841b07360e7437f8c2f17111bfe27c84ef15bd1ad627d84ef110917261f185c90d4b27b427789f88b93024c1f185c9196d1a5e2ee829a8c0713e42778ada8b931a9432984ed8bbe26ba1f1c09307c61a9476043e381261a6c34b83e3083b107427984ef15d910765b284f915c50f8e34b8b2d01260f8c2ef86530e810f8e0498ae517f22b9404985df0d2e2e8457b83f90d6a11a4325847508e6107405c84511a2a39a430186ff06ee0d340da8161051a22942e485a50e7e1e141f1878309de13b444a8b8c8f0729941ad8b7c8dff11d420e845115ee0fe45f686b106a21cfa358cc7f0369180e04984770d2e180c3588aee8c071a5c2ef8ba10cf60fe430186fe8d6b177c329867b07f21ad454d8b930dfe0fe43c383a10e7e0d440da828d0b921e0c2048573040e2624277898a8e7f2e5c2778b8d0e7e2e1a3c3c3f9047610d40418199069e0d3414683510b921e1c1fd8b9709de25c44c54b9796de1cfc5be46ff96d22e5c5c186ff17212e4e2b1864c9537177c1e08a9b047610d40cc834e95df2da42778b8295cb1a5c37648958a2214245a646ed8dda2d9427a88948ddb13bc27d88888d2f1bb420c85f10d2d22a64dc84f313cd1a5e049869b06721bb420d838f0736024c1fc8b9313d2194c572823d09721a5c6158d188ddb024c32985df0dda1d0635089ae8ddb024c5f28021004a107405c86ed053e2fe460246ed97ca024c19c8d0f15de009420e84510172177c57b83f91a2e2fa44f4874107421bb468c8d0d114a168a376c55318c616a437647419a2e194c4d78025083a114405c8af7086a1d043258d1d1a3216945f688a5115134761fc86970e7e12e41a882430332) (q (ReplayFast.packedGroup 6 0x592598c1c5030919d6010867495ab2d0456a8b568fff1ffc0d081a5166203a47e3804d00122cfe1c78026824b03840924b31804a00840c28f0f01722c7e7d3800887370e6c20a4b0b8ca219343288ab71a590e76058839c95fb19945a94ac384a23af23adc1210eb52a365618353151911b62368cf9162504160828e78954f0c942e78328954b0cdc4914a9f86722f624c5c98b163d2a7619480ef0c9904160828eb291630ce44584a2b820a009a4f7c1cb02b9255e097815691b702cc31048c59d8e00223d0c3391a351e262858b408e53065c07681548b8f171c19c8bd48e4b39a4013810705a91bae0d281a303b20612373c09b08650d6e09b832284f3246419b89d284e70d6c1ab8a2884cb09cc13c827504ca36aa357c0eb0c991a9e0ef8ba88b8f236c50c44e586ae293a206c65916a90c6e14b8b89180d0afe50b82ef11b10a5e19c88c483eb1e8467e41e38a0615120c6c1f509721ccc35381f509721ccc3db818d154a06340f1840d0dd5078e0fa84b90e660c6c598418d83c607d414b82bf09ca3ad433384f10319139675a8d48857f12e43578733057e3ad439485b317622c2c28183f983c2185a15fc6af1d6a139214bc1f509721ccc14b82bf1456355215fc31b12f90a5e2e381f5052e0fe43998a2b057d171e0fa81e307f212e4357873306361c921fcc1f5052e0fe420686e7153a32d21fcc1f503c60a5c25c86af07f2171c6a484bd0672256a2e3c4e509e212f419c89d689cb13942e388a88ce3114c1fa45c78b8e362a1fcc1f503c612e4357867115fa0fe4278897c8ce3078c0fa840d0ce1171e17685ef0b8e2cba338c6e709720a5c35783f909e22ce44e98b351612081c3308511154d103657e81f4852f12e439981731d663a7c0ca81990a9a151c34183e283c707d425c8733052e1aa42ef854d0a8a076c0f18785032e0f8e2198671081a3a4a0f1c73303b6078c2ef8523153e27bc0cb8432852f07d414b873309721e2214bc3e31d6a255c75a83e303ea311439981e1167e185c2818bad0cce19a45d88b0b09e20a5a585cb0b08fe1ecc3b7877a976313c46ca4bad975a199c1978bb4975b291c4cd8a4b040e195c55348bf8b6e22fa59fc73315ff1a8c24444dd867227121f1c1f51d6a137425c87330f6e0f8a57ec733145712e418d49ef9b02344a4c4c71702ad25de1eb83f48e5739f40da45738d4631420fac1f50ae62fa435387328ae71cac19c85728f133aa408781e119ae1c5c0cf472b97f215cc5d881f50e561abc4bb873912ee154c08786d5048626241d085b30f122a524d5c5a90b6628324c4c9ef09e627024bbc7330f6f0ed475b824308ea25dc3418435085e066c4c446af8f6e1aba395c573176228ac2b98bb103ea194c399867b15fa17a434386a313561cac59f4afd97f207d457e87328d5f1abc3994afd876a3adc121847512ee1a0c351842f19f62626749854692ef15342a2819b1d2610c22b9c7330ae62fe4353c1e10d4d1ce64df84f313d91a9e36c87328ae71a9c7328afd03ea39943538bb117f2331c4c48e6704860e842b98409175a13cc4bb873915fd399e08781f49ccb34fc0fa4dad8d0615326c0c01d017533ee0ed81950f09335e08781588d4f1ccc3538bf91d112d4e32f8b52998f27c427989c297d3134c3994b7581620dda57ecb7509e62bf24c4cbe9040e13cc4c44cbf840e08144604c5183c21532605c6a30a991abe35185450a9a148c3574bf98e6613540fa4be992ee081c4e145c38aa6170a5d8c11b03e92eb64c4873916f12b561ff8ad487f30fe45be4b2789e213f45184adf89e213f456f4aa5954a3ad454e4aa59d6a32d20facaa503e92bae19c8cc6954b1ccc4e3c6a9091123ce2788d5e89cb0ce44e341f583ea3ad427288a90e530ce427889ee89cb23cc0fa8eb509ca1ca454e496389e227b2394caa5067216cc4b18a8b06f61ca2552c3390b660bb43948cbe89cb32d42728d8a91e73ad40fa88f317612a762788f8891e70ce427886b1175922a619c89d08ff32c442798acc89cb16cc3bc87a50d821e7c3c08553153a17bc31685c309ca2baa3cbcda102e51cae2f785b31d9e1de41a8879f1b5a06d2394c5ef0e561de2276c333148d11c626f86d887c731441f184f113e10f8e2788c0a83eb07d41f18cd708e10f8e0fa8cd7154a1c943758aa50e4a1ca439985df0d5213b433d87ef07c613c44c489f1040e1ccc26486d919da065c74f4729954a1c946aa8aa50e4a1e5c15fc4f116f20bb44f882070e6613243fc8083057e1ca420489730ae62dbc1d08d808ff31ccc33d81e10a8e153428e86830d022c9c21947979aaa13c432a8be90cf61fe45be8b790bde23cc3cb892e8e4b2ce44be8b1316621f9c399867b19f622a459a86a90bbe13b42a685450fde078c28189d307c6065c39248a992fa2cc43f382ed0bde23cc48c8e6513a60cb452485c70c5a169c59583df1b3e010c4548bf89ccb25f459885ef11e624643f38be90cf619543cbceb302e63a7c6d081990f2e34c61d4843099f713243994cd789961cca479c20311e52a962ff8732857b2a943e741f583ea137423841f583ea137415e4cc380f2306e26f83f68eb7198424e868c857b0af4373c6eb16610af6399867b17821b9c35485df0fde0af41f14725840e3a7c1a68cef0c7b073474842bd8d5219ec2ef87ef0122) (ReplayFast.packedGroup 6 0x2a923decef70972193c3228b470f7a1fb43f94a1f8c9e194c32a8a1f13893bfe1ed84b29dfb032c0648d349df703840934ef78f86079424084b90c9e195477b831b1db61af277ccb25040a246277bc7c303c2120432a87a110f93bd632786550635287e50f89d89337194c32a89c5026e266a486c64f0ca619544868b09067627123e1c7c31996120425c86810c9e19542a68d8d1de315044674eef8a8233a2774c6510ca6195458b8911040a2722773c2f513093b96783856e8a7b12e450e8cc10a7a15046c44ee1885a0f224e1c0f71385120607a84dd187a193c32986550902315a26ec64f0ca6195424084dc90fb193c32a887c9dbb0ccc42544dd89ba2c2276dcedb0c8a2d1c644851d01753b6e34081dd039a152243ec9e30c9e194c58480f710f9149e29385f09db302e434086851d211a9e35380bb038e067a76bc645038206f42584ec3968e3b0c05d4ed38d02153270acb350b4e2caa582cb470c8619141ef859d096612bc0e584571c291f0e07a87c3160a30f432786530cd23b4c2408a489da7193c3298655065a12044e94ecb87b60fd25a3c64500ba01842594b459146169c4564b058c9e194c334848116111f2634086850c6211541fa47bf8ca22d143df87c90b522c145a346dd8d021a1436e4b039d1218c23e1c7c309022c0a36ec9910dba1b62581c64f0ca62c0c58447c3897212043e14ec38d021a1432280b307b63a4425748018ca2190c3278645100216bc1ef8d49096612bc2ce8075026a3a3a582c6810d0a18c430586a68fcb0cdc50347c38ca2190c340864f0ca61a1432287c31d962c943f285b10b722c845828ec316453b2e32186810c9e194c34286450b5616dc2da8b2b0fce3b2c59a47c38ca2190c340864f0ca61a1432287c3122624642d985a9122e2454765c3df1d8712cc2ce84af0396115c05d863b01b60fd2582c6510ca60f7c5904b038ca2194c58285b7121921ee34087e183ca15323e4c6530caa21ec4ec80f716051ef632986550fc21ef407b87c89d830a8c15282309d771abc0134eb986d6264a758c21f02e53ab614f834e9d43179411387f69d37087474cc5e5062d0f061e0823c9d172adc0134e8988ae1cda294c52905cd27e60e389f89c0f183c2cf4b53835e06cc703466188e604dc259449d88d61984764850b0976127201ec03d16a53a1e58f838f00111ade23986b69d07115c30e487f8abe21fa705c5e305352e761be8e3e889309f40f88321049d015e224805686bf00c41c4842706be2e5605f80649723186430d845705cd24f612582848b5f24f42d74b8f8322063c70545af8b5e25044a885a7128d25164a088d9040e2302100c2010406281a49ecb8f128a24fc2d6893c928b16a42d98944971f16c42db85b9171d16be5ce8b950b5e2e425cec5ab0b6a2e72740c2770a0d39fe01783589cfb0e2c22083d0868b03bc09f4305860a0d12542c041046608b42f282ac89d3033c274444d950a0b0c0fe41f783ee093a1cac44d072a021273ac24b0b3d0c662eb831893330ccc19c89989cdb04dc0ae4e6787ba173a3e8c0c90fa20192732c04f04b608d2715c43908c1385605d807707e9380e02782349b971a0c18b4b2f965e009a5f2c0791a912b0e15d8ac2965f0404759468d822a08ea2fbc6590bee1a324b9c10d17c91c7632a871c8ecf17d44b98767165d1ed62af859e874b0e943da4dab949e3e4c4b94d95809e2cfa3f4c05d069a03b401347d594fe0cb450747b980a63b9a271c27d1da90c76220838b079d0c662ac8310815f0c7418c80af00be017419683290fa90c7619c8318815f0c7405743198f5e1f1c0578333063a1f3a15ec4f70f7d098e0648064815f02bc02f805d06720ccc19487c6816f157c34c40af815e017c02e80b586520af2057c4e300ba016c0ad80af016a1efc27b87e8816b02dc05a85330f7e006c00980af023e36ac28587b90fb2365402e8e0300be38ac02d815d04c60c640ca819b1c2a372c05f802b091536ae3e487d91b5502be05a80af00ba016c08781e702b936ae19c87f28fdb12e434f87ec8ffb1efc27b87e68fc7172c20b47cb87760e9a1a5c30306951efe3ec87fd0f7e36ac02e805b02aa3ad474547bf8fb21ff419c87cb021a04543df84ff0fc536ae19c87ca8d33176c34c4d9589261fb43f384bb0ff92d5e2cd82508e07197c381487f8baa2d5a435c87f10d52bee2f28afa8d8f178c36348c3839a230a320c0c10c8108562f282148f3706fc3cd4d8180aa3d026aac0411d5d30de61b87329a930f7c26783f49a5b0bd410c828a9a2b0ab4684876a99f733ec35186ac99f7078467cc84909ea29821c1c2ed0705335e30680ba998f08640b94cb58c4218c261ec079026e133c0ad472d8e5a1de2603c12f06512fe613e832897d3182c2ce4b5381a602821d9c55b07660ab25a4c0b103be2d4a563cac716912f66771800895fb195c57e4bd5839a0dd25b2c13502b9225630282ae8f1322543c48b64976b15745aa4bb1804e05e41a6466582f2033607f80cc881b199420648dd821e078426a8549033a237416a4bad987a270a5d4ccdd13e12e2611682bb83e23af20b2c2930575058e0b3816502c52d5e302831092d30cc44b44aed95da345458e4aed89ee2bb25aac5dd062d2d4e0c281a096833c7c17d48b391b60bea11bc0b305f5059611b88b3056a)))) (q (q (ReplayFast.packedGroup 6 0x44031864500aa04b407981bb02a9029e5ab863080ab195417a864f00aa0bd406f86550ca22574008825d0036338c05384370046005434086530bc2188c3868ce91862317c01689e306b2338436186cd11760d9441d846119de107c22783c919ca108466f470d85ea037c32a865112ba004412e801b19c6029c3868011005e10dc0318023002a194434086530bc2188c4f183590d9a0d94230841f0f9d1c3600882f501be1954328895d04ba006c67180a70d020bdc2f08c730e1a1b0c45d89e31ace20ec5a68d8893c71154318470d9cfe0042053c64f0caa0ac405380cb018e02fc6248cc1183205241618c731a3e0c6c1898123117633a4136870c84bb004403182f504b924ee097815a8ddf032c232902906b1097632a864f00aa056a102c64f0ca61954102825d097612fc4e9425d840a193c32a89fd1dd10816328864f04ba3ba425e8b83040a24ea12ec6510c9e194c25d84bf1df106de327865513c5004617a82f70022195400d86810c9e178431881b70c1602ec09689e30d0218c4096860b00360084127825d0dba0c9c00d864f0caa146c39e853d88ba14f4467445d8c9e19546c28a1d119d0976096864502a20c9c0e280f2836f0bd401082511dea0ca4327865500ab04bc18d401180222f5a01dc73d064d004632986510022028c20f8b4f05ee0bd477a812f175e0c4c06f801b0d02178431186311d122f7c21e81b702461bdc1b2846108ba031429d8ba717b6026c0a78b4680232d3c17a8ef5025e2ebc02a83130caa19444ae8bbb01be006c01086810bc20ac45e6803b17c618c42b68e8917be06dc09186ef1f2e0d5401b8ba705862f0c03f81ed0022082c1c3825d179e2d5c5df4b4f976e033c17a8ef506260bdc06f86231736039c07480ff175e2ecc0d781230dee0d945a78bdf01fe31ec07380cf0036193c32a8461086e02ec0e68c91864e0c6a63dc023002a1944329841f0792027c5e68429174d2e6e17a82f70bc22d345db86810a962f7c29f8b638c9e195446749fd897a27f25a7c43d0046005432886530472118420f809f07922fdc2148cb8969b006c34086451d22072c0e380f2968f006c3228aa1037a06ec0794b099f6e0d62582cb9b08c12a860f384df0db92a5e3a5874305991166012801908b1287e189831a93c70ca418d47b58c0a1ed24d3c34f038a06d24cdc1dd0a8d25b60ee8548921b13dc27d880a919713fc2808aca900318244004891876e382a43ec3bb19d5215e26986d88de70eec37986ce90ab0eec4b6485389a61b7a400c6a10bba18c216dc2db1b011fd612582888fe718d444186308bf3031421284608847062c0eb4175884617e40ba47cf87920fc2098c1030262131c0ad47c39a221dea3dfcc9110e91ef627d84f710dd1ee63dc84f509e2214a3dcc85509fe2a5a056c67701591afe35f8aa109f6215235fc4f509de215a35ac3b50869145e35a889109ea2d8a0e9c1731d66012c76040f9897e1f0a07bc7bf06721efc18584810c9e0cdc3de8ced01ee133c49140f78a2e03d43df83370f9e232c43e80f71002067c3de830b19560df466d81c519d2033c2408ced034a035c07c864f121a1fd43f986bf086e137c03c8b4d02aa2eec0e9853f06421ee46778cd10a360b8467b47bd9196145c07a87bf066e1f3c3de887d8c9e194c32a8b09121a09e23dec0f501ee20043de81a4900303d4327887d121a205a3dec6510d02193c32a82c7045e200435687bc9197145c240864f0ca6232c26784df0f7a2c223e7c7bf065a145c07a864f0caa295c400831a8f7f145c32786550f9e1efc4f1490d9d7a04dc13f8154919734e41c08cc48f7f03d432786550f7e200626786d68f9f145c07a880102be133c19986550a2e03d4400815513361f3c0af4801867a01e407a864f0caa232c3dfc31b026e133c0ac45178f7e193c329890d0d02145c342863b0f7e120407a864f0caa269c40084cf1b0a34e40ad862b026e2d3a400c4811002133c6c248018f7e145c24084cf00f234e43158800934f12042678d988f7f0ce428b80f50d021a1432a833d06661efc31d89e111ae30f44d347bf8672145c24087bf099e361469c862b1b311efe31186530caa27143df8d990f9f137c27b89d88f7f194432a89db0b662782353c6810d0a18ea28bc4810f7e1a9c267830b19da3b5c6cc80dd0ca2193c76187cf028e0a0428b85ae8f9f3b5c06e8b471d9602ea353c7bf01ba120435387cf143e366476b8b051d862a963288655135628042d68a048a2f190c322851707be167474484b68f9f12043df864f0caa2a9450b84cf0c9e194432a8a070f9e19146cc8d850c4a169c6ce8a0f1d12320a552c7bf01ba287c76b8ec2943f133c3df48c78746231a3dfc64f0caa287c4f18d1b04ae193c32a8a1f13c60374552814902a61efc6c68c7b17c6038401680cb00ca1b0c45d8333024d1efe32a864f13c619444ed8653138a16cc4f084df09ee1efa552c6550c9e278c32889db090203d434086851b3216cc2d489e113ba18c43058079052a056a50fc64f0ca60ce4486cb0910fa07843dec4f716991a9e06e80f5099e1376327865506363af402f86bd1db61a9a240c0f5097212043e18ef70f7a1374353c6a71dae193c32a831b03ce04dc06c815a8d4f193c32a864503be0c6c09b8c890966114c35347ed8caa243450f88cf0982) (q (ReplayFast.packedGroup 6 0x2ac5f58f010616002c27f80fc803b004c06582b108561d3200bc41b0b9618c2009c5e1000207fc16680110ca6195417a82f70562005c009801d023e00640268037017e1d3420985830d8600b40be80490316332c0148cb88093324c0148ca4805b107c05f807b00a6352c660802d035a062c20d8c9b0b96260c6c88d8905c6112c20040298ca2193c32a8028806f19443278655181a308c014c2710ada250400fc33911a1004e0a78141003e004c00ec18708263062009c6530caa047c009804d0039007e32786551921007634081bf0176079c60c8545017e1d34227802c802f312400082f505ee0ac432786530caa306420981870322063c6608c9b14360c2c07b826d11b2232426f84bd1b09000601480cb05ea005c00f82c108b200042f08623006e012400e8c0d20761b341b28461086e10f421d8c1f10621cda00ec5e1006e1a043188017003e194432a82f5009e08cc0f88bff0bc200a432982c108b20f24219801d0196000417b845118460a54671873d04ce2fbc0d382df181101263288653083e0124030c04f0791012620f80cb00a6018c3118c0d084240ec60a86c30d9a0d940248f17180601fc3218311184a028c614843f05ba307c608846508020e1c28683ce809311441f883f7082e133c43f8084806f00a417a8017003e0b0422c86550002018c008865305ee0ac401b80490852104c0c389271886063c6498c1b14350126065874c806f032c3288653009e04b2014c2f5002e007c16084590ca2194c1588029009e0f2420f8c19017e1d32014c01718320ac405f874d002e306420f82f5002e007c16084590052106c016cd77084e3562014c02b05820ac42df887f0e86341c6c68d1f03de0b6413382991f622e5200fcce9002e2fec01580bf06b21b341b282b10826061c3a6841f0002194432982f70c4610942148ce519be0e3c00f83c919c2013421d8c3108ca063c29b8a1b1909007e030801717f600ac2f080010d02188c1f2863119da3a24677843d0a761bba00bc01f03d200dc16382c319aa01fc00082f70bc2005c0c3819703363214618802d01c6018402986810c621154744835905220a5439e8cef0d86069c62f8cdb087a22ec014840100fa0d740914017803e01840f48037058e0b0c66a807f0002014c00886530caa0bd42f0862302e230c401681b3002e02640248cdf05c211547448b57052233bc6688359034e10f416c898685c33354321831119ee30a421f8ce507120b820d9c2f7013e007c03081e9006e0b1c00080110d02178431184190c6210f47448cee803f07a401b82c70002018c00882f70c4633841b3801f07e105c6022811e803f10ec16386510ca6012402a8ce508320f24843801f030e065c0cd8e89190a30c467780e3005a13ac0d98b090dfa05c220cc6530caa107c04d8461023e1d646188fb7005a0d621b3c6811521015602486510ca60152170c42104b617043ab83cd07a507a61638ce8806f0b1c0658ce880030bd400080c7017e32ac5588bf6800300dc328865305ea0ac40008ce91ab22ac4160804f18321164096c7db0e99000601b80110ca619541588001025a07a465c8c0d0826061c0c88927188507a617a82c108b2194432985e10562013c1e4841f086607a43a68bf683d3194432a82f5009e08cc0f881e9003a194c16084590792107c00882b10c460b84493874d18062ffc5f582d9005a0d6436186cd0e360d9414c82390b7e3a4c60f42e18ca2194c17a84590792107c15881870342104c5ff82e10eb23edc2e642e18c4608e42308c1f086e071c671412d8ca619546558cdf17f6104c0c38191186202ae026811e800300dc3288653058e337c024800100ab0e3c7704001806e0b1c66f80490586335403f82f51956014c00886510ca619543118ce5087202ac1ac8001005a30c408f8199030e026c64285fb00360f240d48cdb08e20e3402a870106ce05c416e84eb19ee24ac677405599c240241b28f210472161c677825112560152055c4390d861b3478b8365132e1184676841f07ca006c6708f2119e6161c2c6825119a100de17a82b10c460e84018812d006e0b1c67483591f6e1b343ac80ab04b63392055c2f5058e0d64361802919d20b0c66a80110ca61954311900906ca08e4677844f05c2107c007809908ce118408f89830a6e10fc6188c8519ee02ac495834119b50b86679841515f21064012838519c221fc128843b07a21634668403785620bd40968031074217843118435006e30645fd82c108b20d6436683650472307c051845704b6105460a425b884238aa051c643184a0c4421f8d0f08c2108460a403780220ac40188037014633a201bc0310ca619541ac84130d8a061c0c88f97124e00dc624412d806232ac6608ab117ee028e01b8b090da5015e19c88d280ab33cc67b8ce119a20b84133805680371944329801704b5004602a80e70caa0bd400d864f05ee0c6c07f8327025a1b2401082f500aa039c32a864f06360ca41288587062603fc074801100c619444ae86810bc2188c0ae80a7014609b432a864f0ca6137c48688ce814719443298c5f190a33a46708347087618dc37b8cdf06ca134405146c985ea015407386550c9e0c6c193831301fe03a4008865112ba006c17b80c7025a316c6408cab068e00bc136825d9d2e1b24035412d837e053c36e81e680ab) (ReplayFast.packedGroup 6 0x17220b8c5e70dcd05b62f2821d0fed054e0a98e2d056e38920a9c2b9056a388a0a4c5e7086904b630c861f08a20b4a08fc42d1f0503f625083f481f307e412840f783e201aa072c5590489038e2cc864c81972fb45c940c799ae0c0205fc07b07e102be0fd82ae8157032474040a7893608fa051c59b01131154042407f80be19341c980ef1cd211f203ec38b07a101ee02d83d480d70e4c38f406781a218ac232406382660c9a01dc27d017900de31188fe8053298c504401d899e1d5200dc2731519005e3508528802303142128439160a0222000c2f50002006c77a8011065201740148bb7037a338c01b87c8802300dc014800100362edc17a8ef500221a0417b85e1002e0934053803a802f2f6c77a86430d02194c32a8a970e961d0c00e8bc31776056c5d584dd002e0c2c0de8295064215140f08bc9036a115c227817f17ce0c445e98bb30b820d044d9403b80360fd401bc01b00020bd40148bb71dea1a042f0814f02922eac1948327175e017c0df8ce301ee278c5e7849b17be115c016c6810c61006e327865505ea0c6c01b80290c9e195417a803b0036051c7698c2d005a331200dc03b006e0564194832700b61a042f08631037e338c32282f505ee1784305806b08a22a8412886e7003500ee01d82f5006e016c014868105ee17840a9814b185a32ec62d8329064e01ec65583eb01ee18c4665849b015500ee01b805b0d0217841f4863108aa338c099803b02b100de02d80290c9e195432282f5029a050c0a88471198a0c6c194832700f632ac00b84b109660f6c0e68ce28053193c32a82f5143e0744033803702aa0bd4000803700ce2ebc5eb8ef500c600a402f80110d020bdc2f0832700fa028c54b825100fe009421b84cf0109028e12680a680fb019c17a8001006e3bd41938baf17ae00a402f801105ee17845e7843b00fe2a5c126807d009618fa03ec02905ea3bd42f08a97049a017c34082cd00fa18c203fc1ab019e194c32a82c302e206645e18187176601fc07283471b023d2c16e870717ce075c28d853f17bd00de031815105ea193c32a831b05ea00a403d806300ce017c17b85e1006e0c9a03ec60b112a0da4671403783a21a0423883e907d618c401b851b015e2d8c051807c815f193c32a8a21119d02ae28d807c814714fc6248c731ace126c07b407d84de194432a8c4f1aba0c2c2b688d0806f193c32a8ce9119e14fc01b407b80820192033c0630052000417a814b1dea0c841be8bc880c71a040e8854d00c600a402f82f500ce01f4327865500e2019418d813700f501f634081d10a9a0bd417b8ef508ba04cc76c8ce280cf00a4327865505ea0bdc2f08c9103a2019a03dc64f0caa233c00b8eee80d7017c28d83ed1912014a033c6810a9a017c32786550c62146c29e405388aa014a032c6510caa07c4119405396ae166c0128084805b014c467402983a2000417a82f7005201740168ef50266338c238864f0caa233c5eb853f1db22f7a031c2f500020744327865517b63b4c7788bd6805b00a40e8864f0caa0bd40a1814b1da600b462688cf0a823122016c1d100520bd417b814b1da60174090864f0caa0c6c4678133064a338c1a880f70c9e194c32a8063005a2a7a031c64f0caa018c016c49d005a171a031c64f0ca6195413c40538c9e194c32a848101f212ec13c4049835612640944039887622f201bc51b19dd00a617a81b6802701fc16d400b8a4617c2000c6550ca60044009800b003a0b0c000864f05ea0bdc158831b04da00dc0a48295037a04dc0148187032e078400b8d23189a327c0f68f010ba6019c3884029886e09b4017868103ce14dc2a284530072421c20f806b08be1b141aa80288073018c1f740378caa193c18d8653003a018c1938329037e418401b879b0be230147a7403780be06fc0cb8539005b3b642f8401d833605c2005c47100260b0c000802f00c6004432786530caa0bd417b82b10c460c6c13688cf001605c4024815500ba04cc671843700d61b14366898106aa0d9401480cb08c2107c84381d5185a00b465c400b85ea1954327831b062600041368013058600bc03182b1030e026c00e800b02aa066401b81ed0072320462d825d068d00e6136802f0c9e194c44e86c506aa082419c8aec806f322c6328cb1018e122a005c26d005e051403586c30d8a3c444c08355006e30e4780800b007100de189826d03da05b47808c35185a0c841be8c3e8053347c7818c48803b0bd432a864f119e0004136831b00260b0c017806302ba0174099813719c6005c6918d8506261a040658a1d00ca115c22986c31e2214ac18683211a1636742218d6a802f193c10287ec8027000401786810c9e195417a82f70bc2004c06583590d8622ec00e801704da00dc60e804900522fdc2a68ef08053078401440498c9e19544028339102d00a632a864f06360c4c46782050a7603dc60f8beb038205040f38bef032a00a201bc0cb005e0d6436683650d8a260432a84cf09be02bc01b8bf7029e05245f58bef01c200e201bc6810c4608e41be8c1f0c7a3022014c34717e5005e0c382f5003a004c0658001005e0d6436683650d8a0d544c085e103fe0b3400886810ca61954158862304da00a41d0825b086a30540168beb023e006400b402d8ca21954780830b0016234446380fc8053061c3298655181a))) (q (ReplayFast.packedGroup 6 0x385a380c23f00fa126472a40f789c6049c1be827d008201940f8805b01ee31f4128806b01d703ac0808cb7046503de13e804100ca016c19080e71aa603da093c27d1daa0fac13e814d1c3e0f9c70c81431bce126470e843b008201940f8805b04a20c4c6668587047e1d2474b812701be01aa378c6f10dfb09f40f880410a5d1bc6481855707ce0ab2377c54d03821512373c4851d191b563518544801b3adc1da800d08ea17441f74699832a114434c44bb960e2e2c5ac84bb16691b4e19c89f68d93176c2b382a106211b1e22887a28d4b11443f1451193fe14444ec45ab8b56205c2d488128b5716ac2db88a2807f016c01f8eba833b03fc0ce469f98c213fc656466193ca12f44ea463f8f0a0dca31ec64d1d6603ac03546378d06314230dc6a90c7610cc06b861a8b8317942e082150ed5113e0e3844f1d9a008c7d3461b8866415421743c18782192c36345fb848e0a1a2f8c4d90de9174e25c81588b9b0edc23c419988e60664263848f088e0e3411e401d826e0072072c3b701c9172622884148b830ab435982290535163610a8c328b172be41cd84b28b0b329c4124583841a086c013456d88e608f21a9c0f3115d0c161a983048aab0ce4557454397ba285a29fc7e5128114f619c8c3a8a530ce44dd450d933228ea26ec65d0cae2962268c78916f9111e0818113004d06a609788b4818306a406040a7888e029a01cc0cf007112d633d87fe831b15ac0c644b189a61eda257c4d906b90b7e02d82de83ab14dc0ea403b808200ea0b1cf2302c5128634a8e82893b157c703448f898e1982245c4df10f512063448afc881b199c20642c18d460b0223cc5d70b09070e0e18eea88e3016c6aa446f81d21ca2233c015091d103632b840c86ff1794623412586fe0492230cd5f1aad035606a88508847012c75740c18182108a22fc60b07ba240a22ec119020e22ba22cc5e30e25112e354854488871dfc2bf831e887b04540cc441b821e106626c86de8197032c35244018bc23afa1f4c6510ec50f561fb84a507e90e962348a93064d0d7608983bd04810a3e2ab8e830b39032e06584e11425032e20084d5019606b608983bd0485032e0d689df07d20ccc4d2866711aa078426a87cd01960a3c16a810306b90a3e73482470651032e19989a50cce235414783d50382194c20d8a150a060e9450887cd02820b540368b5b1cd212a422b80cb048e282c19283a306ea3ab44af41ad8666269433388d509aa0e943e6847304b6198411e81ad02610d7620c8333134a199c46a841b142a0f5428183a514221f347398a0b035a17d41d188ab12be12641ae8a030bca099a20cc333134a199c46a83a51ce606b420d8a15074a284450586190bea38221f4c3e9021e1062216c3ab04790fa626a866707d2057a215c10f02bd109e26f815e8843135434f441b874a1a8c1ea85230cce235419989a50832106c4f685250f9a02ec27984f1137e273c04888dc88370dac18689930c3510664f684f51065104e3c1836b16d90f561ea83f910650f3e10e8890874b0e941e784d30803258c4e743cf89c21aa41e78547132218c406e87cd133602ec22a83f507d301e446a43d589ea27b2147c8330cf6060c14789b302d227b21e7c3cf0a8611c21e7c6a90a9a1aa43e68359074b177c39c43a385da16b42fa879315e50e26513832d06722a221c3cd931b050da659781111d650d9e1db83a686bb154457983a50b210d66581863a81f303e41944341838a0dda185c10d02bd03962eb80e485ef04dc0fd8b8885c7140c57942e19d6605cc08880bc8583148c30a830685030b0402082811d66400a13fc27f04a10b7e06c873a85bb0a4c2aa42db81d62ef216cc51d0a8d0ade08a82d508ea11dc6d081b883f31c746d8413187ae11cc32983bd07ce030c0988ebd03f2009a04fc0e902fd0116022809e856b1aa4136429d899e0a72159cac7182d0a6616982cd08a21ea214ac789171909ce0108015046109c6359826084df045c0dc426d8cf21bc2133cd151a121acc3b58c7e84bb0e8c2b741d78bb210d20eac33d03ae0754237865b0d460c1c29287eb0a4602ec48d833913ae3ad40f2807310f2097427f8b0084bb135408a815e83af075432d86590cba195c5b38b4314ce2dc40eb89f3067624c412dc24b1d79075e32b81d70cb22dc432e8a670cb62d0c3fd8137099a3af4125824d02e6082423c83e1096508260fd81ee840b15841f0859c83f7012c020815a83df009c080852e83af195c32e8a670cb22dc42ab8e750cae0cf449841d58cae07545b3865703ae27cc5e386570cb22dc432e8a670496196c75e8b4283db0f7c3d641d78cae19645b8865d14ce196c5a187fb0caa04dc26681d71d7a0794126859702b239ec68e81010222009a0ebc137099a3af435e859b0a3612d20eac1d503ae07b4495865d14b6196c35e8b3a83db196c0ea81d716760f7c32e8bb914b5075e30a81d71b4e147c2c583df099212d40f485ce83af075c28f858b07be132425a84af0642192c2d041d78c2a196c3f581d70d2a0dbc05d81e983ca185a0ebc65d0cb6293419e89931235075632d865916c217fc59e41b780be217a0d9c44f0e69054e0a98dc31b7a0acc6df41ad941616b4508419b80be03da0ccc4c70da9065e2f28244832b176c15182d283231efc27f84fb163905f60dd8eb301d2) (q (ReplayFast.packedGroup 6 0xcc44a0403f807e0cc419e884c807f201c19988168067010411985571509004e3258352802309f40f88251006601d41f583e704fa07c4020805b09c601f41d683b70ed60da41168011058a18cc07f801301aa0562009c0ff00b6010413e8039064e056439d81bf0c2a14e2008c06700b207c402d801100fa1dac06f804104fa138c1f38039075a0edc2e485970e7e0c4c2c3803300ea0fac03283270a3625ac0248127007e004c0ac873b0c2a18440638e351c6204ac71c406780b2010413e81f100b60fac00880750066138c1f3803900fa0eb43b58369045a037c2bd83b70b92165c39f858700ca0b9416587c5024e00fc0098275064e056428d82df0c220abc19f80670cd22eb4279892e80cf39447248e1302ea396202cc4e30e7e01f41dd805b03e209f41f5801100ea00cc02083e700720eb43b58369045a037c2bd83b70b9215ac2cb858700ca02040a68059064e03cc28d873b037e11ec21b861508be184406382cb055e0cfc03380c10c5609d44a883390be5030606081e1119e033c25d866908b62eb2067cdef1c1e38cc71b81751c75030662586690f4237bc719849b1c75019e0c381e70a6e030431580670eb2100c13a85ba818f23e47a740c1830e0304334869e8183383c6ec818f1b810206020827d03e2016c1f5803307ce00e403e83ad0ed60edc1dd859700ca02040ce80c1007e28da060ce7b10b9020609384b50305004e01980131ba101f602d804104fa0f9c00884e30072165c39f83130b0e00cc03a83eb00ca07c4119852f1d6a08240a6863d064e0e141d4838f0722060c7fd851b008a12cc0248189010201f462c8c7718f231746378bf10fae12540c5887881031bdc7a590090e0e0f4465e8d6d1826325c0c584e880fb0d1c0948ca1092e328a024c6791ad2361c63a8d79093219a456a403983e2240c2ce82330ac20da201bc8730a022b32019c27d03e2010402d8143049e14bc097876a802703d400980330072051c6f6837b1be500ce03a801107d60f9c13e804103e2016c2248251009237fc6f68a370ce614bc48182750e7619a401b892f121618444a683ff1bf5004e07a801307ce09f40f8804100b6036c3a1893705021d1c01985870a5e240c15883ad076e1dac2e4834f01be04bc6fd8de11bee37a46db8441031e01f43a28f271f2e15f43208df31bca06fc063837480930edc1d481ef046500e66f683811bc9004e0f8805b04fa01040248233076e15ec2bc803900260fac1f3806500ea056406a805904fe1d2c16540598376240c09381b717b1012601c827d03e20104113852e8077254417688c0807307c402d803b129e01041d68b2e802709f40f8804100b60122008c013002200e4700404981da1dac2974039828e3874224837d1c8100ce16387468023012437e803903e209f412885970b0e004406783e70092004c060843b0082019402d83b700b21f143b58ab7024e01fc6e98dfd1be2378c03e80d10e8a3e5c0198db9058a00f2019c033031e1c8a02cc03903e209f412885970022033c1f3801301820104032805b0ed6016422480ef0012193202cc76b04a2165c2c3843b00b231f46fe8df11bd62adc093808100fa03441688de31ef23dfc0d38b530362115c29a86951be9033e0248037007309f40f880d304a100de36383b70df90046024827d03e201043a1852f01a60eb41db85c9008209f40098039009207c429780db0e8e0ac43a180d30b2e0b1c032803700b6033c0a38bd91ba636e46fe81270066378c0c78010819f33346eb8dbb1c36049c0198b8f002100e649b827d009201040f8852f076e0eb406d874705621d0c0698587058e0a041f383eb0026030421d80cf11fe188c305887f0c12105c070803908ca08e47028e5d0a6e04dc099853281c31d643ab8f791f2e01f46ee86411b9103066fc814708922e7470c40a7887e18a4232401384fa07c4127804907d60f9c13e804103e20c4c0098ddf1cb6392c24c8efb0a5e1bdc1db9009063a394c363890304a1004e13e81f104a203041f5805b0b0e004c21d80e10dee402407b80a7047e126470f8e5d01b206ca070c0d30b2e0c4c02483eb04fa010403281f100b60d1c29780e11df612646cd81271c2d038662a81271ba9004e06985970b0e0c4c060804907d60f9c13e804100ca07c402d8d731c3239346ed80d90a5e0eb42bd83b7024a049c70885c9035e0d1c37b83652012391c21c82d301c2393402d8123092e004a091c0e11c9a016c1698e470246004e7278457035607041488013018a371a0d5c8c30942371c31185f8824f1dac078864c824b0edc1d68d7302421a943b5864d1c8e0c9c07884390a3638445a98e4f092e048e275853b0249004e07b8e2f1c7e391c21c801281ef10ec38040d380920fac1f3827d0082240c378859d017a179c325856105aa0f22060c3eb009207440908158809309f40f88041009203046c780eb04a1030602480e901be008c09380f70356138c18983eb07ce09f40f8804100b6048c7a587070e1a3934708854109d203040c38dc71f92034c0228445076e08ca386c0df03560c4c09186f7201209f402081f1087609442c3823f0932366c075404981ee138c189812707d60f9c13e81f100b63654386867b1b1e35cc0048b31087609442c380488e1b016c0f8827d0082019403540498e021d2474b8049068e) (ReplayFast.packedGroup 6 0x23d42d145f98d52173e2ef835988960d6436c4423884608ea29dc3cb0b9e14ea033c2f500cd17ce30583dd0b45173e26f899300f233643fa83dd05f209fc2e7815c8a77367c19c824b180e01e414382bd0e6620b2274c4ff191d119e09983288797199c23385af0a760f2c19c89ab154a04dc26780791d62137427483d70181119e29d851b08cd16361ef81370adb133c5dc87f1064e24ac2ce453b879616cc2b685a90cce16bc2f9858d165212ec29d442b83c210aa2c6c3cb0b5216cc2b6833913563ad427f88a08adb199c2c683cb0b6616dc19c870b1d6a15b440a45c1858211922c6c5f30b1a1a8c2e045f3879616a42d98467170a17cc27d88a08be73ad429dc3391355119e29d83cb0b6e16cc233856d89ea24b2233c24b1b3e01e460387f5050e0af42208e8505fe02c4059856d08ce194c26c85ed82be1aec24284228adb3bcc58f446788ce0f2a29dc3cb0b6e16cc2b6853b102901de1258077050d15b66cf824b079616cc03c8c07050e0af42b68339106915b61258c071b3e01e414384410fea247c7428cc90796092c6038d9f00f20a1c15e84678b6622a419c84f713f50f2e3338467079615b42d783db899201e473681e503ba132405d83db19b11726264807903c239b22b6c4670796146e1ef8bb90a42147405d80751a91137603c84e91d62146c2e4802687970f2c2b6889908ce137433385af0672281425d84ff1645172608087608a6f042401344dd88ce137435183cb0b8214da26ec3cb08ce163429b43cb8b5a0f2c2b688970cce16bc23385ad0672280425d84ff16410f2e1e584670d4616e42b685c109b9119626f86a308af119422b45c189be092c6cf8079180e1fd414384411d0a15320fcc24b180e195475881f8879715b41e585b909bb24a427a84dc893f13fc48943cb8b1a119a090c3cb0242127a2ddc4ff09e222022c6cd9f049601e460387f5050e11042c1c2ff0afb0e740f4456f81ce3aca2b6c56d0ade3ad4288456f8b5a3ad4261456d8ada14ee3338eb50a7515b62338aff08ce078412584df00f2057c0ae810b01fe04cc1f585a107ba02ec1ce85468a1309342d0446788ce3ad44f444eb8672276a233c50909d62e042dc89330b5a2dfc23389f489d713ac28485b90b5a13ec408889708ce150619c882e8a770ce4385446782e6087c66386550cf6092c1948467030a0fac28ac5fd0b4101de2b6824b00ee2a9a284c5150b72142426e84fb12651426284824b1b3e14ec19c852f105d14ee284854104960ca4663853b064a0dbc2b682851b3e119c15e456d87ba18545d2451b80f23ac428d454189f627d229dc24b0a733f7419245098a2a16b42848b7e8a2b145444c4537867a24fa299c3dd0c3914be03c8eb10652146e274812f004d145627d8b808a230ce4502450989f6225a275c4fb113113a6123820f050d138e3de84ff111909b6759826d02e5137644c85b91021130e19c8a008977135415b44b5898615b224dc5df0fdd12660f0819f0386056224bc611017511ee023823288cb14944b6445d97220c3222bc7e10175112617980ba861f0c3c0df881e888f0b5423b86ea827f057c0ad81d9027d0c0604d86ea81af0b2416680d7060111161238026850b0a1403d828684e705fc04f82730371016e02d8e8e8183016c060401380b6004a01cc05b0071016602d80588333016c0cc442380b6108a220c05b0b0510e602d8446882f016c2e041a980b606a2201c05b0b190ffe02d845c86d3016c1b4435980b60d621fdc05b190d04c602d8130856f016c15b427180b609c20f7c05b03dd06ce02d81b285b7016c16d43eb80b622ba1e8c05b1b6507e602d81f886fb016c28a406b80b601aa1a9c05b0d650d1e02d8ed8867f016c36e431380b62cba133c05b04cd0c1e02d8bb085df016c59f410580b6041216fc05b16150b4602d8724857b016c6d042af80b622d2148c05b0ed50a0602d873a84ff016c39e427d80b6338a13ac05b052109b602d84448483016c73c40bb80b602ea013c05b004d08fe02d8e68847317846ad42098caa16020ddc5651a4106de2f387ee8363195413641af821a1c3a0d5c0911691037e06f8750834f179c04d82cc81bf037c3b9419d804234ea0c7c0d705fd062e054864c83130ce406540a980b602a20c3c101030b016c3cb41838c1e0c1a0bac5db0d0d05962af860f06221a0c1834151875e08f208bc05b022e28aa0a3c0dd060104ae126859e816b1aa41f4405f8136179c167405d8d460c3202dc05d00b6017c19983390f5e1f1c05a87d302561eec086815503c20af2095c7af00be0ccc19c87c7016a13fc3e940b589b204542f6405f8fb2017c02e80b50fb204ac3ec85ed022a04343f384ff0f8104ae26c84df0ff904a626f844a824f15442d3856e824b0f9c2d041238e960c9207bc55d03e20c5a00bc36f002d03d6266899a805b1a1401640ed8a1214444f340e18d02151206fc3fb02c9035623c8ec080ff04dc03f40d3836a0612067ce71013d031e27b8b24818312cc3f886490071020617482ef132901f632d84dc80cf17844c8404189a6090a01ccd1d1d1500ce01983330662248a019c8e3067a295a008c27d1da2019c0f8827d002200cc020805b00720f64597406780ce00442cd83ec80cf07c413e8011006605447594059888e0902024c04914f20cf447440498666))))) (q (q (q (ReplayFast.packedGroup 6 0x24e427b8916839b019c00982810776073415ac4d907ed0a063c68012839b155c130847900221eb4299859e816b1b6413040a387ca0a3a033c013016a105c011826d0146004c2ee80b500ce0ad43798139953e13f429e40b58026028c2ee80b504ce264435482c705f22ad417d89530c0e0df413d813906460a040e6854a85f7177455a86a90ca232d422888c50db50b1e17c85dd04ce117c12582c7017502d600985dd073a028c55a899105f6236c33c80b4873b004c2ee80a313221aa417d80db1d460f1c1ce854a878f132468643b388721b9218bc015078e0c5c1d98651055a192c3238422858f04e419442b58d5217743288615058e112c22882b51969112e4628580858f18543288d0515b2182c1d88581058e2c7a0a5c1070475028e00985dd0146099c097814b0026028c1dd84d9089515b632886790ab22ada28fc1cd0a61052e0a5801288971a5c5fc83f68147004c28f80a30f960eec2b686970456112a051c0130a3e028c2ca444b8bba112c07b45c585220d4c156456d8ada004c20d856e8b2b16541ae84f709f216c4480439b8736114418845958b2a014c27e85b115d116ae09d80f68b47194407c456d802617742b680598776136402c45998aba09441924597899e3bfa2b7c56f153d165658c85b1122115be33386b28adb004c051885c8ad303dc09783528ac703fc4ab453b87ce00443d6451f80262a6c0a5c885014717740a5826706ce156c44883b700f21aec5388c07099e09ec051863482970d9c2ad86470c960edc448865102960fdc0088c0708e1052e44889710bba03dc26783670aba156c4b883b7025e052c013851794e2011c271c395086101661d982ad0c96157402c431785360c5c1e3835289bb19441a9806b074d112e2b78352848309042ad82de81ef0ca407b8250879702cc05c81e6858f177433d867d1f4e0dd43748433058e3f6a0d4c36f0a4a0b9a00fc51f0992112a009c3cb0352007c00984dd0949082633d8208894b1aa426f8cd90d761294229854489bb06a41ed801e896713f443144af8c2a177c613861a88cf00441f9435d89ee13e4565432b872a1bfa118c569156d06a60d4835d0656007c11889f486bb0cac0d4801f09b20c7c301432b83520cac6ba81a90656138c58b432b83520ce427b89cb1d6a1ef20d4c0130b5206a4195888f1d6a1b4a195c4ff16323a9c369431f876a1aea0d4c733035109f627b89cc835306a47538339105908de19c89dc8463136408a84dd07561eaa0d4c5a9002613ec27b8870825701e42678e6d1e9e1af206cc4f71225007e19e80130796007c26f85f9138e04ac06c8501102104ae33385a90b6e16ac28089088127178413e863a803f0cf409580130126007c75a84fb102104ae0098d4f0cce007c75a84fb0b55015e095809309ee06a200fc057098616c400f40578b5216dc02b4205804a006411841a9964216c44894093812624ca09ec4d919b104ae2d485b71a9e04a627b891481b32bc42d88906812716c45bf405389ee13f44824013846e3a9c00940438a6e3aca009c2370a760f2c06c80430026073430e81cd09b23cdc18f81a88027010c11b84d9079614ec06c812b002609342cb80530642024c1f681bf075610e40ac4013879608dc021812b0c16136409484b307ea16841f58075025e040c00980ba82530f2c11b812b0b2a119c049c3cb0a7608dc06c8043025604a430285eb0efe18f432983750cf61ccc049864d169636bc1a88667069e0a3409e87b30d1e171a09ec78110c2171428b412b89b23cdc31181ad025604f20d4c4d90c6a3cdc32985f30b3e09fc03d864b0ac615841fb84af035210e40ab4043846e13641e5853b01b20814305856d02660d7402183ed06563a1c1268597027915b61e5853b046e0364102860b09b202ec03a83f500a60c92296c80f0b6e2232259c4d900e20ef41f9435d80a60caa102c23709b20f2c79b8205049a188c0d6813c863f18d418f86230b390c7e12683d907ba166421c827d212a01ec09e822f077a0142102c59f0c960cac257812f07d504f6329823f0c9903661ef8473098a12cc641813d040a182c05d8d0d01b2182442b835c840b11cc2628c8307be12cc10285a2846f0f2c2b686a5046e0c7c30486330d8e18c218fc31f039a14b418f81cd0a6a0f7431885f2863f0c7c193832503961b1c29a860b0c6108de35283cb0ada1bc40e682370c3b1824296c60b0a6908de1e586a50de207342b6853b0c6a18746ad85e10b8208dc296461d839a15b430e85348de31a941e5856d0a76199c18f86f10c1614d433486a909be1bba378c53b079615b418f86a50de2187630e852a8de314ec1e5856d063e1a943338535016218d44418ab50cd11a9635283cb02521b7675a886a8db300441f846338c66167a318c24d0c621672363c24d07b20da2359c4f7119d1a961e581290cce14ec334c8cf0caf13dc54f464187b211f4071456d87be04dc28d856c8c7b195c32d8b510b6e2492319c5630c6315841b44537823a14da1d7c3c305aa08f41d78438878711d411f84390786090a311c5630c450ffe32583ff05a9188e325856108720b5230ec6a901661fca23dc2c908f60b2a009c1c50025185635485df0c61045e08b8eb28c2307740ae435d88e60d742cd84b3027a3f4a1aec92b06490816126820508e604ec1ae80268b47) (q (ReplayFast.packedGroup 6 0x20fa140c4ff09fa20f2138c3c709fe0bea044c089121a2442111c3b5082e36ba108c00b148616dc470414f8cb61974528413b866623aa095c667071103f61108c6881ef140427a8a3081e30ce441240ef8ca2178c05640b589fe13f443240af947e13cc516408989fe13dc407407f86823a7a03dc4ff195101de2788a5c80c70fac2cf4013852e002e031800b00260eec26c841907ed019e19c8d0280b3177402c40638016004c022c3bb0255002e033801300f6002c2ac85d712a611e474d8d090cee0114011812f16ee0a9c18c850f0c2603ba022c65100d5005e01e81a4801701dc03d801700ce19dc0098651016a1a8c0228211001601e426f845d06d61aec66c857905220eb404485d10d5e0c3c4ab400b8d4606a40058270808b019c05a86a300f601dc00b867700261944031807909be224403f828708ba192c1b5832107ee2bfc05780fd02b615d407b8044816b01ec03b8067002604ec1118211029e02d41db835c816b019c140807b025e301c00980770276088c108814f043a01e400b8677016a15dc1cb835c816b008c32886af0c9a2e5c0aa80f1158a0f2c04280b48503004c033807700f604ec1118211029e0d4c1af812906b9053e2ee86a10b8a301c3a186e88277004c448806700f6018c03b835c808b0114166407f80f20a1c12387650ca23a6c130864d077e01fc1c98e8d1d0a28da094c3b1172d03f61458e8502b903de17980730515018e2ee8cf50c1a1a8464e80bb06de018a03bc07700ce01ec009824b0aae19dc3288a9d1b3e0d7a03bc06700ee01ee03d80670127137c049407b850201ec09440ef876e105205fc04700960692049c4650a461b5203dc01700ce19dc00986510bba20043508cf50c1a024c69980fd042e08ac12884dd017e0dbc31d807b07e215e454e40bf900219dc32885dd19ea183469986a105ce03dc07781cb017e1ba207ec1730127019c00985dd19ea183435080170cee194407e813b0af20eb432680ef06de024c33a847c81df194433b85790c9a177440080f701de066c192413b80ce004c2ee8cf50c1a1a8440080170cee1944699813b06de02fc31d413b8b320e9a07ec0130d2e2d541df80130bba019c4008568802f004c42a80670cee004c32880fd029e084400b8579156e0a4200bc067002e0df400980fd06d2053c2ff8211044619dc09d835d0bc62e5c325855b085e0e0457b84b6848313a464c88288277194409d802706a634720a7c067002e0df400985ff11220d7200bc01301fa019c35080170a4e09c207ec33900ce19dc009837d01fa0ad41d98241029e16aa1d9c37d01fa0ce40b982b5985e100a07ec37d00ce004c2ee86a1002e149c05d863b01b603f400980670bba0df435080170c76149c05d80db0cee0ad21bec0670cee004c328855707be2adc3d6824d052233ac00884cf07e50d761ae837c87033a4c21740fd877e03dc328813b06a62fd425580fc856b0e9c1fb83f10c96129c2d1427187f61ba2052c3bb04e1019e00980a5039a019a138c4d30d9e0f9423a847706bd07361dd8079056904ae130864b0ab6157421c823a80cf0ce405280130256254c11080670b5a09c40e689cc84e304ac26480670b5a004c0958479014a254c110833904e1019e009812b08f202944a9822100ce0ce44e883b70a2504ae19c80a500ce004c1c0812b076616b434e89cc87671a744e8412b8026029434e8013014a0ce41c0812b0b5a13dc4fb8cc304e30edc4de412b8256019c00980a506720edc34e85128257004c05282710672019c0958381002602941d9851389fa2702138c2211d6206e408082708993004c05281cd8bae156423c86790ca2092c3d6838d153a073222fc56304cd0ece22c83b7072a01e41f8439787e20e542174381814a019c009824b15b6144c3d6435d8b5a0d7457484fd16310df61be8b1b09f22b321bec4f70d250da632886790bae254c23c856d1a1201aa095c137014a004c095822304220f6c03c8c3d099e057416d86b90b2e0704298412b826e029403380130ca2199c1ed8079099e1d940ae86ab1d0a04ac2f289ae86bf088c1088026839b1fdc6848223004d029600981cd014a214c1dd84d307ca0fdc00882c6864708fc1d9414f8cfe15dc16f40a580ce053c1be81cd002615ac0b98eb509be089c1158ac306d2175c2f1857b1d66029417e833d0c32117c1918e451c7a373c1c08e21029a0fcc6da839506be395a1b4c37d002605cc11582170b8a008c1b4428f89e213f4570414f80260df40e6806702e6085c11584c90cfe1a0c2eb8cb71d660c4c1cb828f0a96053c2a244c986fa004c2ab81730456085c0e682ad09be171429d81011275105e57b83ec86fb0cf420b432386fa3b142f7832288971be4762868e882f019c225841688bf117c2d68915097a247222fc917097a2482225c01312e204e2211c4fd153d028e3fb868319d6254c2a680a30a950f1e480850110150bee27e8808839b004c17d83bb078e073220cc01108320b1e0a18328839b019c0e682c7039a019c20bc3390807234c2d688d687cb0984325823c878f0f1c10b822b047e1a321e3c2610372156c2ae8536873b1794201437d86fa252a114c2290ad20ab21bec5ad12850c8e2d6894885f7019c0e68129825216e42d88b2909ee2e12163c5b90b620ce45064129858e16b40948934858f) (ReplayFast.packedGroup 6 0x8c03f81731d3e053c0bf407d81c6004c09585c119862f941d08333037a04f403e877b0f861dbc17a878f09fe259452585ef0e2906f61bc8a42827b212427f8a44825701ec071c11b002601e406184bb01bb045426c807902b61b5c0de865503ce03743fa828917ca04f41a280e2824b0ef41d58537022f08fc37240bf847a090c00fc4750a6d005657283ff0249004e005812b0b5a16e41998015002623ac34e837c8027002c08b8013002a199c00f80bf0636045c00a8013003e07b626f81ec822f04ac2d6800b0446045c1be42238016004c199801512e20dba08bc013025616e400a833300161a7418588e08027005420d822300250056199812b0b7216b42d9800b14e623a400a84df04fa007c0f082f31add0056199812b001616cc00a8a6904fa13dc08b427d8256002c19985b3134204542f88a5d09e628d2029c053122213e4480426f84fa27da111c4d9022a1b7a0f6c36d01fe18dc13340bf83c204340cf81a5017e137c4b881ed1d42028438b8972825700540058667071200540058333025629b4111811b09ee291a111c0150666002c0958a6d09f6212a010c31300420612095c12b06660054137822305aa12ec75a801e870304543a942b580f21aec15a83c88633137c18c436d80f20784213426f801600541b640bf817e09ba00fc013003e25c434e83810b7209c21c0c00b002a004c00f836d8d3a398a0f6c69d03d9007e005801506da16cc00f837989fe211a1b6c0150016007c27f8edc8687212c45388230686216a0c3c1871d650d7e07d81c902b9093e1998a5483db07b4127832f842e05ca00fc333022d004e009800b025616b41be401380260cbc00f833912e2029405a4341853e07f2197c339001628bc199800b09f6267a18cc3b70d750c5e4e684bd13b90c1e26f86d685eb20fc25e884085ab002c53b85a914f90b3620c88cb096502d605a8c6b105102d627f8c70806f02d401b4239898212f44ec412b801600540954223801629dc2db88ee82f705ec43984fb163505ee27b84ff112504ee32d865d14a9039e0af80e702b9045e0058a470b66290a00fc0150016199c1c485b31add005600f8015022e05cc1098225047e0c4c1d5868c826b0ef40258242822f004c08b801509b2088a08bc00b002a04fc00f82f50bc20054620821b041a03c611f84d905aa13642168438802b007c0788135178a005409d817105ea3b9c31a8be10d42188200ac13501e2007c00783a90016005400981730426045a00ac23902e2026c17a805f0c6a2f841068441002a05ea09ac3171d6a03c200ac023002a0c1c5ba813502f218fc1a781bf05990c5e005866718ae13f44cc42cd858a0682165c3f507ee0f641e440f181e201e400f800b1a5a199c108c8f318ad05ee17a85e1059e0b2c106889481e3002c00f80f10f620a5a09ac34d02f602ea078c21109be17e41a04057826a27e44b5401f80ae007c078873309a615ca078c317003e015c07882cd0f16129218bc3e5003f015c350801f0cee0fa203bc0771485007e00f89c7076203c402b86a10cee177c3f783c6803f03c402b8319003e12941e542af865e11720a7c36d055d052e32c814e8277002c09d405786be015c1bc85dd0f960eec18b864b02960d4a1bcc0570ca20d7c2ee8c3701e2002c1c086a9156a32d405c845106f2002436d4105842e171401181048703221402b835f01e2177444883b7078a0d9c2ae8381045b3ad411643818d7601e4267839680af0d7c02b80f102360f1a15ac4cf12ed015e1af800b08ca015c03c8381056a271c1d342b58bbe0ea415a842e80af03c41af89c700ad0d7e07884030d520d7c37485dd156a32d422a84df19b222ca1afc40308ca0d7c25d81150c0206e21a0c66706810d7e0788403095e0d7a232c0f1078d1176564886e8833232c438440386320164078840308320c640f383c68833236c6a643c780160f1a20bc5df0a320ed41958dae88070c641f2c3cb0f960eec325800b0d1a0a5a1e5c00b01e204ee333813a878f35bc2d4837d86660ce44d1413b8092002c2d485b7027503c6078837d02360df4078800b002604fe03c8ea9021e13643af8477027d0ece4da89b886fb03c44e3837c8763002c1d3c33306df0dbc51984fd14810e060b9820f022d0df60788eb50016199c1ae436f89f213dc516435d98ae13dc159430b89ee239a179c079061506b61d483d907e103c607881ad06ba12ec1ae82cd859a002c19982f309f61404519435d86ba0d7a1b4c36910ee13f4434436989fe1404568435f80160c3a1aec31909be17e218cc00b00f70ccc03d8a4109f620fa0d6c0f106322a6c166835d10ae06b43048ea30c6906b642b8ea303590d7643085b706ba13ec27c880886bb21842db852d0a02241218cc00b06ba25c418c434184e216dc1a042118666002c03d821086bb002c333803f09fe0ccc1084341865e3a74280886e865f13fc636431985020cd413841e780f2045426c815f02b606f40f3407f82e601fc157c72b02e506b632a84d310ae01b44c881ad029a042433f83f7090a0aba187c333050103c600580f10672266417dc501145d0bce41e84f9108901b635488570d361bbc372875300da12a43258be881e3002c33382cd18ae002c27f8a2f00160cbc27f80f0859b177c1da8daf086a3f2415acaf707e10a061408a2d0a02))) (q (ReplayFast.packedGroup 6 0x4ec019865505da0adc08d80ae8413082421742ed827612ec0be41658c1e157c2cf855f0c1e39dc0b283110afe2e1a165c81b09e2207215bc5d9015904ee75a813a813f344c154809e856b177c35a42a98552269a116c09b07520522110c4f1111508660da89a706ed062e1d5853682ff062c10c411d823a002207dc9ef01f502fe2fe8e951a6502be19980ae80ff088455e8ac0800f3ad400340578166187a011c5610b41001e0038cc700fe015c0c380bf071a3acc01184311f8a05fa05fc057030e02fc1d483ec84432cdc5518b32817f137c05f417d8666053a09dcea710d501fe02b8007198e3ac4142807e80af001c09d805709be01e40c3802302fa05fa02bc1870046015c0bf41bf85da1d9a02bc3d700ad05f60be81bf06bd001e66380068433137c15a84a4831701e426f82ca800f001c0c581091d4e138401981ad845a2c4c27a88748317062c3398ea7061e1a7a0c5c4df000f1cfc003801b027604260b9821f041e0a140848565062504ee003885c82130a9c2c440bf800e21aa00dc0330321001e0b9820f043e001c004c23f0275001e0b980bf1d6605cc10c84d70012083c2418487000e3f246be801b05dd001e2628487090605cc0048219041e14dc00381ad082d001e10c8655000d002600482b6817f083c7598537075602fa004c173043e088410c820f0caa135c2628eb30212120c004867b031601fa004c6ab0caa0bcc75986550012006e32a83050a6d002629583730d5600cc2f4801b0012354434343058cf2159432642f385e60bd601986ec800f41fc00383f085e719e424842ef80662b9a157c4f515c505fe0bf8784810b02141f7421184222c920bec34d0e2e05f40ae4037855e00dc1668dab06d10b5605d83dd07e90a561ec839308ce1682034cb3509e22de2003c3d9072a0e64003864c80131e2414a84d10a0a2d72003c009000e058c49b8068850b10440104281825a0c4211cc4a10a8d08b627f84f11111084627f889a83972c4427a887283870a3c3fc414b90ee13d458a406d847214040364147828e20ac2788828828f13fc68040fd907213fc4ea40f7901a13c440540ef8ede1e043bd8d190b85020e2dd8b0d09ea21ba023cc3d026e3af4123906105b6165a019c333006633e4199803301fa052c019833301ee33ec54381e1002629d40778211021a06bc5228047034a067c4b3818d14a6020c0a38a25097a2a0c1ab877916e61e7c53d840500c61da4476414b80660ccc51c84f314c103f6622833d01fa23b207bc033066603dc51c8d3f0fb903de199803309f229aa077cc4500670ccc07b814f0066070c2f1814b076e03bc22c8319178a0f141fc851d1d262e7c012822d0489070e19980f7015d04661bd862c81df03dc019814b0666070c07782810f62093a077c1c3006603bc0a540f78066052c07b811510a503de333831b0296029401940779d520462019c14b0666072c07b80770296072c019833301ee053c023c4cd021a0a14023818d09310a160d780ae80670ccc0a581cb01ee053c199814b039603dc03b81cb0296004c01982d481ef045410885f101ed08461c084b10509072e19986670386072c10840af964e02ba0e5c6671d52161428085191331070e0a583330cce070c62b84ff039616120e1c6670386161427a8d5e85ab07840868c69033e07fc38b85d31a8d0a6642284f514b5052e14c833302960284095414b85320ccc333835d056613ec69f85848067196c333803300c6052a14cc33317421e1a0e1c667027f04fc18d415788b618ba050c1150be1011e26681e1021a1d3c0d2819f007a055c0e181b9008e02845ba872a80a301c402840ef83c204340cf871701dd06be0f081ae850b135408a81e1034a067c092803d131109f65af84f51119093e2f184df12e20edc22c8435072a3f241f74239904e13cc41542338472271425f89c8844726b427b89b084130e541f741f9869e269c04f41cb8cce0c6c0f084df00f2057407d81cb0c2d03be08681e1033e069426f86e302ae00f422c80ef0c2e07be0e38f6e828f195410481ef0bbe2aa436d8373089e0022092c041024a084c0dc411983c2043c26a8c6280bf051c02f41078232041c1a9400f801e0bbc0b841ef8d4219dc24d40f781ee20f4279884283cf08fc14f8462835319dc350840081a3135421540a781a2029a07ac52101e905ee1c886e682c302cc1a341298d4606a2071c55b0251037614c8310819f07bc119407d86fa1f52036c4f5136d01361c9804d0791018e663869d00da092c03e8eb1180e033c304806280db038c03e844301ba01b4354807909be306c66c83d91d62173c1e4406d822a135403640dd81ba3ad403d40dd802601e4061811b01b904ee09286ce80fb04ec03e80cf03ce3ad40b0817a83cf0b041258329064a07246038d9f03cd05861258329064a072477981f8827701f40098be502763a9c111824f0cd61e7c3b7873101c6004c5e584ed09fe0d0c0868c6903c207fc0cf875102c22a0c1828ab8849f093c27640e39d6a038a127c4bd049d088e69584f709d9033e0b98eb3041e092c192832903923ad40678d1306e907e608a81b9041e3ac411f81f883cf0af414241bd89de13ec440414f829e13fc2788842829f28fc27a883e80fb01f41258d9f0a5d04f61ab8a8a80fb3ad403e412b90da13dc6d440e3830e) (q (ReplayFast.packedGroup 6 0xce41d940b18162076c0bb8f83034105960f08dcb0a9102560fa81d115e6070a028c095021601420aac4f109fa25d414781d115be0b74547414f8bca099c1df829106a603541a040f382f203fc0978e6f01e50116022814a80db0ce4036414b82e602d2091c7b3024504f632d8659046d049674287648247199c2e388d50d7a0d44225868f06762aea05ac3390169047654f84bd0f41041e32581070475014e19e805281f3192c32380f881bb11cc26381371a5d035e2f287f681ab1d2c06b40bf8d0e06940f086aa8027254c00940bd92a600ca040cacf010e25f2035c33d04e101361b581230e81006e75a801a80770a8406e4021800e02fa00dc01b00d6008409b86bd053a0f7c3258bb90d2a1672011c08100750086759811510d6195433b806b02e6008475981150202008c3208011044e1a8c0db84df009a0fca011ceb30202089410986770caa0fac28a807a804305cc0358677000e19540118eb3022a040408880bd0042178c07b833d006d008e0b9806b0cee19547598115022203540118e8c81ab32dc04f40218aae0084156406b8036001c03580bf958605ca035c00701aa006c33b8655180e0ca47598111028a050c08e8173024a084c05f806a824b044408a8677000e0814746809e823b006c1948eb3028605140888115180e19dc32a8173042e008405f83f2804315e401040d59da205ca056c0b31a6d027e003865509cd006e75a801a80f7040408880268037006c75981f900f6195404f85e7054602b417a409f813e006c75981f9023a349c06a411d800e074c00d409f80363acc03d87b103f205cc0f985cd013d035600380d51a2501ee759807b003607e41518033006d0356154827280f7006c759803703f204440808033054a001c0b980d5052222da00dceb5003501761988a7e806b0ccc46f401b806a1bb419e800701ee10f400d4035806a006c3c581ac806b001c00d878b0069006e02e86ed0d46006c33b81b700f6017434f407b8036010e092811d004a010a01bc0370a020aba02ec01b00f600cc003855f0bb6183c18881f7093900d607b8335029d006e03d8443029600d409e801a806b001c03d86a300ba0aac01982fd006a05940b4803f12d20bac1988cfb145205545324169932a2afc4568ba316f20a4c0b482e91c19052e0bf814b0dd905fe03d86a30582135422b416585fa23044a688fd102e00ec4978155852605a4706414b806604f60b2807a80bb1a8c0c185250c1e0dc402e404382e6084c021401980321742057c39507d901ee753807b1d661a8c26f86ad029a02ba084c33d1b2d03de07b84f509fe243a03dc07b032100e60de827c804717f401140079d6a001c01c886a800f138400340c1854607e2003ceb5000d01ae03583f2800f001c01c81ac815f018c2a2403981423ad401c40638ce20f5201cc73f1d4e00e2004c00915cd00e6003869e806f219c2798888806b06040e281c705cd001e663869d000d00861c9884e800f008401a80630baa356c003824b0f6900d601a803702e6083c75980210caa00e42ef8c37013d00e601b803502e6083c75980c10236027a01bceb5006e00d40578eb10d7a042478f809d007205ca084c0af021200dc35e80210a4e1a8400e827f130900de0108109006e008425286dc82133a9c06040e98a0617da01cc20f0caa1af475e813704f600447a7816302aa08c401c40c19d6a05cc010885d043e05fa01cc6551d621af409b8bd500720b6c0138399096d00de08d8416806b00dc0b9821f004217540c38285006900de753802103621aa4084402182e6083c0108eb3031600840b9821f041e08fc09e84b904790086057802100c619e412586550abe2a740b98d9f057900860748eb5004205cc759820f013d00860578eb101d2008430c813d0972195401b86bd1d7a04dc0a58f1f05fe091c06080271ece17f201bc13d00423ad443584b902e607fc01b8eb11d6a15f40c3809d0752138c1f640219d6206140128020830b02bc09e84b902963ac433b8655004e0e4c2fe83ec8297040411081b882133ad442e40e98caa02bc09e8679021205cc759820f043e03a40ff8eb5030e159401c814b050a206402b809d1a61052e0a58083056e072c0df82cc829733f425e8ad709e62d0a074c36b0f060c9419380e903361fa42fe828c821305cc75a8185021207fc01bc7b902960d5c01b41858caa3acc08081eb037606120f5c0af027a3ac40b9820f1d66040475a86550cf202fc25c802700d602a431c828d064a0a9c0f586950daa21aa146c4b908cd08860978c070022056a09ecea71d6a04f20e8cb0f09e213f456e41c98aa2164a09ec0af00161954758813d0cf63acc0c3810108260724125899307d617f41a885a50bd63b3c0a541c9815e3ac409e8eb3082605cc10781ff030e19ec00586551802027c146856500721034335879f080a0adc73081ca827b02bc0e8813d04960c9419480631e3e07242af84970b3d04f60e880af00161ee40e5814b027a0d5c5b982cd02122dac27a889e83ab17d438a41d1815e0744125849d00c507460e8886b015e002c3be866b03aa13d4278887083a321ac057800b0f4e0ff43d286c10d460adc0e587150bd60c341a8838303a21ab20a5c14b09fe088203fc07f0e2a25bc4bd84e512fd072e0e584ff09e2221a15bc2cb09fe13d44bc40af800e) (ReplayFast.packedGroup 6 0xfe2021caeb067233c2020cea700820054036801783c2043c00b80d080833a9c3998066804b1364329822f00f2092c6cf87f50186301c74285ec802b013400a817304263acc02586550016040413680410086137c1d48025011d010e00a8eb50086014a012c3eb07b20a5401285a080a7001c0354043809a010c00a404d82760052020c1010096195405e8ebd05b60f44012c0110185005602080150a3600542c68040802b014c0268053017e1e8432d80410016199c26f80150bce02642e085c7004a047454f866b08d61e7c3ce876f0eba02dc46a80ef17321dea05bc00b09be366c6cc865b0abe02dc3268e43074a0c9c34585030266397c0f48496804b0ed407883f7049a040a00ac05309be02fc02086670ad6025427e8a9f0b8215f401280a303c22b9408780d102b20ef424c8117002a0c8414f81b4804b188c0128135019e093419483251cce1682029c0bf00161e8432d8667119e12fc335879d0eba0104029865709b23adc31184690786093419481210b41014e02980bf8082017e1258c071b3e1104083404180be010426680bf1586034c2f086bd138e2ad419f80a31d8e1602069c0bf01aa19642a8805f0082133456181370016199c0698ea903c217fc06e8a9f1cda0b640ac80950b16097403880ff0ede048c30f85db0152073a069c0dd014502fe02f80410b9202fa020c05f0082013635485e109be0d62020c18700be01040f0813d09be013404d86ad03421b440b886a303dd013602f84df01aa07840058667012a13f454f810f15ca1d7c755849907420ef423b823f1ce201343ef829f0da2171c3b680d30a0639ac348418780be01040c1c4df00f204e603186d081ab0ce419e88d2808302fc02f81390082051a047c0af011d01062f384df076a010476880d48273199c04a85011559010602082c707ed040e1638242817f02fc02f818b028d02fe051821b041a03c40ca408980f2018c1ea872719b1017e333805f01123aa405f866881bb179c06a8ebc817f017c00e808980be02fc06e85190111037656180a2817f017c0cb8519014608340cc407f8d6e123c22984c701ba147c0e0835b002239b202fc1030ade04e402f86670206233c3d084bf001604f4335879d0eba39ac0d485c71d92142c1a883a50ebd017e3338103119e1e8425f813d001615ac03f85e70272026c2b78653021e1c3c0d1805f03b2257476680bf009a0c0209cc1030cce233c27d8aac80ff199c335879f0ede04e4033807f11aa368c3bd407f8bb6043c572875f077a0eac3258477047e01fc01d41038306040c005819b02d1060e0cb8103820634fc0c341758cf205d2081c10300cd03be33385c70cd62a7c27e80950f3e23542a980ef1a8e1e641848182816f0d443968ecf0a0617ac30b80b71e9d026604c83b9029106c676883288113022419d824080a7014c7538667012a13e4467419d9de6264a077c5ef01dd011e19c8a94803b30f400e810b03b2077c023419b827a064c335879f0ede0ce40cd826e81e71ddc3d980f283372e643ef4165867205920a3c339028d04a609486a30bce137c356854503ca148c0d982750865065e19c8240832b001c05a4193867208ca0c3c07915ca13643af83bd0756192c23b82d10882091c0fe828303ce0d240c341038bce0ed403c84d90be208f405881030c960f0c22082470506113421a419180f203420c5c3b51985061e26c810f088d025e04b8a2282fb08d40ce809e8123176421981cf0122016a0a8c15102f205f20bfccd3156505e60bc80ff033d05f640c8721054a009a0a8c10b1a8501fe2ed807f0dd60b141cd82d2804b00945e84035866605440bf803502fa135408a86f482ff0ccc19c817e830b097c3814183906a13fc4e84181854608620bfc82509ea26720b2c9d1097a27820a8c29909f613bc421414f866634920a5c33919fd04c61238ebc814705cc036403f814612d201ac33d026200d409886670a0200fa098c3390cce001c17d850c824b1544204840b04b21c12083c24b185503ce57984950b21035e03c84df05a903367138e1f1b9a064c40140bd800e2b0a058c47502a102b61ef8640802b136400a400d89aa0032051c131091d027e04f84a2812b14f45d6407f832a1a6420a405180a216cc45f4051917216e44c640138026035c022c01310fa004c05e8173008a01442e0856e80a302f4009804502e6052c2b78ad903c2028a022cad9127a092c14380db05fd004e009804500a2041c13040518776004e03f8045017a1a5c00985e515f6065c02880d5180e0d4a009c07f0d2e02f400986510162049403c801d01860a2c05682fe80ff02f4022807f12a6025406680f300a503364a985e500f23a6410a864b029e23ec133846f0199053e3258665029d03ce022807f0bca02f40f084df016201e422f40b182e604e204acb55176a192c14880cd180e05e4776837f04a101fe03f817302d101fe03f83ad077e12e40228173017a078404a80b10239025603c8563088a0a1a03fc04503c2137c605804502e602544a9817f017a004c058813d0cd61e7c3d2879d0f021b04735807e8163172409c409582fe254c05e80450d6202c41df81730026078426f80f306a605942818181027a19ac3ce8e6b0129060626f81e11d7a39b428e807520c105fe44289c70089055619c89cc80ff070c0aa807e82d3)))) (q (q (ReplayFast.packedGroup 6 0x15c021800d0aaa002c333824f00ce25c43688489023a035428186a3147a171a02cc339199d015e00c805709be01e425287f5007e0be416a40578032137c03c805900ae07842b18dad04cd015e00b801900b2015c05280b480b3015c00c8017001a14a402c819109fa359202cc017001a052a02bc0790032137c00b800d063214442758cc3076a01646b280570a8212f423584c3012607841fc8e2902ba140c2fa875a80b30ed401dc4ff1ac9005e02f80590032005c2658ea9175213c413c401780be016400c84e100d2005c01d4069803201a426f897108b20edc057405f80b201a400c808509c201fc02f408580d2006402c84e1049e017e02f8c4a80d3006402c800d09c214fa02cc05907b6006202cc01900d2138404281ed00b1021603480a5003101a600c83db003201a4042807900ae137c09c408580320644034c019001a1384034889a80b31a7c4b8805880d313d45b4405988b2178c1db832a8033003402580690aaa011400c805900e205a200cc04b00d21cfc46780430cae01a4025873f119e00342aa80450f4212fc005865b0cd61e94360801900ce055c04a4045899e01fc17b804480ff0edc4b885e30ca204dc26780f905ee0912034c04b0e7e0034034853e80e319444b883b711220d9c07186750c96191c1a984710a2d01a646786ed09ee106c13c406789b20eec2f183c10be225c47f781030411014e27b8d648097012c02681cd00cd0136025800d13d1012e02581cd19cd012e39f800d15dd010e19c8a5e80330cf4458400d80323ad439f800d008604540d640439d66006639f8019009a003402189f10d46122427a88368087013400c86a3091201a200cc04d0e7e0064006805311b2286403f89c7142e010c507804b004e025468b84df01a2043c57283ff00e20f9c2848116809723644e382bf0ad61c2c117804b12c101fe39f800d00a620dc27a89f080a7013439f8019001a01a4029807e807700ec13c407f80ea09e42788cdc80a7014c13c8027007713f404a402789be07842f3809b0e1e026411681490866068407f86d1004e0f8c20781c70ace00ec15d853480a734fc02940759a7e005a034c00d00321cfc5fe84f519b9017e2808094809b003439f804d1659014e04a84f319b9013639f8019119e003402680190e7e233c02984f91a7e0252029c73f0032003446784fb17f9013627b82788097080c17e8e24808f06c40a28672808716d432f85f5024a1e44316826903090066023804b00322bfc2094019808e138400c800d0ad6015c1ed84a5008601340c184ff168901360218019008e15ac02b83db001a129427084f116de330c1d08bc1035a01345bc40438032011c2b5805707b61294270800d16722cac59a8e150086017c3ef40438eda1dbc735878f0085012e02380190ad6015c02585ff0d46137c044404b8ad60064023805709c200341ed8053094a012c6614053894a001c59c8b2b166a274c54c84810aa2169c181805300bf0e84661404b8742012a02bc4df00f200fc003825b00be041c0ce8cc31cca0ee406b848b02f9014e2368ee4809713c40348bc116de2aac02584e4808f1cfc02340438bea010a025cf93024d011e00c800d16f5010e08c8a4e8083015c17f403f8266184200cc03f012600fc00c801d80f20074089804101e1007626a86e5048611dc23a83bd088200741914019807e010c04984d5075e04c402380790031011e26a83af0262014a021c03f001a138401b8043002d010610685fa803b091c0f3801c807f00fc26c831e807f136c006841c803b091c29c4019876a006200ac04b0469003600680150ad6007475e8025800e0b8200ec56b002a00340128147003a003426681e105b239b403a80f50175007600e8667119e15ac00a800d004a195c00ec00d07b600742b58015001a00940cb401d803a0032012c51908e6131c7548653026e002c01f80a303f601fc33b809e801b003419e80251d6a001c07b4025801a0284020400d801a009454f8339067a13c4466401989be08241f786830c6e0e543568545086200646594025801a009404286a30912051a012c339004a01e40068041002a002c04284df094a011c0b283170cc21544047876f024e0e8423f820912b21a0c0f183a2811f17d43c780f30e2a256a023c01509be0ce4005856b008e1e7c3d2879d0ede1b04735808f013a032c27f87510ef60e8410486830c6e151407e80e91041027626f85d904120e843ef84f113d5023e19c81551b1625640ea88a8810b0034033cd6306722aca012c33900f21fd4172810703fe092c00680150016009475c849d019617040c982231a8e037c32d895a804b0054125810703fe0034020800b004a014e03c87f509be17e42c140258326011c3cf879d0ede39ac2b8854f0b3e17ac4c580ed0cd90036020801500a6003426c82b5076a3252006c01500a6010400586670ad6003411787a109b217c41da83f71f92053406684bf119e3514356400d802a014c020800b0ad613642f883b500f20ebc0588eb70226091c2348025027a019c17f809d050607fc0f981d7086a1a0c0fc800d0312154c3a8876d105a0d2c35f406781660212012c025020d014e69f80408087043c26a81e1084203441d782430c9601cc24c81a5023e06341528588808301040218eb500a5010e0208042809b1f7c3b68e6b05c6) (q (ReplayFast.packedGroup 6 0x10a4024805300cd00a6017864f0caa18a403882d70ca2194c3e88029040e1b34591836509ee029a001c00100423bf402c824904ae005c00885870ca219546c68d71195e0fc421d85eb0742380c0018cf3005e00a436186c51e2e0d5473e8d7f00aa00b4694815300961dc4105402180222f8a00bc011000234f2008c0170002008469a86251a82166c008402d8b962292008c3f50ca60042011c0010ca2194c32a82490516380c03082b1083e0232010c587000219443298655005a3bf401186270c5636442cd8d6707e20084124828b1c060ac405586c30d8a3c5c7cb8e7d1aee0e3c02a806102de3062010c021009e0192010c27700023bf4328864f0d0a1954674802f0cde35dc02a8c19059e0ae40288020804700b42c382770caa02ac02980230d9500b65eb862b002d00a61358262804f11ec117401f89e2009a008c4df0085000602c8653000201e40088043017202cc26f82d500c60382008c01109be0cfc24580790d020bfc22481dd13de25b200bc64f0caa0132008c6530085000602c8be50ca600042ff8042800300b400b864f0caa0024008803f00020b9432186850c8a007c03e804d0bea369430f8709025a1154014804110b20d8c569401f801a002432786550a86021c4aa801f0bea23da00bc64f0caa004401f80010b4e0132008c64f0caa004400b802d8ca2193c32a8024802f190c32980390002005c34282810b7e124c2d4802d1b4a187c22a84511b1a10dc6b88d7f071601743a283cd07a6109461182c3031d017618e8d70805b000432980390c9e195402985f500f900063408655000201ec02e83fb02c200b442c407b800201ec06d864500b20fec03f816106c500060008fdb00f201ea016c455005901fe2538ec2803b0074010407b80fe3bd417c84cf00f63b0a03fcebd0002319c267807f0012094a03fc07b1d960fea03dced716c900e601c807b09e20214003807e8113001c013400d8662022419e800c81130224753808a81130cdc00480890e7e26a2045c4e10085022612b801c810f007447840858cce009a03bc043001200d408d866700d2199c277806c804b009403b8a06810700242c2404b84d6012a040c009029d01fe004810880fb00241c3407b8012357a03bc009150101c60298a1680db0024230406b89b6010a034c009056500c603c801a805700ac0188dc480cf020404389c280bf0024286405d9d4a006a02cc64f0caa006a006c0090019015e086860118d1004e072801280a7199c026c0090711012e0648719005e1232024c0c5160a022a023cc5518a61a1a022c00918ae001c084404380860024196812a80871b740bf403f801201f401f8007128d00fe004805c8077002402440298c3205ac14040278012315a012c0091add008e1b085bc804325140108201197e2582010c9410402263a00fc5f50cc639ac1cf8a4f062a072200ec009052d006e004831a8033002401a4017801200ca008c00900f9003653284ef14de13c427a8a4900ee2132005c4d30de9002600b800900160034324867b0cee3acc35e8ebd049a2f5403d83e10dc100360058009002e00342ab82df02e5003600480170caa002c6bd8ebd04da0092005c0090042005a004c017000e002400586fb003600343d88d05002219ec33e8f771d0e2d0437440118012003400b800b1a0a32dc0bd8eb2801b005c0068eb51d660454041400b802e00e40138017000e00643d882fd1d6a007433e8ea502e6007c00881670046002c061401f8cf60ca419281431e3e3b7c0b1401d804e006400480170caa0cbc03d83930bfa33ac3d680110aae19541268cb70d5e007c0bd80ad07e1006600b8039002e009c080800902220fac08a8eb5000e0064136873f005200741948325028a05041ec85390b4a030411c401d802e001c01381150e7e00a400481730022007401f857d05a90076003811509be00a200cc017004e045475a8007001a0bf400e803b00320ca201dc025002d00e639f801a8013005c75a80170012010c003803b00d500660a182648013005c00c873f008600e410b822b00121a7a021c01700321ec401d824f10d500ee0138115002d00e60b9801680530034014833d191900a606c8932804f3acc00b4019802e0064003800d1d66045400e833d002e3acc08a800d0421007624f88108033005c0038eb3008e05ca00bc01d09be005c00684e1003200e401385e50eea1fdc2ab8215077e14ec1ce812f01ce0c9c0ad8ee301d5009e00c801d09c2005c00680390052006400e84e1007602540068039077613f4013403b80320074270800d0072005c1db80288073155429f401d80321cfc46784ef003900a62f282290535009e54f8278803b01645d4401980320f6c0254019802e006410e801d1122004a00ec0170096138400c816d039a0f3c0c1869e8033003402684e1003a009c00c802909fa14a2014c00d09c2009c27e8af4803b003402684e1003a024c014401d809a005c344801c804f35945924019802e003439f801919860ed40948027042200ec2a040198e7e003401c8d3f0032014c006873f0072006469f80c68073003401c401993ea2e0a00bc00d002e010c00c80450aa9006600c83db0087006402189c7002e01b4021800d002e015c03885548087005c02b800d0aaa010c29e805f0836108a02fc01700da010e00c84df002e) (ReplayFast.packedGroup 4 0x39c068810b008a0054116844103c2069c04d85e70c2e08b4219800f1d26172c3644003803201dc3338075008a000c00ac4fd0021000e333800903c2137c01980030ad600542ec801b0c2e025c03c801d02ba039c07a84ad015206ac3ca8091023e0fba001c01900ee0014333801b09be000a002c0091d6a00d2001c009000a07840bc81a5033e05640af81770e2e01cc037803d031a02a40a8805b00050016002810f003d00862788004803b078403c80fb07f1005e01d80070049000600081748017136c00b800b00ed005e69f86ed0017002c08a818b003500560038077006a06bc02b40118cce017c0038080800b0014270806b000b0034004800500da001c472400580da001c006892e8007078426685468003000432786550061000600180010d4d000e02c800105120004328864f0d0a195400180050b5e1d2c0088cf305920072008c0010ca21a1432a81f1004d0016000828b001207c412a800380222f8c0008efd00060ac402c80170022363400a8da50b3635c41f882570b0e141c36186c51e2e3e5c73e84071afe0e1400280550046308a00ac25705ae18a4178872f1f6e141a001c0590492095c00b80110ca21a0432786530d0a195401080030b3636346d282d7087e18a40148cf31c06163c00a802b1ac2308c21a80470fa2))) (q (ReplayFast.packedGroup 2 0x2464000c009006600043338017000a1734008850100060ccc0414003801200cc0008667002e004c2eb800304560412001c6670012000400b80330bae006c2e68267002203fc1b684f900d10006001800900ee00cc01a84df00021a8c0078181021a1262007c009000600d403b866703c2137c00d8079060e) (q (ReplayFast.packedGroup 1 0xa002c00309fe303a001c00d0006001c00284ff001d000e00884ff0005004e00680028003000401b40118002205a007c00113a5001600088368007) (ReplayFast.packedGroup 0 0x1cfc000800300123ad409f40038042022400940018002002c00480051842)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39756 : (runProg 6 (evenMask 217) (s39756,get4 s39756 0) p39756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h87 h89 h94 h96 h100 h104 h109 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s39756 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z5403,Z875,Z875⟩,⟨Z1885,Z6052,Z1885,Z1885⟩,⟨Z2849,(R (R Z7285 u104 104) u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5030 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1008,Z5502,Z1008,Z1008⟩,⟨(R u46 Z2149 46),Z6234,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z469 76),Z5138,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5753 u109 109),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6420,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3449⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5277 u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5840,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2610 u116 116),(R Z6668 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4932,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z5424,Z905,Z905⟩,⟨Z1925,Z6092,Z1925,Z1925⟩,⟨(R Z2877 u87 87),Z7485,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R Z296 u69 69),Z5048,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1056,(R Z5559 u109 109),Z1056,Z1056⟩,⟨Z2219,Z6280,Z2219,Z2219⟩,(R u126 Z3292 126)⟩,⟨⟨Z493,Z5162,Z493,Z493⟩,⟨Z1384,Z5774,Z1384,Z1384⟩,⟨Z2434,(R Z6476 u104 104),Z2434,Z2434⟩,Z3522⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5321,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6704 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4957,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z5466,Z941,Z941⟩,⟨(R u7 Z1990 7),Z6136,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),(R (R Z7789 u104 104) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),Z5071,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5585,Z1103,Z1103⟩,⟨Z2254,(R Z6330 u104 104),Z2254,Z2254⟩,Z3335⟩,⟨⟨(R u76 Z573 76),Z5181,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1461,(R Z5794 u109 109),Z1461,Z1461⟩,⟨Z2472,Z6530,Z2472,Z2472⟩,Z3633⟩,⟨⟨(R u71 Z740 71),Z5370,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z5980,Z1755,Z1755⟩,⟨Z2735,Z6988,Z2735,Z2735⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5006,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5484 u109 109),Z976,Z976⟩,⟨(R Z2053 u36 36),Z6180,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z389 1),Z5092,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5729 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2287 76),Z6374,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3386⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨Z1568,(R Z5818 u109 109),Z1568,Z1568⟩,⟨(R u121 Z2547 121),(R Z6622 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨(R u76 Z797 76),Z5387,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1805,Z6020,Z1805,Z1805⟩,⟨(R u126 Z2813 126),(R Z7183 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4910,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,Z5407,Z885,Z885⟩,⟨Z1895,Z6066,Z1895,Z1895⟩,⟨Z2856,(R Z7292 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z268,(R Z5034 u109 109),Z268,Z268⟩,⟨(R (R Z1021 u92 92) u116 116),Z5506,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2183 u110 110),Z6244,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3211⟩,⟨⟨Z476,Z5143,Z476,Z476⟩,⟨(R u28 Z1290 28),Z5759,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2404,(R Z6432 u104 104),Z2404,Z2404⟩,Z3472⟩,⟨⟨Z653,(R Z5290 u109 109),Z653,Z653⟩,⟨(R u1 Z1666 1),Z5848,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6678 u104 104),Z2619,Z2619⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4942,Z35,Z35⟩,⟨Z909,Z5429,Z909,Z909⟩,⟨Z1937,Z6104,Z1937,Z1937⟩,⟨Z2888,(R Z7586 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z309 7),Z5052,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5563 u109 109),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2226,Z6292,Z2226,Z2226⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z518 u12 12),(R Z5166 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5780,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2446,(R Z6486 u116 116),Z2446,Z2446⟩,Z3530⟩,⟨⟨(R u7 Z707 7),Z5325,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),Z5956,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2668,Z6761,Z2668,Z2668⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4962,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z947,Z5471,Z947,Z947⟩,⟨(R u7 Z1996 7),(R Z6150 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),(R Z7823 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),Z5078,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5711,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2273 100),Z6340,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3355⟩,⟨⟨(R u76 Z579 76),Z5186,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1487,Z5798,Z1487,Z1487⟩,⟨(R Z2503 u110 110),Z6580,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3647⟩,⟨⟨(R u71 Z748 71),Z5375,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z5994,Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7025 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4278⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5011,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z981 28),Z5488,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z418 65),Z5096,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1193 32),Z5733,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u46 Z2304 46),(R Z6382 u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3413⟩,⟨⟨Z609,Z5220,Z609,Z609⟩,⟨Z1591,(R Z5826 u109 109),Z1591,Z1591⟩,⟨Z2556,(R Z6636 u104 104),Z2556,Z2556⟩,Z3757⟩,⟨⟨Z811,(R Z5391 u109 109),Z811,Z811⟩,⟨(R u100 Z1853 100),Z6028,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2821,(R Z7233 u104 104),Z2821,Z2821⟩,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4915,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,Z5412,Z894,Z894⟩,⟨Z1903,Z6074,Z1903,Z1903⟩,⟨Z2863,(R Z7381 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z288,Z5038,Z288,Z288⟩,⟨Z1027,Z5537,Z1027,Z1027⟩,⟨(R Z2188 u110 110),Z6260,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z480 76),Z5150,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5765 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2413,(R Z6444 u116 116),Z2413,Z2413⟩,Z3493⟩,⟨⟨Z663,Z5307,Z663,Z663⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z6686 u104 104),Z2634,Z2634⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z913,(R Z5456 u109 109),Z913,Z913⟩,⟨(R (R Z1972 u104 104) u110 110),Z6114,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7713 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z5057,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z5573,Z1076,Z1076⟩,⟨(R Z2238 u123 123),Z6302,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3319⟩,⟨⟨(R u76 Z523 76),(R Z5171 u109 109),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5784,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2451 u109 109),Z6508,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3591⟩,⟨⟨(R u7 Z719 7),Z5333,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z5964,Z1744,Z1744⟩,⟨Z2675,Z6866,Z2675,Z2675⟩,Z3881⟩⟩,⟨⟨⟨Z87,Z4968,Z87,Z87⟩,⟨(R Z966 u87 87),Z5476,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u71 Z2019 71),Z6160,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7833 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z5082,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5716,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2278 76),Z6350,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3373⟩,⟨⟨(R u76 Z587 76),Z5190,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,Z5806,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6592,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨Z758,Z5379,Z758,Z758⟩,⟨(R Z1788 u36 36),Z6004,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2770,(R Z7048 u104 104),Z2770,Z2770⟩,Z4313⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5016,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z986,Z5493,Z986,Z986⟩,⟨(R u57 Z2095 57),Z6212,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3120 u92 92) u123 123)⟩,⟨⟨(R u65 Z431 65),Z5100,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1205,Z5738,Z1205,Z1205⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6392,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3425⟩,⟨⟨Z621,(R Z5227 u109 109),Z621,Z621⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5831 u109 109),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6646 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R Z5395 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6036,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2828,(R Z7246 u116 116),Z2828,Z2828⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4921,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,Z5417,Z901,Z901⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z6082 u104 104),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R Z2873 u87 87),(R Z7472 u116 116),(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z292,Z5044,Z292,Z292⟩,⟨Z1046,Z5549,Z1046,Z1046⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,(R Z3259 u123 123)⟩,⟨⟨Z484,Z5155,Z484,Z484⟩,⟨(R u28 Z1349 28),Z5769,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2425,Z6464,Z2425,Z2425⟩,Z3505⟩,⟨⟨Z683,Z5316,Z683,Z683⟩,⟨(R u65 Z1701 65),Z5863,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z6694 u116 116),Z2655,Z2655⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4951,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,Z5460,Z917,Z917⟩,⟨(R u7 Z1981 7),Z6122,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7724 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z5067,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,Z5581,Z1088,Z1088⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,Z3323⟩,⟨⟨Z531,Z5175,Z531,Z531⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5788,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u46 Z2456 46),Z6518,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3616⟩,⟨⟨(R u7 Z725 7),Z5366,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),Z5972,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2684,(R Z6915 u116 116),Z2684,Z2684⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),Z5480,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2024 u104 104),Z6172,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3020 57),(R Z7843 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),Z5086,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5725 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6360,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3380⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5198,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u32 Z1558 32),Z5814,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 Z2538 121),(R Z6610 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨(R u76 Z785 76),Z5383,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1794 100),(R Z6012 u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2806 126),Z7124,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z5021 u109 109),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u28 Z990 28),Z5497,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u121 Z2123 121),Z6224,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z460,Z5110,Z460,Z460⟩,⟨Z1227,Z5745,Z1227,Z1227⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6400,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3441⟩,⟨⟨Z631,(R Z5269 u109 109),Z631,Z631⟩,⟨(R Z1605 u87 87),(R Z5835 u109 109),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2596,(R Z6656 u104 104),Z2596,Z2596⟩,Z3787⟩,⟨⟨(R u65 Z853 65),Z5399,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6044,Z1871,Z1871⟩,⟨Z2837,(R Z7276 u116 116),Z2837,Z2837⟩,(R Z4642 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4904,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,Z5404,Z877,Z877⟩,⟨Z1888,Z6054,Z1888,Z1888⟩,⟨Z2850,Z7287,Z2850,Z2850⟩⟩,⟨⟨Z247,(R Z5031 u109 109),Z247,Z247⟩,⟨(R Z1017 u92 92),Z5503,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2166,Z6236,Z2166,Z2166⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z470 76),(R Z5140 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1242 57),Z5754,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,Z6424,Z2401,Z2401⟩,Z3469⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5278,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5841,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2611,Z6672,Z2611,Z2611⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4934,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z5426,Z906,Z906⟩,⟨(R u46 Z1926 46),(R Z6094 u116 116),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2878,(R Z7510 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z297 u69 69),Z5049,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1058,(R Z5560 u109 109),Z1058,Z1058⟩,⟨Z2220,Z6284,Z2220,Z2220⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z514 u12 12),Z5163,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5776,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2435,Z6478,Z2435,Z2435⟩,Z3525⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5322,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1729,Z5869,Z1729,Z1729⟩,⟨(R (R Z2664 u116 116) u123 123),Z6708,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4958 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,Z5467,Z942,Z942⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z7792 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5072,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z5586,Z1105,Z1105⟩,⟨Z2269,(R Z6332 u104 104),Z2269,Z2269⟩,Z3351⟩,⟨⟨(R u76 Z574 76),Z5183,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5795 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2487,Z6532,Z2487,Z2487⟩,Z3642⟩,⟨⟨(R u71 Z742 71),Z5371,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5982,Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6990 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4150⟩⟩,⟨⟨⟨Z141,Z5007,Z141,Z141⟩,⟨(R u28 Z978 28),(R Z5485 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2054,Z6184,Z2054,Z2054⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z392 1),Z5093,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5730 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6376,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3388⟩,⟨⟨Z602,Z5207,Z602,Z602⟩,⟨Z1569,(R Z5819 u109 109),Z1569,Z1569⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩,⟨⟨Z799,Z5388,Z799,Z799⟩,⟨Z1817,(R Z6022 u116 116),Z1817,Z1817⟩,⟨(R u126 Z2815 126),(R Z7186 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4911,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z5408,Z887,Z887⟩,⟨Z1897,Z6068,Z1897,Z1897⟩,⟨Z2857,(R Z7305 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z269,(R Z5035 u109 109),Z269,Z269⟩,⟨(R (R Z1022 u92 92) u116 116),Z5507,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2185 u110 110),Z6246,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3231⟩,⟨⟨(R u76 Z477 76),Z5146,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1302 28),(R Z5761 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2407,Z6434,Z2407,Z2407⟩,Z3473⟩,⟨⟨Z654,Z5296,Z654,Z654⟩,⟨(R u1 Z1672 1),Z5850,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z6680 u104 104),Z2620,Z2620⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4944 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z5430,Z910,Z910⟩,⟨(R u46 Z1939 46),Z6108,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2897,Z7627,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z315 7),Z5053,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5564 u109 109),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,(R Z3315 u96 96)⟩,⟨⟨Z519,(R Z5168 u109 109),Z519,Z519⟩,⟨(R (R Z1393 u89 89) u123 123),Z5781,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R Z2448 u109 109),(R Z6488 u116 116),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3534⟩,⟨⟨(R u7 Z710 7),Z5326,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),Z5958,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2670,Z6807,Z2670,Z2670⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4963,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z952,Z5472,Z952,Z952⟩,⟨(R u7 Z1997 7),(R Z6152 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R (R Z7825 u104 104) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z5079,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z5712,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2274,(R Z6342 u116 116),Z2274,Z2274⟩,Z3357⟩,⟨⟨(R u76 Z581 76),Z5187,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5799,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6582 u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3649⟩,⟨⟨(R u71 Z749 71),Z5376,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨Z2761,Z7031,Z2761,Z2761⟩,Z4286⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5013 u109 109),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z982,Z5490,Z982,Z982⟩,⟨(R u57 Z2086 57),Z6200,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z5097,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,Z5735,Z1195,Z1195⟩,⟨Z2310,(R Z6384 u104 104),Z2310,Z2310⟩,Z3417⟩,⟨⟨Z615,Z5221,Z615,Z615⟩,⟨Z1592,(R Z5828 u109 109),Z1592,Z1592⟩,⟨Z2560,Z6638,Z2560,Z2560⟩,Z3763⟩,⟨⟨(R u1 Z814 1),(R Z5392 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1859 100),Z6030,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2825,(R Z7236 u116 116),Z2825,Z2825⟩,(R Z4590 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4916,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,Z5413,Z895,Z895⟩,⟨(R Z1918 u109 109),Z6076,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2865,(R Z7388 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z289,Z5039,Z289,Z289⟩,⟨Z1032,Z5538,Z1032,Z1032⟩,⟨Z2189,Z6262,Z2189,Z2189⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u76 Z481 76),Z5151,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,(R Z5766 u109 109),Z1341,Z1341⟩,⟨Z2415,Z6448,Z2415,Z2415⟩,Z3498⟩,⟨⟨(R u46 Z667 46),Z5309,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1695 65),Z5859,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R Z6688 u104 104),Z2635,Z2635⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4948,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z914,Z5457,Z914,Z914⟩,⟨(R (R Z1974 u104 104) u110 110),Z6116,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2926 u116 116),Z7714,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z5064,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z5577,Z1077,Z1077⟩,⟨(R Z2239 u123 123),Z6304,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3320⟩,⟨⟨(R u76 Z525 76),Z5172,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5785,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2452,Z6512,Z2452,Z2452⟩,Z3596⟩,⟨⟨(R u7 Z720 7),Z5336,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z5966,Z1746,Z1746⟩,⟨Z2677,Z6878,Z2677,Z2677⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u87 87),Z5477,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u71 Z2021 71),(R Z6162 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7835 u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z5083,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5717 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2279 100),Z6352,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3375⟩,⟨⟨(R u76 Z590 76),Z5191,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u32 Z1554 32),Z5809,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2512 57),(R Z6596 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3666⟩,⟨⟨(R u32 Z768 32),Z5380,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1790 u36 36),Z6006,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2771,(R Z7051 u116 116),Z2771,Z2771⟩,Z4330⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5018,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z987 28),Z5494,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2112 121),(R Z6214 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3121 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z436 u89 89),Z5101,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1220,Z5740,Z1220,Z1220⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6394 u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3427⟩,⟨⟨Z623,Z5231,Z623,Z623⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5832 u109 109),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6648 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u65 Z843 65),(R Z5396 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6038,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2829,(R Z7260 u104 104),Z2829,Z2829⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z5420,Z902,Z902⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z6084 u104 104),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R Z2874 u87 87),(R Z7477 u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z293,Z5045,Z293,Z293⟩,⟨Z1047,(R Z5551 u109 109),Z1047,Z1047⟩,⟨Z2207,(R Z6274 u104 104),Z2207,Z2207⟩,(R Z3260 u123 123)⟩,⟨⟨Z485,(R Z5157 u109 109),Z485,Z485⟩,⟨Z1352,Z5771,Z1352,Z1352⟩,⟨Z2427,Z6468,Z2427,Z2427⟩,Z3517⟩,⟨⟨Z689,Z5317,Z689,Z689⟩,⟨(R u65 Z1703 65),Z5865,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6696 u116 116),Z2658,Z2658⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4952,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z919,Z5462,Z919,Z919⟩,⟨(R u7 Z1984 7),Z6124,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7727,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5068,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5582,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2243,Z6322,Z2243,Z2243⟩,Z3324⟩,⟨⟨Z535,Z5176,Z535,Z535⟩,⟨(R u28 Z1409 28),(R Z5789 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2459,Z6524,Z2459,Z2459⟩,Z3619⟩,⟨⟨(R u71 Z733 71),Z5367,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z5974,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2689 u36 36),(R Z6944 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z4062⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4976,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5481 u109 109),Z973,Z973⟩,⟨Z2044,Z6174,Z2044,Z2044⟩,⟨(R u57 Z3021 57),(R (R Z7844 u104 104) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),Z5087,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5726 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2284 76),Z6366,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3382⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5199,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u32 Z1560 32),Z5815,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2541 121),(R Z6612 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨Z788,Z5384,Z788,Z788⟩,⟨(R u100 Z1796 100),Z6014,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2807 126),(R Z7156 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4393⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5022,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z997,Z5499,Z997,Z997⟩,⟨(R u121 Z2125 121),(R Z6226 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R Z461 u12 12),Z5111,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5746,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6404,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3443⟩,⟨⟨Z637,Z5272,Z637,Z637⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5836 u109 109),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2605,Z6660,Z2605,Z2605⟩,Z3789⟩,⟨⟨(R u65 Z856 65),Z5400,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6046,Z1876,Z1876⟩,⟨Z2839,(R Z7278 u104 104),Z2839,Z2839⟩,(R Z4646 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4905,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,Z5405,Z879,Z879⟩,⟨Z1893,Z6056,Z1893,Z1893⟩,⟨Z2852,(R Z7288 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z259,(R Z5032 u109 109),Z259,Z259⟩,⟨(R (R Z1018 u92 92) u116 116),Z5504,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2171,Z6238,Z2171,Z2171⟩,(R u126 Z3204 126)⟩,⟨⟨Z472,Z5141,Z472,Z472⟩,⟨(R u57 Z1248 57),Z5755,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,Z6428,Z2402,Z2402⟩,Z3470⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5284,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1659,Z5844,Z1659,Z1659⟩,⟨(R Z2612 u116 116),(R Z6674 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4937,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z5427,Z907,Z907⟩,⟨Z1928,Z6098,Z1928,Z1928⟩,⟨Z2884,(R Z7520 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R Z298 u69 69),Z5050,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1067,(R Z5561 u109 109),Z1067,Z1067⟩,⟨Z2222,(R Z6286 u116 116),Z2222,Z2222⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z515 u12 12),Z5164,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5777,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2437,Z6480,Z2437,Z2437⟩,Z3527⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5323,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1734 u36 36),Z5870,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2665 u123 123),(R Z6710 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4959,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5469,Z943,Z943⟩,⟨(R u7 Z1993 7),Z6144,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z7814,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5073,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R Z5709 u109 109),Z1108,Z1108⟩,⟨(R u100 Z2270 100),Z6334,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3352⟩,⟨⟨(R u76 Z576 76),Z5184,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5796,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6572,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3644⟩,⟨⟨(R u71 Z745 71),Z5373,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5984,Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7014 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5009,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z979 28),(R Z5486 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2055 u36 36),Z6186,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z398 1),(R Z5094 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5731 u109 109),Z1182,Z1182⟩,⟨(R u46 Z2297 46),Z6378,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3390⟩,⟨⟨Z605,Z5212,Z605,Z605⟩,⟨Z1571,(R Z5821 u109 109),Z1571,Z1571⟩,⟨(R u121 Z2550 121),Z6632,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3754⟩,⟨⟨(R u76 Z802 76),Z5389,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1846 100),(R Z6024 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2816 126),(R Z7197 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4913 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z891,Z5409,Z891,Z891⟩,⟨Z1898,Z6070,Z1898,Z1898⟩,⟨Z2859,Z7332,Z2859,Z2859⟩⟩,⟨⟨Z270,Z5036,Z270,Z270⟩,⟨Z1023,Z5508,Z1023,Z1023⟩,⟨Z2186,Z6248,Z2186,Z2186⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z478 76),Z5148,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z5762 u109 109),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2408,Z6436,Z2408,Z2408⟩,Z3488⟩,⟨⟨(R u46 Z656 46),Z5300,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1689 65),Z5852,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R Z6682 u104 104) u116 116),Z2623,Z2623⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4945,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z911,Z5454,Z911,Z911⟩,⟨Z1957,Z6110,Z1957,Z1957⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7641 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z5054,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1074 u69 69),(R Z5565 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2233,Z6296,Z2233,Z2233⟩,Z3317⟩,⟨⟨(R u76 Z520 76),(R Z5169 u109 109),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5782,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2449 u109 109),Z6492,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3545⟩,⟨⟨(R u7 Z713 7),Z5330,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),Z5960,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2671,(R Z6816 u116 116),Z2671,Z2671⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4964,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z5473 u109 109),Z958,Z958⟩,⟨(R u71 Z2016 71),Z6154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),(R Z7828 u116 116),(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5080 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),Z5714,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2275 76),(R Z6344 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3359⟩,⟨⟨(R u76 Z583 76),Z5188,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5800,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6584 u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3651⟩,⟨⟨(R u71 Z751 71),Z5377,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,Z5998,Z1779,Z1779⟩,⟨Z2766,(R Z7032 u116 116),Z2766,Z2766⟩,Z4298⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5014,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z984 28),Z5491,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u57 Z2089 57),Z6204,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3118 u116 116) u123 123)⟩,⟨⟨(R u65 Z424 65),Z5098,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1197 32),Z5736,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2321 u61 61),Z6386,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3422⟩,⟨⟨Z618,Z5224,Z618,Z618⟩,⟨Z1595,(R Z5829 u109 109),Z1595,Z1595⟩,⟨Z2576,Z6640,Z2576,Z2576⟩,Z3775⟩,⟨⟨(R u1 Z817 1),(R Z5393 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6032,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2826,(R Z7243 u104 104),Z2826,Z2826⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4918,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z5414,Z897,Z897⟩,⟨(R (R Z1919 u69 69) u109 109),Z6078,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2868,Z7392,Z2868,Z2868⟩⟩,⟨⟨Z290,Z5040,Z290,Z290⟩,⟨Z1038,Z5541,Z1038,Z1038⟩,⟨Z2194,Z6264,Z2194,Z2194⟩,Z3257⟩,⟨⟨(R u76 Z482 76),Z5152,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1346 28),(R Z5767 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2418,Z6452,Z2418,Z2418⟩,Z3501⟩,⟨⟨Z679,Z5310,Z679,Z679⟩,⟨(R u65 Z1698 65),Z5860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,Z6690,Z2651,Z2651⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4949,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,Z5458,Z915,Z915⟩,⟨(R (R Z1976 u104 104) u110 110),Z6118,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7718 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5065 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5578,Z1079,Z1079⟩,⟨(R Z2240 u123 123),Z6308,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3321⟩,⟨⟨(R u76 Z526 76),Z5173,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1403 28),Z5786,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2453 u109 109),(R Z6514 u104 104),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3610⟩,⟨⟨(R u7 Z722 7),Z5363,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),Z5968,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2679,Z6880,Z2679,Z2679⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4971 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u87 87),Z5478,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),(R Z6164 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7838 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z5084,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5723,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2281 76),Z6354,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3376⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5192,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u32 Z1555 32),Z5810,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨(R u32 Z774 32),Z5381,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1791,Z6008,Z1791,Z1791⟩,⟨(R u126 Z2800 126),(R Z7066 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4362⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5019,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u28 Z988 28),Z5495,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u121 Z2117 121),(R Z6216 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z440,(R Z5107 u109 109),Z440,Z440⟩,⟨Z1221,Z5741,Z1221,Z1221⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6396 u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3428⟩,⟨⟨Z625,(R Z5260 u109 109),Z625,Z625⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5833 u109 109),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2592,Z6652,Z2592,Z2592⟩,Z3784⟩,⟨⟨(R u65 Z847 65),Z5397,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6040,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2830,(R Z7263 u116 116),Z2830,Z2830⟩,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4929 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z5422,Z903,Z903⟩,⟨(R (R Z1923 u69 69) u109 109),Z6086,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R Z2875 u87 87),(R (R Z7481 u104 104) u116 116),(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R Z294 u69 69),Z5046,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1049,Z5552,Z1049,Z1049⟩,⟨Z2212,(R Z6276 u104 104),Z2212,Z2212⟩,Z3261⟩,⟨⟨Z486,Z5160,Z486,Z486⟩,⟨Z1358,Z5772,Z1358,Z1358⟩,⟨Z2432,Z6472,Z2432,Z2432⟩,Z3519⟩,⟨⟨(R Z699 u94 94),(R Z5319 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),Z5866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6698,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4955,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,Z5463,Z938,Z938⟩,⟨(R u7 Z1986 7),Z6128,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z7729,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z5069,Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),Z5583,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2245,Z6324,Z2245,Z2245⟩,Z3326⟩,⟨⟨Z538,Z5178,Z538,Z538⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5791 u109 109),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2461,(R Z6526 u116 116),Z2461,Z2461⟩,Z3620⟩,⟨⟨(R u71 Z736 71),Z5368,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),Z5976,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2691 u36 36),(R Z6957 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5002,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,(R Z5482 u109 109),Z974,Z974⟩,⟨(R Z2051 u36 36),Z6176,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u57 Z3022 57),(R Z7849 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),Z5088,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z5727 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2285 100),Z6368,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3384⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5200 u109 109),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1564,Z5816,Z1564,Z1564⟩,⟨(R u121 Z2542 121),Z6618,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩,⟨⟨(R u76 Z791 76),Z5385,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1797 100),Z6016,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2809 126),(R Z7161 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4405⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5027,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z999,Z5500,Z999,Z999⟩,⟨(R Z2131 u109 109),(R Z6228 u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z464 u12 12),Z5113,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5748,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6408,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3445⟩,⟨⟨(R Z646 u69 69),Z5275,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5837 u109 109),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2607 u116 116),Z6664,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3795⟩,⟨⟨(R Z859 u89 89),Z5401,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1877,Z6048,Z1877,Z1877⟩,⟨Z2840,(R Z7281 u116 116),Z2840,Z2840⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4906,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,Z5406,Z882,Z882⟩,⟨Z1894,Z6060,Z1894,Z1894⟩,⟨Z2854,(R Z7290 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z267,(R Z5033 u109 109),Z267,Z267⟩,⟨(R (R Z1020 u92 92) u116 116),Z5505,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2177,Z6240,Z2177,Z2177⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z473,Z5142,Z473,Z473⟩,⟨(R u57 Z1254 57),Z5758,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2403,(R Z6430 u104 104),Z2403,Z2403⟩,Z3471⟩,⟨⟨Z652,(R Z5288 u109 109),Z652,Z652⟩,⟨(R u1 Z1663 1),Z5845,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6676 u104 104),Z2613,Z2613⟩,Z3809⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z908,Z5428,Z908,Z908⟩,⟨Z1931,Z6100,Z1931,Z1931⟩,⟨Z2885,(R Z7562 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),Z5051,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5562 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2224,(R Z6288 u116 116),Z2224,Z2224⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z517 u12 12),(R Z5165 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5779,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2444,Z6484,Z2444,Z2444⟩,Z3528⟩,⟨⟨Z705,Z5324,Z705,Z705⟩,⟨(R Z1735 u36 36),Z5954,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2667,(R Z6712 u116 116),Z2667,Z2667⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4960,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z945,Z5470,Z945,Z945⟩,⟨(R u7 Z1995 7),Z6148,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),(R Z7821 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5077,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z5710,Z1114,Z1114⟩,⟨(R u76 Z2272 76),Z6338,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3353⟩,⟨⟨(R u76 Z577 76),Z5185,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5797,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6576,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R Z5374 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5988,Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7020 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4254⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5010,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z980,(R Z5487 u109 109),Z980,Z980⟩,⟨(R Z2056 u36 36),Z6188,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3071⟩,⟨⟨(R u65 Z415 65),Z5095,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1187 32),Z5732,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u46 Z2299 46),Z6380,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3412⟩,⟨⟨Z606,Z5218,Z606,Z606⟩,⟨Z1579,(R Z5822 u109 109),Z1579,Z1579⟩,⟨(R u121 Z2551 121),(R Z6634 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3756⟩,⟨⟨(R Z808 u96 96),(R Z5390 u109 109),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1848 100),Z6026,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2818 126),(R Z7200 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4914,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z5410,Z892,Z892⟩,⟨Z1900,Z6072,Z1900,Z1900⟩,⟨Z2862,Z7349,Z2862,Z2862⟩⟩,⟨⟨Z271,Z5037,Z271,Z271⟩,⟨Z1025,(R Z5534 u109 109),Z1025,Z1025⟩,⟨(R Z2187 u110 110),Z6252,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z479 76),(R Z5149 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5763 u109 109),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2412,Z6440,Z2412,Z2412⟩,Z3489⟩,⟨⟨Z657,Z5301,Z657,Z657⟩,⟨(R u65 Z1692 65),Z5854,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R (R Z6684 u104 104) u116 116),Z2632,Z2632⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4946,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z912,Z5455,Z912,Z912⟩,⟨(R (R Z1971 u104 104) u110 110),Z6112,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7671 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z5055,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5571,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2236 u123 123),Z6300,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3318⟩,⟨⟨(R u76 Z522 76),(R Z5170 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1398 28),Z5783,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2450 u109 109),Z6500,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R Z5332 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z5962,Z1743,Z1743⟩,⟨Z2673,(R Z6837 u116 116),Z2673,Z2673⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4965,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u87 87),Z5474,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u71 Z2018 71),Z6158,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7830 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z5081,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),Z5715,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6348,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3372⟩,⟨⟨(R u76 Z585 76),Z5189,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5801,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2507,Z6588,Z2507,Z2507⟩,Z3663⟩,⟨⟨Z754,Z5378,Z754,Z754⟩,⟨(R Z1787 u36 36),Z6002,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2767,Z7033,Z2767,Z2767⟩,Z4306⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5015,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z985 28),Z5492,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u57 Z2093 57),Z6208,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R (R Z3119 u92 92) u116 116) u123 123)⟩,⟨⟨(R u65 Z428 65),Z5099,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1200 32),Z5737,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6390,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3424⟩,⟨⟨Z620,Z5225,Z620,Z620⟩,⟨Z1598,(R Z5830 u109 109),Z1598,Z1598⟩,⟨(R (R Z2581 u54 54) u58 58),Z6644,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u1 Z823 1),(R Z5394 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6034,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2827,Z7244,Z2827,Z2827⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4919,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z5415,Z899,Z899⟩,⟨(R Z1920 u69 69),Z6080,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2872,(R Z7393 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z291,Z5042,Z291,Z291⟩,⟨Z1044,(R Z5543 u109 109),Z1044,Z1044⟩,⟨Z2196,Z6268,Z2196,Z2196⟩,(R Z3258 u123 123)⟩,⟨⟨Z483,Z5154,Z483,Z483⟩,⟨(R u28 Z1347 28),Z5768,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2423,Z6460,Z2423,Z2423⟩,Z3503⟩,⟨⟨Z680,Z5313,Z680,Z680⟩,⟨(R u65 Z1700 65),Z5862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z6692,Z2652,Z2652⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4950,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z916,Z5459,Z916,Z916⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨(R Z2928 u104 104),Z7719,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z329 71),Z5066,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,Z5580,Z1082,Z1082⟩,⟨(R Z2241 u123 123),Z6316,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3322⟩,⟨⟨(R u76 Z529 76),Z5174,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5787,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2454,(R Z6516 u104 104),Z2454,Z2454⟩,Z3613⟩,⟨⟨(R u7 Z723 7),(R Z5365 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),Z5970,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2681,(R Z6912 u104 104),Z2681,Z2681⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z5479,Z970,Z970⟩,⟨(R u71 Z2023 71),Z6168,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z7839,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z5085,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5724,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2282 100),Z6356,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3378⟩,⟨⟨(R u76 Z594 76),Z5193,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u32 Z1557 32),Z5812,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 Z2535 121),Z6604,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R Z780 u12 12),(R Z5382 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1793 100),(R Z6010 u104 104),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2803 126),(R Z7080 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4367⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5020,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z989,Z5496,Z989,Z989⟩,⟨(R u121 Z2119 121),Z6220,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z459,Z5108,Z459,Z459⟩,⟨Z1224,Z5744,Z1224,Z1224⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6398,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3430⟩,⟨⟨Z628,Z5266,Z628,Z628⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5834 u109 109),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2593,(R Z6654 u104 104),Z2593,Z2593⟩,Z3786⟩,⟨⟨(R u65 Z849 65),Z5398,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6042,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2836,(R Z7273 u104 104),Z2836,Z2836⟩,(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R Z5423 u109 109),Z904,Z904⟩,⟨Z1924,Z6090,Z1924,Z1924⟩,⟨(R Z2876 u87 87),(R Z7484 u116 116),(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R Z295 u69 69),Z5047,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1054,Z5558,Z1054,Z1054⟩,⟨Z2213,Z6278,Z2213,Z2213⟩,(R u126 Z3291 126)⟩,⟨⟨Z491,Z5161,Z491,Z491⟩,⟨Z1359,Z5773,Z1359,Z1359⟩,⟨Z2433,(R Z6474 u104 104),Z2433,Z2433⟩,Z3521⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5320,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1706,Z5867,Z1706,Z1706⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6702 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4956,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z5465 u109 109),Z940,Z940⟩,⟨(R u7 Z1987 7),Z6134,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7780 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z5070,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5584,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2248,Z6328,Z2248,Z2248⟩,Z3328⟩,⟨⟨Z545,Z5180,Z545,Z545⟩,⟨Z1447,(R Z5792 u109 109),Z1447,Z1447⟩,⟨Z2463,(R Z6528 u116 116),Z2463,Z2463⟩,Z3632⟩,⟨⟨(R u71 Z739 71),Z5369,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z5978,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2719,(R Z6980 u116 116),Z2719,Z2719⟩,Z4094⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5005,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),(R Z5483 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2052 u36 36),Z6178,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3029 57),(R Z7851 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z5091,Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5728 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6370,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3385⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5204,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1566,(R Z5817 u109 109),Z1566,Z1566⟩,⟨(R u121 Z2544 121),Z6620,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩,⟨⟨(R u76 Z795 76),Z5386,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1799 100),Z6018,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2812 126),(R (R Z7165 u104 104) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4407⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1002,Z5501,Z1002,Z1002⟩,⟨(R u46 Z2147 46),Z6232,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z467 76),Z5114,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5750,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6416,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3446⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5276,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u32 Z1614 32),Z5838,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2608 u116 116),(R Z6666 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3799⟩,⟨⟨Z864,Z5402,Z864,Z864⟩,⟨Z1879,Z6050,Z1879,Z1879⟩,⟨Z2842,(R Z7283 u104 104),Z2842,Z2842⟩,Z4707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39756 ok39756)
