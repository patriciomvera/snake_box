import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s26852 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1116978477548503068) (lf 286739) (lf 286739)) (node (lf 7046897713) (lf 1130480481410842632) (lf 7046897713) (lf 7046897713)) (node (lf 14295916739) (lf 7453232278088559411208) (lf 14295916739) (lf 14295916739)) (lf 3309863)) (node (node (lf 42334217805837) (lf 981879285223211052) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1103472078725873686) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224209946) (lf 6493992581253686394892) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391845)) (node (node (lf 5972877333) (lf 8486484160886587736122) (lf 5972877333) (lf 5972877333)) (node (lf 8120705081) (lf 1130507971215212582) (lf 8120705081) (lf 8120705081)) (node (lf 66527500738633) (lf 8191246162823429537812) (lf 66527500738633) (lf 66527500738633)) (lf 1116991671687872523)) (node (node (lf 12819095707) (lf 119855223881800) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115941660810297348) (lf 630578716770140168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781975) (lf 747687705076613156) (lf 16577781975) (lf 16577781975)) (lf 119853881704455))) (node (node (node (lf 1335443) (lf 9150566931048665137180) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 1130507969201946632) (lf 102815948431523) (lf 102815948431523)) (node (lf 117112149942421) (lf 7231952413996934955016) (lf 117112149942421) (lf 117112149942421)) (lf 3375413)) (node (node (lf 1433759) (lf 8486367063997741006900) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 137998776467478) (lf 12550840499) (lf 12550840499)) (node (lf 14967070935) (lf 972854492306014220) (lf 14967070935) (lf 14967070935)) (lf 3252619)) (node (node (lf 10330573028832359645192) (lf 1026926274868215872) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1126004372998078618) (lf 138000118644778) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69826438324271) (lf 738672809240461334) (lf 69826438324271) (lf 69826438324271)) (lf 105562176553024)) (node (node (lf 11476983971) (lf 125351439925324) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 5682272789415183171592) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735135) (lf 6789194543922755797030) (lf 8523735135) (lf 8523735135)) (lf 1117019159478976523))) (node (node (node (lf 11074117765) (lf 8412526040109193527340) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510409228) (lf 1130493675819008012) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610110881943) (lf 891787499989942280) (lf 122610110881943) (lf 122610110881943)) (lf 3211591)) (node (node (lf 12013723795) (lf 8412670159695316156468) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 137999715434528) (lf 101716973625493) (lf 101716973625493)) (node (lf 1603338648727339076) (lf 7453178241490100633620) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 85771235688476)) (node (node (lf 102814874558611) (lf 954868681233039424) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 1130534360702631992) (lf 12819325087) (lf 12819325087)) (node (lf 679987) (lf 765696601867157530) (lf 679987) (lf 679987)) (lf 125353386082376)) (node (node (lf 125906229502117) (lf 1117009263874359380) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535098123534344) (lf 6125012661583527231496) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 3195149) (lf 7453340383171314171946) (lf 3195149) (lf 3195149)) (lf 774704902915325980))) (node (node (node (lf 598025) (lf 954857684640268332) (lf 598025) (lf 598025)) (node (lf 3288719399) (lf 1130496974890811412) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 7453151215494289850380) (lf 5973401685) (lf 5973401685)) (lf 3391829)) (node (node (lf 117110136348821) (lf 1116991672091082804) (lf 117110136348821) (lf 117110136348821)) (node (lf 12013854871) (lf 1130496975964553252) (lf 12013854871) (lf 12013854871)) (node (lf 57731273252903) (lf 738671709728833556) (lf 57731273252903) (lf 57731273252903)) (lf 1026915282369413164)) (node (node (lf 86321998758028) (lf 1026926276613275712) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 134703462809670) (lf 5033746499) (lf 5033746499)) (node (lf 1728691) (lf 828753594659684384) (lf 1728691) (lf 1728691)) (lf 9329000524)) (node (node (lf 3825524773) (lf 1026940570264436826) (lf 3825524773) (lf 3825524773)) (node (lf 42336231399437) (lf 6272631650169745866760) (lf 42336231399437) (lf 42336231399437)) (node (lf 3522841) (lf 1071957873766760504) (lf 3522841) (lf 3522841)) (lf 9150395794262824747036)))) (node (node (node (node (lf 1106053) (lf 1116978477548535836) (lf 1106053) (lf 1106053)) (node (lf 10920940896786848186376) (lf 1130485978969063432) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14430134419) (lf 6494019600652427411464) (lf 14430134419) (lf 14430134419)) (lf 3162411)) (node (node (lf 95118293049477) (lf 9150620983040286703660) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1130500273559961622) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868874) (lf 6272640659568023879692) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3539301)) (node (node (lf 3825393673) (lf 9150611983537613340730) (lf 3825393673) (lf 3825393673)) (node (lf 16711688377) (lf 1130525563401519142) (lf 16711688377) (lf 16711688377)) (node (lf 61030076604459) (lf 972858890352525332) (lf 61030076604459) (lf 61030076604459)) (lf 864793392365174842)) (node (node (lf 14966841503) (lf 125352782102600) (lf 14966841503) (lf 14966841503)) (node (lf 116561454579844) (lf 666607513789169672) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121032793) (lf 7305703376888051138596) (lf 8121032793) (lf 8121032793)) (lf 1117012563684425818))) (node (node (node (lf 872488965) (lf 1026906485403975708) (lf 872488965) (lf 872488965)) (node (lf 837765199746654346) (lf 1130512367248523272) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1098995421161226388) (lf 8191183105831576469512) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3506485)) (node (node (lf 3288473613) (lf 954862082686779444) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 1130494776270176282) (lf 1466531) (lf 1466531)) (node (lf 1818840) (lf 6789077440436839301140) (lf 1818840) (lf 1818840)) (lf 3539321)) (node (node (lf 50029859676187) (lf 105561572573248) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956091) (lf 1130511270421233712) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911023) (lf 7969786155846221561878) (lf 16040911023) (lf 16040911023)) (lf 1035933476740448320)) (node (node (lf 15235113123) (lf 136347495776332) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575395639430) (lf 6272568599774962565128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14093884494345342271550) (lf 7231952430489609371686) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 126453166358630))) (node (node (node (lf 13221798021) (lf 810742499382820908) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1130504670935449612) (lf 130303739125925) (lf 130303739125925)) (node (lf 122609976631495) (lf 8191327221019652587528) (lf 122609976631495) (lf 122609976631495)) (lf 3490121)) (node (node (lf 1220629) (lf 8043744285419708792884) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 134702522892320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1603338648727093284) (lf 738671705165398036) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 1026906486276390940)) (node (node (lf 8043492070650799079562) (lf 8412679173491640680512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592289) (lf 1130522266477199422) (lf 4362592289) (lf 4362592289)) (node (lf 2007267) (lf 6493992588950267789338) (lf 2007267) (lf 2007267)) (lf 7114129419)) (node (node (lf 1026919682631049378) (lf 9150566962934502342742) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829174317131) (lf 7305604282303086018568) (lf 58829174317131) (lf 58829174317131)) (node (lf 3211535) (lf 828759095439196208) (lf 3211535) (lf 3211535)) (lf 8412490002516081475612))) (node (node (node (lf 9195012228) (lf 94566456295468) (lf 9195012228) (lf 9195012228)) (node (lf 4228243499) (lf 1130507970007253012) (lf 4228243499) (lf 4228243499)) (node (lf 5973385289) (lf 6125012663782550487052) (lf 5973385289) (lf 5973385289)) (lf 3539285)) (node (node (lf 954862087519248530) (lf 8043645209526441345082) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974287270038) (lf 1103489671851704356) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135805189808295) (lf 7305658332095684329492) (lf 135805189808295) (lf 135805189808295)) (lf 1116987273641295883)) (node (node (lf 10537304204) (lf 105561572851776) (lf 10537304204) (lf 10537304204)) (node (lf 15235326147) (lf 1130525565817438282) (lf 15235326147) (lf 15235326147)) (node (lf 2007253) (lf 101162049536032) (lf 2007253) (lf 2007253)) (lf 1035944469373550603)) (node (node (lf 3288653833) (lf 1117012562409242714) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 7231862342004387381256) (lf 5302214727) (lf 5302214727)) (node (lf 3277083) (lf 972881980096708670) (lf 3277083) (lf 3277083)) (lf 837755299711893532)))) (node (node (node (node (lf 1597573) (lf 954848890023739420) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 1103472077786349576) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 8191120055436793167880) (lf 1744981) (lf 1744981)) (lf 3326251)) (node (node (lf 94568470126730) (lf 837768493851426868) (lf 94568470126730) (lf 94568470126730)) (node (lf 11215908654132681342992) (lf 1103489670912180246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956382669815962) (lf 7305658327697637818380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506539)) (node (node (lf 3825475605) (lf 1035930177333149754) (lf 3825475605) (lf 3825475605)) (node (lf 34638576115739) (lf 1130500274902138922) (lf 34638576115739) (lf 34638576115739)) (node (lf 1630361895557480490) (lf 792716001010778134) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981886982677020730)) (node (node (lf 10625612834976808796176) (lf 8456585288) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125358554259588) (lf 6789068426640514777096) (lf 125358554259588) (lf 125358554259588)) (node (lf 136905708437688) (lf 828752498369429540) (lf 136905708437688) (lf 136905708437688)) (lf 1035953267949748324))) (node (node (node (lf 1409392645) (lf 1116978477548781596) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1130525561388253192) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 855758702970912776) (lf 52232775720983) (lf 52232775720983)) (lf 3522875)) (node (node (lf 1204243) (lf 954862082686812212) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1130507970409906202) (lf 1482805) (lf 1482805)) (node (lf 15504023779) (lf 8191029990041315360788) (lf 15504023779) (lf 15504023779)) (lf 3359103)) (node (node (lf 50031738740763) (lf 1026926274868248640) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732696719620923834398) (lf 1130525564072607792) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1958065) (lf 7969849206241004863510) (lf 1958065) (lf 1958065)) (lf 1116998270033264704)) (node (node (lf 3557138469) (lf 9150548947436481200212) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745223) (lf 7231799291609604079624) (lf 57730333745223) (lf 57730333745223)) (node (lf 3187075) (lf 8191183122324250886182) (lf 3187075) (lf 3187075)) (lf 8456585227))) (node (node (node (lf 319495) (lf 837764097147093036) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 1130525561656688652) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061571270) (lf 5534689831825006821388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260747)) (node (node (lf 5704687637) (lf 8486529193584326639668) (lf 5704687637) (lf 5704687637)) (node (lf 12416606359) (lf 138001997414432) (lf 12416606359) (lf 12416606359)) (node (lf 1099008066820260036) (lf 828743699054985236) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116978477548142603)) (node (node (lf 1286173) (lf 963875881829974080) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 1103490773510832196) (lf 106115624272048) (lf 106115624272048)) (node (lf 2023651) (lf 7305658335394219212826) (lf 2023651) (lf 2023651)) (lf 9060728904)) (node (node (lf 1026919682631049348) (lf 1026938371241181270) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979607107) (lf 747672307484590088) (lf 58829979607107) (lf 58829979607107)) (node (lf 3326223) (lf 7305793459875714990136) (lf 3326223) (lf 3326223)) (lf 6862999529118679597084))) (node (node (node (lf 221195) (lf 94566456328236) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1103500665894404116) (lf 7449600047) (lf 7449600047)) (node (lf 136903762043093) (lf 7453178237092054122508) (lf 136903762043093) (lf 136903762043093)) (lf 3473755)) (node (node (lf 1237015) (lf 864793391492759610) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1103500666968145956) (lf 1515577) (lf 1515577)) (node (lf 1108012517094375590) (lf 8191147083631627206676) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 98965375254580)) (node (node (lf 4228128799) (lf 963886874261880904) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 138003205652568) (lf 14161633475) (lf 14161633475)) (node (lf 8121147495) (lf 107759119400992) (lf 8121147495) (lf 8121147495)) (lf 981902375571374166)) (node (node (lf 7046750217) (lf 1035953267077333092) (lf 7046750217) (lf 7046750217)) (node (lf 7449731143) (lf 738665112659066888) (lf 7449731143) (lf 7449731143)) (node (lf 3178785) (lf 999906876395864132) (lf 3178785) (lf 3178785)) (lf 8043645193033766928412)))) (node (node (node (node (lf 1597575) (lf 9150548916650155622428) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1103478674856214536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 7305703361494888349704) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3506477)) (node (node (lf 1302667) (lf 7822284277342989189172) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 1103500666028621846) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364418639) (lf 828739304229896204) (lf 69825364418639) (lf 69825364418639)) (lf 3342703)) (node (node (lf 3825475593) (lf 105558217130048) (lf 3825475593) (lf 3825475593)) (node (lf 1414164371814563866) (lf 1130512369530224682) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15906676909) (lf 82470351667222) (lf 15906676909) (lf 15906676909)) (lf 1116994970222805003)) (node (node (lf 11208532131) (lf 1117010363385823308) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 7453151213295266594824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056379) (lf 972867686445547556) (lf 2056379) (lf 2056379)) (lf 1117018061242564708))) (node (node (node (lf 10000343173) (lf 810742495758942252) (lf 10000343173) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 1130484879725854732) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 882780300735184904) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 10403094675) (lf 98963160662068) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 1130525562596212762) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15504007331) (lf 6272586620770541846548) (lf 15504007331) (lf 15504007331)) (lf 810733704162213916)) (node (node (lf 85232590957989897410068490) (lf 7896161332227578953792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 1130514569493037112) (lf 106115691405471) (lf 106115691405471)) (node (lf 974931) (lf 891795196571336726) (lf 974931) (lf 974931)) (lf 105562445430848)) (node (node (lf 99517413499043) (lf 9150611997831264501844) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 8191029983444245594120) (lf 48933166948361) (lf 48933166948361)) (node (lf 3318163) (lf 972868785957175334) (lf 3318163) (lf 3318163)) (lf 6641602571436743295004))) (node (node (node (lf 1368199) (lf 864785693569187884) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 137998641659924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061472918) (lf 6272559594774731063308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457357)) (node (node (lf 117108525670547) (lf 9150620987438333214772) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416508055) (lf 16442523680) (lf 12416508055) (lf 12416508055)) (node (lf 1099008066820014244) (lf 972858889278324756) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 864785695783780396)) (node (node (lf 18143888187405) (lf 981890280339488832) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953518256) (lf 1130514570432561222) (lf 12953518256) (lf 12953518256)) (node (lf 2056403) (lf 972862188887408666) (lf 2056403) (lf 2056403)) (lf 125351037075467)) (node (node (lf 15503515811) (lf 1117010363385987158) (lf 15503515811) (lf 15503515811)) (node (lf 119860392116362) (lf 891787497707929608) (lf 119860392116362) (lf 119860392116362)) (node (lf 3277079) (lf 891813888269008952) (lf 3277079) (lf 3277079)) (lf 8043591149838238384156))) (node (node (node (lf 1269899) (lf 8412679162496524402732) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 1130534358286712852) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 882782497342226444) (lf 1794139) (lf 1794139)) (lf 3277151)) (node (node (lf 963857191810515078) (lf 102261695545402) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 466997) (lf 1130496976098770982) (lf 466997) (lf 466997)) (node (lf 57731273498697) (lf 8191237155624174780436) (lf 57731273498697) (lf 57731273498697)) (lf 1035926877187244043)) (node (node (lf 6375596059) (lf 116556688949320) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 138004682096744) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798679) (lf 6494001601647080685604) (lf 7986798679) (lf 7986798679)) (lf 1026940571136852058)) (node (node (lf 3825508361) (lf 1117019159479009382) (lf 3825508361) (lf 3825508361)) (node (lf 6107603027) (lf 6789149491433807593480) (lf 6107603027) (lf 6107603027)) (node (lf 3293473) (lf 1071965570348154950) (lf 3293473) (lf 3293473)) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 548883) (lf 85770363273244) (lf 548883) (lf 548883)) (node (lf 7046832137) (lf 1103463281693196296) (lf 7046832137) (lf 7046832137)) (node (lf 14295916691) (lf 8191102041038283653128) (lf 14295916691) (lf 14295916691)) (lf 3408169)) (node (node (lf 80999653353768227677749252) (lf 8486529189186280128556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1130493676490096662) (lf 16040452263) (lf 16040452263)) (node (lf 1558295504352788506) (lf 7231862344203410636812) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424613)) (node (node (lf 2214780937) (lf 981886980462428218) (lf 2214780937) (lf 2214780937)) (node (lf 991289) (lf 1130512369261789222) (lf 991289) (lf 991289)) (node (lf 8121032805) (lf 891794097059708948) (lf 8121032805) (lf 8121032805)) (lf 1116991672963498036)) (node (node (lf 14966579355) (lf 1035953265466703944) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 630578721601978376) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023655) (lf 6494019616045590200356) (lf 2023655) (lf 2023655)) (lf 119856096428122))) (node (node (node (lf 1597587) (lf 981870489130188828) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 1103489669972656136) (lf 102816082649251) (lf 102816082649251)) (node (lf 119311307415701) (lf 7305739390291907379208) (lf 119311307415701) (lf 119311307415701)) (lf 3391797)) (node (node (lf 95668115947654) (lf 864790091615698996) (lf 95668115947654) (lf 95668115947654)) (node (lf 12148170915) (lf 1130534358420930582) (lf 12148170915) (lf 12148170915)) (node (lf 14967038111) (lf 675621310113693716) (lf 14967038111) (lf 14967038111)) (lf 3408249)) (node (node (lf 10330573028833030733832) (lf 1035933474257174592) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1126004372998013082) (lf 1130534359763107882) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13503516619794991923246) (lf 6789149499130388987926) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105562445021248)) (node (node (lf 12013854883) (lf 1117018059967332428) (lf 12013854883) (lf 12013854883)) (node (lf 117661100425350) (lf 675614713043927048) (lf 117661100425350) (lf 117661100425350)) (node (lf 8523735103) (lf 7305703377987562766374) (lf 8523735103) (lf 8523735103)) (lf 1117019160754192486))) (node (node (node (lf 13221601413) (lf 8486313016404165951532) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1130494775330652172) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415303) (lf 8781541966586139164680) (lf 135804250415303) (lf 135804250415303)) (lf 3227975)) (node (node (lf 14161207443) (lf 954862084163272756) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 137999849668640) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1603338648727339044) (lf 7969687075554907602964) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 85771235721244)) (node (node (lf 120409073885339) (lf 9150539929242110165056) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 1130511271360757822) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1666396739890462770) (lf 882790193923620890) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125353654517832)) (node (node (lf 125905692565637) (lf 116556689129556) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123517960) (lf 6272586614173472079880) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 3260685) (lf 891806191687614506) (lf 3260685) (lf 3260685)) (lf 7822194192156302082076))) (node (node (node (lf 9195012228) (lf 1026915279751938092) (lf 9195012228) (lf 9195012228)) (node (lf 4228259887) (lf 1130500273425743892) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (lf 3424597)) (node (node (lf 117110136283269) (lf 864793387868880954) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819161239) (lf 1130500274499485732) (lf 12819161239) (lf 12819161239)) (node (lf 61029808136231) (lf 6272640663966070390804) (lf 61029808136231) (lf 61029808136231)) (lf 1035922479140667403)) (node (node (lf 10537353364) (lf 9150620994035402981440) (lf 10537353364) (lf 10537353364)) (node (lf 13356277955) (lf 138001997692998) (lf 13356277955) (lf 13356277955)) (node (lf 9224480056518695862450) (lf 91266444738592) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136347495530507)) (node (node (lf 2617548809) (lf 1035947768177016922) (lf 2617548809) (lf 2617548809)) (node (lf 182524098199620) (lf 6493992579054663139336) (lf 182524098199620) (lf 182524098199620)) (node (lf 3162395) (lf 7305793463174249873470) (lf 3162395) (lf 3162395)) (lf 810733703289798684)))) (node (node (node (node (lf 1138821) (lf 85770363306012) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1130488177992351752) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 6789167505832317108232) (lf 14698569923) (lf 14698569923)) (lf 3195179)) (node (node (lf 774704907278172292) (lf 1116987273641803820) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719405) (lf 1103483073842315286) (lf 3288719405) (lf 3288719405)) (node (lf 1126021967331868826) (lf 6494001588452941152268) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3359083)) (node (node (lf 5972877321) (lf 1026922978078392378) (lf 5972877321) (lf 5972877321)) (node (lf 136902151184565) (lf 134701315325990) (lf 136902151184565) (lf 136902151184565)) (node (lf 1630363545429098570) (lf 999880488116797460) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 102263910105146)) (node (node (lf 999903581552459926) (lf 1117019159478976584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125357547602052) (lf 6051198663690790535176) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500640313) (lf 7453277329477995986980) (lf 66527500640313) (lf 66527500640313)) (lf 119855828156506))) (node (node (node (lf 1409359877) (lf 1035913683316555804) (lf 1409359877) (lf 1409359877)) (node (lf 837764100167843978) (lf 1130514566271811592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1098997070629994644) (lf 828737105206640648) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3522869)) (node (node (lf 2214731785) (lf 1026919677798449204) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 1130496975293464602) (lf 1466515) (lf 1466515)) (node (lf 6913040483) (lf 7305586274501646270484) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 32437539397651) (lf 954868679756578880) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216705583) (lf 1130512369932877872) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040902830) (lf 792716004769005590) (lf 16040902830) (lf 16040902830)) (lf 105562445267008)) (node (node (lf 8338730055520019054755) (lf 8456585292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 6493929528659879837704) (lf 48933166964805) (lf 48933166964805)) (node (lf 1040505) (lf 7305739406784581795878) (lf 1040505) (lf 1040505)) (lf 136348502524010))) (node (node (node (lf 1105927) (lf 7084387488397454164012) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1130507969470382092) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631447) (lf 972852293282758664) (lf 122609976631447) (lf 122609976631447)) (lf 3162443)) (node (node (lf 3556941843) (lf 8486466143189543338036) (lf 3556941843) (lf 3556941843)) (node (lf 1098979476296204436) (lf 138001057775648) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 130307497681061) (lf 747678904554356756) (lf 130307497681061) (lf 130307497681061)) (lf 1035913683047514123)) (node (node (lf 8043618172539944263818) (lf 8486466149786613104704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35737953509409) (lf 1130525565012131902) (lf 35737953509409) (lf 35737953509409)) (node (lf 2007251) (lf 6272640667264605274138) (lf 2007251) (lf 2007251)) (lf 9329000520)) (node (node (lf 1026915284114751620) (lf 981902374967394390) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 7453178234893030866952) (lf 50032947060803) (lf 50032947060803)) (node (lf 3244303) (lf 891809490222497840) (lf 3244303) (lf 3244303)) (lf 774704904928591900))) (node (node (node (lf 1122438) (lf 1026915279751970860) (lf 1122438) (lf 1122438)) (node (lf 7449468971) (lf 1103489670777962516) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 6272586616372495335436) (lf 8120901717) (lf 8120901717)) (lf 3359067)) (node (node (lf 954862087049461892) (lf 8412580091001303466042) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986675349635222) (lf 1130511269615927332) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1108016365720846534) (lf 7453232284685629177876) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116987274916986924)) (node (node (lf 1302559) (lf 1116998269160849472) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 138002266128458) (lf 13624729795) (lf 13624729795)) (node (lf 2007221) (lf 104460584468512) (lf 2007221) (lf 2007221)) (lf 1035944471856726100)) (node (node (lf 7046832167) (lf 119855224012890) (lf 7046832167) (lf 7046832167)) (node (lf 6375989323) (lf 7305649318299359805448) (lf 6375989323) (lf 6375989323)) (node (lf 3440925) (lf 7969885260326791331908) (lf 3440925) (lf 3440925)) (lf 9150422815860589019164)))) (node (node (node (node (lf 1138823) (lf 9150539909450900865052) (lf 1138823) (lf 1138823)) (node (lf 58827831894059) (lf 1130493675550572552) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531272257522516036) (lf 765686710423339016) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375405)) (node (node (lf 385041) (lf 9150422829054728552500) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 1130511268676403222) (lf 11879702701) (lf 11879702701)) (node (lf 1826911) (lf 7453232280287582666764) (lf 1826911) (lf 1826911)) (lf 3539307)) (node (node (lf 5972959253) (lf 1116994970223198266) (lf 5972959253) (lf 5972959253)) (node (lf 34638576050203) (lf 1130504672948715562) (lf 34638576050203) (lf 34638576050203)) (node (lf 13355938164155175485482) (lf 828744798566613014) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1026922978950807610)) (node (node (lf 1335331) (lf 136347898544200) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7010429355525432049672) (lf 1630279) (lf 1630279)) (node (lf 1121531563521802424) (lf 882795693897973796) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 125351439925259))) (node (node (node (lf 2483134469) (lf 85770363551772) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 134699302060040) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (lf 3211583)) (node (node (lf 1812111379) (lf 963869282075770932) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1130511268944838682) (lf 31339638464533) (lf 31339638464533)) (node (lf 15369789635) (lf 675621314945531924) (lf 15369789635) (lf 15369789635)) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 105560230428736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719070832476190) (lf 134701986414640) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1941681) (lf 7305793441184017317910) (lf 1941681) (lf 1941681)) (lf 105561572507655)) (node (node (lf 6778363941) (lf 963886876946251860) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 7305586267904576503816) (lf 48933166964745) (lf 48933166964745)) (node (lf 3195139) (lf 828753597881057318) (lf 3195139) (lf 3195139)) (lf 136348502573176))) (node (node (node (lf 581639) (lf 7822284272944942678060) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 1130534357749841932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8191327264458147414166) (lf 666609712812425228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375437)) (node (node (lf 46732801187861) (lf 1026919678201331764) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308711) (lf 138002265882656) (lf 12819308711) (lf 12819308711)) (node (lf 1099008066820260004) (lf 882786895388737556) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116978478823964700)) (node (node (lf 18143888236565) (lf 8412697187890150195264) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567416) (lf 1103500669115629636) (lf 12953567416) (lf 12953567416)) (node (lf 2023635) (lf 7453232287984164061210) (lf 2023635) (lf 2023635)) (lf 116557292929100)) (node (node (lf 1368103) (lf 1035945569153761366) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 792708304429383688) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3227925) (lf 7969876246530466807864) (lf 3227925) (lf 3227925)) (lf 7084360458003596869660))) (node (node (node (lf 352267) (lf 9150539918246993887276) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1130525562193559572) (lf 11879702699) (lf 11879702699)) (node (lf 16711885015) (lf 738667307118886924) (lf 16711885015) (lf 16711885015)) (lf 3490139)) (node (node (lf 10256777031044682629126) (lf 102261695512634) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362543157) (lf 1130525563267301412) (lf 4362543157) (lf 4362543157)) (node (lf 1108016365720617126) (lf 792714905257377812) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 954862086377865268)) (node (node (lf 6375612447) (lf 1026937269984591944) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 1130534362850115672) (lf 15235375299) (lf 15235375299)) (node (lf 8121147479) (lf 108858631045152) (lf 8121147479) (lf 8121147479)) (lf 1035945571099918422)) (node (node (lf 3825606693) (lf 1117018059967381604) (lf 3825606693) (lf 3825606693)) (node (lf 7449862223) (lf 8781388844198808289288) (lf 7449862223) (lf 7449862223)) (node (lf 3211553) (lf 909835983359918150) (lf 3211553) (lf 3211553)) (lf 8412580074508629049372)))) (node (node (node (node (lf 1204363) (lf 8412697168098940895260) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 1130500272620437512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1531272257522401300) (lf 7969786148149640167432) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522861)) (node (node (lf 1433739) (lf 7896071253637961613364) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 1130522263792844822) (lf 1466419) (lf 1466419)) (node (lf 12913148743045081579550) (lf 7305793435686459179020) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3482023)) (node (node (lf 5972959241) (lf 954868679756546112) (lf 5972959241) (lf 5972959241)) (node (lf 1414162721943142426) (lf 1130514568553513002) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999)) (lf 1116994971498381370)) (node (node (lf 11476967587) (lf 117656200593484) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 7969660047360073564168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 1071946878650482724) (lf 2056429) (lf 2056429)) (lf 125352782102539))) (node (node (node (lf 11074084997) (lf 810742496027377708) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 1130485979237498892) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311441748167) (lf 7453376393276635529224) (lf 119311441748167) (lf 119311441748167)) (lf 3547567)) (node (node (lf 12013707411) (lf 1116991671688069172) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 137999044902938) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1035953273856082082) (lf 6789095454835348815892) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 837755301926486044)) (node (node (lf 87421711769747) (lf 8043735284817523802176) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575599) (lf 1130525564609478712) (lf 12953575599) (lf 12953575599)) (node (lf 974899) (lf 972859989864153110) (lf 974899) (lf 974899)) (lf 9060319304)) (node (node (lf 125905692565667) (lf 1026937271729553492) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 675614717875765256) (lf 57729259970569) (lf 57729259970569)) (node (lf 3350935) (lf 1071947978162110502) (lf 3350935) (lf 3350935)) (lf 6862963500321660567580))) (node (node (node (lf 1630343) (lf 9150449846254446313516) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 1103472078591655956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798001593970114710) (lf 6789068428839538032652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490125)) (node (node (lf 117110136283283) (lf 1035926878798266420) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577405095) (lf 16845176864) (lf 16577405095) (lf 16577405095)) (node (lf 1892455) (lf 81370840039444) (lf 1892455) (lf 1892455)) (lf 94563100622859)) (node (node (lf 1279039888305635348) (lf 8486529200181396406336) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 1103500669249847366) (lf 1597507) (lf 1597507)) (node (lf 2056371) (lf 909817289648668704) (lf 2056371) (lf 2056371)) (lf 125353654517836)) (node (node (lf 15503581351) (lf 117656200757334) (lf 15503581351) (lf 15503581351)) (node (lf 13624688778) (lf 972852292208558088) (lf 13624688778) (lf 13624688778)) (node (lf 3293463) (lf 8781541992974418231352) (lf 3293463) (lf 3293463)) (lf 8412526031313100505116))) (node (node (node (lf 1400971) (lf 8486466138791496826924) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 1130488178931875862) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 891789696731185164) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 2214780949) (lf 102263037722682) (lf 2214780949) (lf 2214780949)) (node (lf 8120639541) (lf 1130500274633703462) (lf 8120639541) (lf 8120639541)) (node (lf 7047274597) (lf 882786897804951572) (lf 7047274597) (lf 7047274597)) (lf 1035926879670681652)) (node (node (lf 4228112407) (lf 1117010363385823304) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 5460866824533992112136) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712130791) (lf 6789149506826970382372) (lf 16712130791) (lf 16712130791)) (lf 1035947770123173978)) (node (node (lf 7046897701) (lf 1117019159881777254) (lf 7046897701) (lf 7046897701)) (node (lf 6107619411) (lf 7010510420318724866056) (lf 6107619411) (lf 6107619411)) (node (lf 3211559) (lf 972888577166475338) (lf 3211559) (lf 3211559)) (lf 864776898818342940))))) (node (node (node (node (node (lf 548899) (lf 954848888547278876) (lf 548899) (lf 548899)) (node (lf 7046897673) (lf 1130484879457419272) (lf 7046897673) (lf 7046897673)) (node (lf 14698602707) (lf 747672311913824264) (lf 14698602707) (lf 14698602707)) (lf 3457321)) (node (node (lf 81000833945388945089052676) (lf 9150611975841031946284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 1130494776001740822) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 7453223273088327909388) (lf 122610245066907) (lf 122610245066907)) (lf 3457381)) (node (node (lf 3825475607) (lf 9150566947541339553850) (lf 3825475607) (lf 3825475607)) (node (lf 12953526453) (lf 1130514568285077542) (lf 12953526453) (lf 12953526453)) (node (lf 7047258185) (lf 8191264177221939052564) (lf 7047258185) (lf 7047258185)) (lf 98964502642699)) (node (node (lf 12819095703) (lf 125351439925320) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023639) (lf 6789194542823244169252) (lf 2023639) (lf 2023639)) (lf 1117012563415990362))) (node (node (node (lf 1597603) (lf 1026906484061798428) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1130511267736879112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098997070630109380) (lf 7453313342881852227592) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3424565)) (node (node (lf 1140957193) (lf 9150449850652492824628) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 137999044313114) (lf 12148170899) (lf 12148170899)) (node (lf 122610177982622) (lf 6124994653782087483412) (lf 122610177982622) (lf 122610177982622)) (lf 3449251)) (node (node (lf 1269787) (lf 105560230395968) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 1130504673351368752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13503584176538449985582) (lf 747680008495218710) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 981890281211904064)) (node (node (lf 15235080355) (lf 125352782102604) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 6051207670890045292552) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523604031) (lf 792724800862027814) (lf 8523604031) (lf 8523604031)) (lf 126452897923174))) (node (node (node (lf 11074183301) (lf 810742498040643628) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1130496974353940492) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441649815) (lf 8191264170624869285896) (lf 119311441649815) (lf 119311441649815)) (lf 3293511)) (node (node (lf 14161240211) (lf 9150539922645040398388) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 138000118136864) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 13134550210374361710628) (lf 8191048004439824875540) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 954848892238331932)) (node (node (lf 120409073868947) (lf 954868682575216704) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 1130512370872401982) (lf 1581121) (lf 1581121)) (node (lf 2023669) (lf 891797393312579610) (lf 2023669) (lf 2023669)) (lf 126450682888203)) (node (node (lf 125906229436549) (lf 1117009264277127252) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 6789095448238279049224) (lf 1663051) (lf 1663051)) (node (lf 3293453) (lf 8191264189316566958122) (lf 3293453) (lf 3293453)) (lf 7895981168451274506268))) (node (node (node (lf 9195012228) (lf 94565114118188) (lf 9195012228) (lf 9195012228)) (node (lf 7449485359) (lf 1103483073708097556) (lf 7449485359) (lf 7449485359)) (node (lf 5973401673) (lf 666609717644263436) (lf 5973401673) (lf 5973401673)) (lf 3473749)) (node (node (lf 810733704834072708) (lf 864793388137316410) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855785096216887446) (lf 1103483074781839396) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 127008828350631) (lf 6494001592850987663380) (lf 127008828350631) (lf 127008828350631)) (lf 94565113888779)) (node (node (lf 10537353356) (lf 1035933475868033088) (lf 10537353356) (lf 10537353356)) (node (lf 13624713411) (lf 1130534361642156102) (lf 13624713411) (lf 13624713411)) (node (lf 2040053) (lf 96764002959392) (lf 2040053) (lf 2040053)) (lf 136348770959436)) (node (node (lf 7046750245) (lf 9150621008329054142554) (lf 7046750245) (lf 7046750245)) (node (lf 182524098199564) (lf 6789140484234552836104) (lf 182524098199564) (lf 182524098199564)) (node (lf 3195163) (lf 882809987549134910) (lf 3195163) (lf 3195163)) (lf 837755297698627612)))) (node (node (node (node (lf 1204357) (lf 8043735265026314502172) (lf 1204357) (lf 1204357)) (node (lf 25841543503907) (lf 134699301470216) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698569875) (lf 7305676339897124077576) (lf 14698569875) (lf 14698569875)) (lf 3260715)) (node (node (lf 85771370446980) (lf 94566456573996) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362477613) (lf 1130504671606538262) (lf 4362477613) (lf 4362477613)) (node (lf 1126021967331803290) (lf 6789149493632830849036) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3441003)) (node (node (lf 5973155863) (lf 1035930175990972474) (lf 5973155863) (lf 5973155863)) (node (lf 136352328261812) (lf 137999850209318) (lf 136352328261812) (lf 136352328261812)) (node (lf 1630363545429098538) (lf 7969687076654419230742) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 102263910137914)) (node (node (lf 4362346525) (lf 126452293746760) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276495052932) (lf 6124985639985762959368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13872496543862660726840) (lf 792723701350400036) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 119856096591962))) (node (node (node (lf 2483101701) (lf 9150620974244193681436) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 1103500665089097736) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 7231979435594699227144) (lf 1761367) (lf 1761367)) (lf 3359035)) (node (node (lf 3288473609) (lf 1116991671688036404) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1130500273828397082) (lf 12550824099) (lf 12550824099)) (node (lf 7181475939) (lf 7453160227091591118868) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 50029725442067) (lf 963875879145537600) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417495893935505438) (lf 1130514568956166192) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1958125) (lf 7969822184643240591382) (lf 1958125) (lf 1958125)) (lf 1116998269764829248)) (node (node (lf 1351717) (lf 136347898544204) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 6789077433839769534472) (lf 57729259987013) (lf 57729259987013)) (node (lf 1040449) (lf 7453313359374526644262) (lf 1040449) (lf 1040449)) (lf 136347495776267))) (node (node (node (lf 73735) (lf 8043618180232095678508) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 1130512367516958732) (lf 130304007577765) (lf 130304007577765)) (node (lf 118211661586583) (lf 999873891047030792) (lf 118211661586583) (lf 118211661586583)) (lf 3195211)) (node (node (lf 3557007381) (lf 9150566944242804670516) (lf 3557007381) (lf 3557007381)) (node (lf 12819308723) (lf 138001460477984) (lf 12819308723) (lf 12819308723)) (node (lf 125909316706469) (lf 765693303332274196) (lf 125909316706469) (lf 125909316706469)) (lf 1035913685531148316)) (node (node (lf 8043618171440365453450) (lf 963875880487796800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543137) (lf 138001460822078) (lf 4362543137) (lf 4362543137)) (node (lf 2007219) (lf 6494001596149522546714) (lf 2007219) (lf 2007219)) (lf 136348502523976)) (node (node (lf 1026919682161262724) (lf 8486529212276024311894) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 7969687068957837836296) (lf 58829979623499) (lf 58829979623499)) (node (lf 3260687) (lf 1071953475720249392) (lf 3260687) (lf 3260687)) (lf 9150359765465805717532))) (node (node (node (lf 1138699) (lf 1035922479140929580) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1130512368053829652) (lf 4228243495) (lf 4228243495)) (node (lf 8120901705) (lf 7231817308207136849932) (lf 8120901705) (lf 8120901705)) (lf 3391835)) (node (node (lf 7822230220957683957892) (lf 864793390150582330) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974287171734) (lf 1130512369127571492) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1108016365720846502) (lf 747678908983590932) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 864790093830291508)) (node (node (lf 2214846491) (lf 136347495530568) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1130534361910591562) (lf 14161600707) (lf 14161600707)) (node (lf 2023543) (lf 891820483057057824) (lf 2023543) (lf 2023543)) (lf 1117009263874179083)) (node (node (lf 3825524745) (lf 1117012562812010586) (lf 3825524745) (lf 3825524745)) (node (lf 7449731147) (lf 7453223270889304653832) (lf 7449731147) (lf 7449731147)) (node (lf 3490077) (lf 891820485338775620) (lf 3490077) (lf 3490077)) (lf 864776895462899740)))) (node (node (node (node (lf 1204359) (lf 954848891365916700) (lf 1204359) (lf 1204359)) (node (lf 58827831861283) (lf 1130494775062216712) (lf 58827831861283) (lf 58827831861283)) (node (lf 1531272257522515988) (lf 6789194527430081380360) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3440941)) (node (node (lf 385055) (lf 864790089333997620) (lf 385055) (lf 385055)) (node (lf 12953460911) (lf 1130512368188047382) (lf 12953460911) (lf 12953460911)) (node (lf 52232909938767) (lf 7231889365801174908940) (lf 52232909938767) (lf 52232909938767)) (lf 3285391)) (node (node (lf 3825377289) (lf 102263037968442) (lf 3825377289) (lf 3825377289)) (node (lf 1414164371814629418) (lf 1130507971483648042) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1941733) (lf 891795194289324054) (lf 1941733) (lf 1941733)) (lf 1035930178205564986)) (node (node (lf 2885984291) (lf 1117009263874179148) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 7231790284410349322248) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905573990584) (lf 7969885242734605287460) (lf 136905573990584) (lf 136905573990584)) (lf 125353654567012))) (node (node (node (lf 4630683653) (lf 1116978477951549468) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 137997836943368) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 7969876220142187741192) (lf 52232641470535) (lf 52232641470535)) (lf 3277119)) (node (node (lf 1812127763) (lf 1026919677798481972) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869924) (lf 1130512368456482842) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15369789603) (lf 6051225691885624573972) (lf 15369789603) (lf 15369789603)) (lf 126452897726475)) (node (node (lf 85232590831888008332066826) (lf 1116998268757835840) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 138000521297968) (lf 12953575611) (lf 12953575611)) (node (lf 15973843120) (lf 8191237156723686408214) (lf 15973843120) (lf 15973843120)) (lf 105562176995392)) (node (node (lf 6778429477) (lf 9150566961834990714964) (lf 6778429477) (lf 6778429477)) (node (lf 57729259986953) (lf 7453160220494521352200) (lf 57729259986953) (lf 57729259986953)) (node (lf 3227907) (lf 8781478932684030279718) (lf 3227907) (lf 3227907)) (lf 136347898544139))) (node (node (node (lf 1122439) (lf 8043645201829859950636) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907620) (lf 1130485979774369812) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571222) (lf 6051198665889813790732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391821)) (node (node (lf 83418980840616371454885892) (lf 9150611980239078457396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819308695) (lf 138003205521440) (lf 12819308695) (lf 12819308695)) (node (lf 1099004218327990436) (lf 891794094777696276) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 810742494416699403)) (node (node (lf 18143888236557) (lf 981890278997311552) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567408) (lf 1130525565414785092) (lf 12953567408) (lf 12953567408)) (node (lf 2023603) (lf 8781397861293667696666) (lf 2023603) (lf 2023603)) (lf 119856096297036)) (node (node (lf 10847144907794593103878) (lf 9150621006130030886998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 828737101985218568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3211543) (lf 7453376419664914595896) (lf 3211543) (lf 3211543)) (lf 810733699934355484))) (node (node (node (lf 614411) (lf 954857687458938924) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 134700107366420) (lf 11879702695) (lf 11879702695)) (node (lf 16711885013) (lf 747674506507845644) (lf 16711885013) (lf 16711885013)) (lf 3539291)) (node (node (lf 14429642899) (lf 1116994970222919738) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 134701181108260) (lf 4362543157) (lf 4362543157)) (node (lf 9076870067985174806694) (lf 7305766418486741418004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981883684142137396)) (node (node (lf 2080595991) (lf 116555346772040) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 138003608305758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523800679) (lf 118754235842592) (lf 8523800679) (lf 8523800679)) (lf 1035945568885194763)) (node (node (lf 3288637449) (lf 125352782151780) (lf 3288637449) (lf 3288637449)) (node (lf 1728595) (lf 6272640657369000624136) (lf 1728595) (lf 1728595)) (node (lf 3244321) (lf 972886378143219782) (lf 3244321) (lf 3244321)) (lf 8486367050803601473564)))) (node (node (node (node (lf 1335435) (lf 8486484144393913319452) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1103483072902791176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530437) (lf 792708308187611144) (lf 119311307530437) (lf 119311307530437)) (lf 3211569)) (node (node (lf 1302663) (lf 8043645206227906461748) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 1130525562327777302) (lf 3959857203) (lf 3959857203)) (node (lf 12913288357382577569822) (lf 8191237151226128269324) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3359091)) (node (node (lf 5973155873) (lf 963875879145504832) (lf 5973155873) (lf 5973155873)) (node (lf 105015911211163) (lf 1130522265135022122) (lf 105015911211163) (lf 105015911211163)) (node (lf 69826438324327) (lf 6493992586751244533782) (lf 69826438324327) (lf 69826438324327)) (lf 102263642112058)) (node (node (lf 12013838499) (lf 1117012562409111628) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 8191020976244990836744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007277) (lf 6789167522324991524902) (lf 2007277) (lf 2007277)) (lf 125353654730852))) (node (node (node (lf 13221568645) (lf 7822230229749414133804) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458380) (lf 1130488178260787212) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311441748119) (lf 7969885227341442498568) (lf 119311441748119) (lf 119311441748119)) (lf 3178821)) (node (node (lf 14161191059) (lf 98964502839348) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112755220) (lf 1130534358689366042) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1876069) (lf 7231817312605183361044) (lf 1876069) (lf 1876069)) (lf 864776894657298439)) (node (node (lf 102815008792731) (lf 8412670166292385923136) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 134702523285560) (lf 12953575583) (lf 12953575583)) (node (lf 811091) (lf 738675003700281370) (lf 811091) (lf 811091)) (lf 9328754760)) (node (node (lf 125906229436579) (lf 9150621005030519259220) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 693629111553441800) (lf 57730333745161) (lf 57730333745161)) (node (lf 3514795) (lf 7010555475006696325162) (lf 3514795) (lf 3514795)) (lf 7084324429206577840156))) (node (node (node (lf 1122313) (lf 864785694911365164) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1130493676355878932) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (lf 3539277)) (node (node (lf 99516339626117) (lf 1116991671688314932) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577405079) (lf 138004682096672) (lf 16577405079) (lf 16577405079)) (node (lf 61029942616135) (lf 7231862348601457147924) (lf 61029942616135) (lf 61029942616135)) (lf 981879286095626284)) (node (node (lf 1279038238836817932) (lf 1026926275271098432) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 1130522267014070342) (lf 4765294659) (lf 4765294659)) (node (lf 1859795) (lf 90166933094432) (lf 1859795) (lf 1859795)) (lf 126450682920971)) (node (node (lf 1035923583015338118) (lf 1117010363788755030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14631395466) (lf 74773770272776) (lf 14631395466) (lf 14631395466)) (node (lf 3408153) (lf 909828286778523704) (lf 3408153) (lf 3408153)) (lf 8486313007608072929308))) (node (node (node (lf 1663115) (lf 8486484153190006341676) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 134700240994326) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275530) (lf 909804095509102604) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3514795)) (node (node (lf 1543675913) (lf 954865384040333370) (lf 1543675913) (lf 1543675913)) (node (lf 8120639541) (lf 1103483074916057126) (lf 8120639541) (lf 8120639541)) (node (lf 8121032807) (lf 7453376399873705295892) (lf 8121032807) (lf 8121032807)) (lf 98963160465419)) (node (node (lf 6375858207) (lf 117656200593480) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 5534653800828964536328) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712130775) (lf 7305658340891777351716) (lf 16712130775) (lf 16712130775)) (lf 1035947767908483083)) (node (node (lf 7046733833) (lf 136347898544234) (lf 7046733833) (lf 7046733833)) (node (lf 14430150867) (lf 7231871349203642138632) (lf 14430150867) (lf 14430150867)) (node (lf 3227943) (lf 1071975465952804952) (lf 3227943) (lf 3227943)) (lf 963856087936204828))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85769021128732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786177097736) (lf 1103464381204840456) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14430134467) (lf 8781397851398063046664) (lf 14430134467) (lf 14430134467)) (lf 3522857)) (node (node (lf 81000834017446539126980612) (lf 1026915281496997932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1130496975025029142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120410684874907) (lf 738667311682322444) (lf 120410684874907) (lf 120410684874907)) (lf 3506533)) (node (node (lf 5972959255) (lf 981886981804605498) (lf 5972959255) (lf 5972959255)) (node (lf 16711622837) (lf 1130522264866586662) (lf 16711622837) (lf 16711622837)) (node (lf 8121032777) (lf 909808495569223700) (lf 8121032777) (lf 8121032777)) (lf 98965375664180)) (node (node (lf 14966579351) (lf 1117018059967332424) (lf 14966579351) (lf 14966579351)) (node (lf 125358554259650) (lf 5682263782215928414216) (lf 125358554259650) (lf 125358554259650)) (node (lf 2039929) (lf 7010555471708161441828) (lf 2039929) (lf 2039929)) (lf 1117012562409111563))) (node (node (node (lf 7158066364012550996100) (lf 9150611967044938924060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 1103490769484300296) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1098997070630109332) (lf 7969822176946659196936) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3473717)) (node (node (lf 2214731789) (lf 864790092957876276) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 1130493676758532122) (lf 1532083) (lf 1532083)) (node (lf 1827033) (lf 6493929535256949604372) (lf 1827033) (lf 1827033)) (lf 3506553)) (node (node (lf 32437673631771) (lf 1116998268757803072) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 1130507971886301232) (lf 1564735) (lf 1564735)) (node (lf 13503584176538181550126) (lf 7969759134248457289750) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1026926277485690944)) (node (node (lf 12013887651) (lf 1117019159478976588) (lf 12013887651) (lf 12013887651)) (node (lf 126458200121478) (lf 6124994647185017716744) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438225983) (lf 7010591501604692099110) (lf 69826438225983) (lf 69826438225983)) (lf 126452293746699))) (node (node (node (lf 13221666949) (lf 9150395803058917769260) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1130500272888872972) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415255) (lf 909801898499457032) (lf 135804250415255) (lf 135804250415255)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 954862085505450036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 138000520839200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1603336999258325028) (lf 693635713455046676) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 981870490002604060)) (node (node (lf 6862900449933387776138) (lf 8043744292016778559552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 1130514569895690302) (lf 35738356162593) (lf 35738356162593)) (node (lf 2056437) (lf 909811792090497050) (lf 2056437) (lf 2056437)) (lf 126453166161992)) (node (node (lf 810742502000967812) (lf 981902373625217110) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033081294923) (lf 7010456377123196321800) (lf 50033081294923) (lf 50033081294923)) (node (lf 3162383) (lf 972870984980430890) (lf 3162383) (lf 3162383)) (lf 8043555121041219354652))) (node (node (node (lf 9195012228) (lf 1116987273641525292) (lf 9195012228) (lf 9195012228)) (node (lf 3154468903) (lf 1130504671472320532) (lf 3154468903) (lf 3154468903)) (node (lf 8120901719) (lf 6051225687487578062860) (lf 8120901719) (lf 8120901719)) (lf 3490133)) (node (node (lf 954848892909928580) (lf 7822284280641524072506) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107989974287270054) (lf 1130507971080994852) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 131407143297191) (lf 6789149498030877360148) (lf 131407143297191) (lf 131407143297191)) (lf 94567328989228)) (node (node (lf 86321998758028) (lf 1116998268758081600) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 1130522267282505802) (lf 14161584323) (lf 14161584323)) (node (lf 2007269) (lf 972878680487821344) (lf 2007269) (lf 2007269)) (lf 1026937272333533268)) (node (node (lf 3825606695) (lf 1035947769519194202) (lf 3825606695) (lf 3825606695)) (node (lf 1495237412451287052) (lf 7010501413119470108680) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3244315) (lf 891817186803892286) (lf 3244315) (lf 3244315)) (lf 8043618171436002656284)))) (node (node (node (node (lf 1335429) (lf 8412670146501176623132) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 137997836353544) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043744303020015894674) (lf 7453250292487068925960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3309867)) (node (node (lf 94567463469188) (lf 1116987274044571692) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288702993) (lf 1130507970141470742) (lf 3288702993) (lf 3288702993)) (node (lf 1126020317460381850) (lf 7010510422517748121612) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457387)) (node (node (lf 2214764553) (lf 9150620990736868098106) (lf 2214764553) (lf 2214764553)) (node (lf 1531963) (lf 1130534359494672422) (lf 1531963) (lf 1531963)) (node (lf 1630363545428901930) (lf 747680004065984534) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 981886982408585274)) (node (node (lf 4362346513) (lf 136347495776328) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 6493920521460625080328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905708437720) (lf 8781442902787499622436) (lf 136905708437720) (lf 136905708437720)) (lf 1035953265466703883))) (node (node (node (lf 4630585349) (lf 1035913684658733084) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1130522262853320712) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 7305766411889671651336) (lf 52232775721031) (lf 52232775721031)) (lf 3473723)) (node (node (lf 3288604689) (lf 98964502806580) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1130504671874973722) (lf 12550824083) (lf 12550824083)) (node (lf 7181492323) (lf 7969669061156398088212) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 50031738724379) (lf 981890277923455040) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 1130522265537675312) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16040960177) (lf 828744801788035094) (lf 16040960177) (lf 16040960177)) (lf 1116998268757737483)) (node (node (lf 29140078338083) (lf 8486466160781729382484) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 7010438362724686807048) (lf 40136939708425) (lf 40136939708425)) (node (lf 991297) (lf 7969822193439333613606) (lf 991297) (lf 991297)) (lf 136348770959466))) (node (node (node (lf 188423) (lf 837764095804915756) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1130514566540247052) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 1071931485487693832) (lf 122609976533143) (lf 122609976533143)) (lf 3244363)) (node (node (lf 5704491029) (lf 981883683269722164) (lf 5704491029) (lf 5704491029)) (node (lf 12416606375) (lf 134703328296992) (lf 12416606375) (lf 12416606375)) (node (lf 130307497435301) (lf 792714901499150356) (lf 130307497435301) (lf 130307497435301)) (lf 85771235967004)) (node (node (lf 8043618172539877081226) (lf 9150548936441364922432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389105) (lf 1130534361105285182) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056439) (lf 6789149501329412243482) (lf 2056439) (lf 2056439)) (lf 136348770959432)) (node (node (lf 8412526040113556504708) (lf 9150611998930776129622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 8191047997842755108872) (lf 58829979639883) (lf 58829979639883)) (node (lf 3293455) (lf 855785091249979448) (lf 3293455) (lf 3293455)) (lf 774704906270769180))) (node (node (node (lf 106507) (lf 1116987273641558060) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1130514567077117972) (lf 7449468967) (lf 7449468967)) (node (lf 14564384981) (lf 7305604284502109274124) (lf 14564384981) (lf 14564384981)) (lf 3440987)) (node (node (lf 954862087519248516) (lf 9150449853951027707962) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107989973884518550) (lf 1130514568150859812) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1071983720075411622) (lf 7231889370199221420052) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 98961147199499)) (node (node (lf 2214846487) (lf 8456339528) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 134704670769240) (lf 15235342531) (lf 15235342531)) (node (lf 8523817079) (lf 999906875724562464) (lf 8523817079) (lf 8523817079)) (lf 1117009265149542484)) (node (node (lf 7046897703) (lf 9150621013826612281444) (lf 7046897703) (lf 7046897703)) (node (lf 6375989319) (lf 7969732104954111623176) (lf 6375989319) (lf 6375989319)) (node (lf 3522845) (lf 972885278631592004) (lf 3522845) (lf 3522845)) (lf 7822284264148849655836)))) (node (node (node (node (lf 1335431) (lf 8043744272225569259548) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1130496974085505032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544182333624451366932) (lf 7010555456314998652936) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3457325)) (node (node (lf 81605370723245044590002182) (lf 864790089602433076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 1130514567211335702) (lf 12953460909) (lf 12953460909)) (node (lf 69825364451415) (lf 7453250294686092181516) (lf 69825364451415) (lf 69825364451415)) (lf 3309935)) (node (node (lf 5972860937) (lf 1116994970625966138) (lf 5972860937) (lf 5972860937)) (node (lf 1414164371814629402) (lf 1130511270018580522) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1941677) (lf 972859988789952534) (lf 1941677) (lf 1941677)) (lf 102263910383674)) (node (node (lf 2886000675) (lf 116556688949324) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 7305577260705321746440) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056411) (lf 891802893152731172) (lf 2056411) (lf 2056411)) (lf 1117018059967332363))) (node (node (node (lf 9463472261) (lf 7084360466799689891884) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1130534357481406472) (lf 26941055082509) (lf 26941055082509)) (node (lf 65427317907527) (lf 8191237149027105013768) (lf 65427317907527) (lf 65427317907527)) (lf 3309887)) (node (node (lf 10134659219) (lf 1035926877187440692) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869908) (lf 1130514567479771162) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15504007363) (lf 6125012668180596998164) (lf 15504007363) (lf 15504007363)) (lf 774704907143184412)) (node (node (lf 85232590957989897477251082) (lf 105561572606016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 1130534360165761072) (lf 106115691405487) (lf 106115691405487)) (node (lf 974947) (lf 882787997316579350) (lf 974947) (lf 974947)) (lf 105561572507659)) (node (node (lf 55528894341157) (lf 981901275455766612) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 7969669054559328321544) (lf 57730333745221) (lf 57730333745221)) (node (lf 3293443) (lf 909818391173873702) (lf 3293443) (lf 3293443)) (lf 136348771008632))) (node (node (node (lf 1237127) (lf 8412580083304722071596) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 1130488178797658132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076770979996205891734) (lf 6124985642184786214924) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440973)) (node (node (lf 99516339626131) (lf 1026919679543509044) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577454265) (lf 138003608223776) (lf 16577454265) (lf 16577454265)) (node (lf 9003074083391570215076) (lf 909808493555613716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 837764098019508268)) (node (node (lf 15944730714125) (lf 9150566950839874437184) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 134703328591940) (lf 106115624272048) (lf 106115624272048)) (node (lf 2056419) (lf 828747000811290650) (lf 2056419) (lf 2056419)) (lf 125353386082380)) (node (node (lf 11745419427) (lf 1035945570495938646) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385788735498) (lf 882780298318970888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3227927) (lf 7969885253729721565240) (lf 3227927) (lf 3227927)) (lf 7822230220953321111580))) (node (node (node (lf 1155211) (lf 8043744281021662281772) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 137998642249748) (lf 12819243183) (lf 12819243183)) (node (lf 136354006221012) (lf 765688905285763084) (lf 136354006221012) (lf 136354006221012)) (lf 3162463)) (node (node (lf 14429708439) (lf 102263037689914) (lf 14429708439) (lf 14429708439)) (node (lf 66524816023605) (lf 1130534359360454692) (lf 66524816023605) (lf 66524816023605)) (node (lf 66527500755045) (lf 855765300040679444) (lf 66527500755045) (lf 66527500755045)) (lf 1026919677798285323)) (node (node (lf 4228112411) (lf 1117009263874179144) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1130534363252768862) (lf 1613893) (lf 1613893)) (node (lf 8523800663) (lf 6272640672762163413028) (lf 8523800663) (lf 8523800663)) (lf 1117010364661170262)) (node (node (lf 7046832165) (lf 1117018060370149476) (lf 7046832165) (lf 7046832165)) (node (lf 5839167571) (lf 6494001586253917896712) (lf 5839167571) (lf 5839167571)) (node (lf 3277089) (lf 999907975907491910) (lf 3277089) (lf 3277089)) (lf 864776897476165660)))) (node (node (node (node (lf 1597579) (lf 981870487788011548) (lf 1597579) (lf 1597579)) (node (lf 96218878664867) (lf 1130504670667014152) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311307530389) (lf 8781442887394336833544) (lf 119311307530389) (lf 119311307530389)) (lf 3309873)) (node (node (lf 1433735) (lf 8412580087702768582708) (lf 1433735) (lf 1433735)) (node (lf 1482931) (lf 134700241584150) (lf 1482931) (lf 1482931)) (node (lf 12913288357382309134366) (lf 891789699013197836) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3424627)) (node (node (lf 5973155849) (lf 981890277923422272) (lf 5973155849) (lf 5973155849)) (node (lf 1126004372998078634) (lf 1130525563669954602) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69826438324303) (lf 7969732112650693017622) (lf 69826438324303) (lf 69826438324303)) (lf 102263910547514)) (node (node (lf 15235063971) (lf 119855223881804) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 666607518621007880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16779215084) (lf 765703203097755686) (lf 16779215084) (lf 16779215084)) (lf 126450951569419))) (node (node (node (lf 10000375941) (lf 7896017206044386557996) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 137998104789004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 122610110881991) (lf 8191246156226359771144) (lf 122610110881991) (lf 122610110881991)) (lf 3162439)) (node (node (lf 10403111059) (lf 8043735278220454035508) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 134701180551200) (lf 99517816152213) (lf 99517816152213)) (node (lf 57731139018789) (lf 7305604288900155785236) (lf 57731139018789) (lf 57731139018789)) (lf 864776899690758172)) (node (node (lf 120407194837147) (lf 8486457142587358347328) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 138001058168888) (lf 12819325103) (lf 12819325103)) (node (lf 811059) (lf 747682203089240090) (lf 811059) (lf 811059)) (lf 119856096297032)) (node (node (lf 99517413499013) (lf 1035944470984310868) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527523827993837576) (lf 6051225685288554807304) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 3178765) (lf 828755796904312874) (lf 3178765) (lf 3178765)) (lf 774704902646890524))) (node (node (node (lf 139273) (lf 94563100852268) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 1130494775867523092) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 7305577262904345001996) (lf 48934106603593) (lf 48934106603593)) (lf 3375445)) (node (node (lf 117108525670533) (lf 98964503085108) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819259543) (lf 1130494776941264932) (lf 12819259543) (lf 12819259543)) (node (lf 61029942616103) (lf 7453223277486374420500) (lf 61029942616103) (lf 61029942616103)) (lf 1026915279751708683)) (node (node (lf 86322065875085) (lf 9150611986836148224064) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1130525565549002822) (lf 5033730115) (lf 5033730115)) (node (lf 1859763) (lf 792724797103849504) (lf 1859763) (lf 1859763)) (lf 7114162187)) (node (node (lf 3288653861) (lf 9150612001129799385178) (lf 3288653861) (lf 3288653861)) (node (lf 119860392116362) (lf 6125057697579801018376) (lf 119860392116362) (lf 119860392116362)) (node (lf 3490073) (lf 972878681561825336) (lf 3490073) (lf 3490073)) (lf 810733701947621404))) (node (node (node (lf 1155085) (lf 9150566939844758159404) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 137998775877654) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275482) (lf 6272631652368769122316) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375461)) (node (node (lf 3825393685) (lf 8043744288718243676218) (lf 3825393685) (lf 3825393685)) (node (lf 532537) (lf 1130504672680280102) (lf 532537) (lf 532537)) (node (lf 7047274569) (lf 7969885233938512265236) (lf 7047274569) (lf 7047274569)) (lf 98965375500340)) (node (node (lf 10671579287) (lf 1117012562409111624) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 5682227753418909384712) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040055) (lf 7453232293481722200100) (lf 2040055) (lf 2040055)) (lf 1035947770391609434)) (node (node (lf 3825606665) (lf 1103458883646619656) (lf 3825606665) (lf 3825606665)) (node (lf 14698586323) (lf 7305658325498614562824) (lf 14698586323) (lf 14698586323)) (lf 3260711) (lf 981870486714122268))))))
set_option maxRecDepth 524288 in
private def p26852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aae5268b2514a139a626185431cd219fa754c5a113d53a9e020808a8bf717ec752c6ad0c153a8e0b68155012e0214750c5c70d5616fa74fc0571d3b0194323c0370072059a2e8c3ed07e22d622ddc647012e16ec2e84e9b8b96025a74cc6a10c853a5e028805316053a565958e9389c60d841cf4e9180ee3a362cb83dc9caf0d8421c839e964b165c22784a49627165c1f683f114cf2cb470d8b2a949314241b0847b07ad1ef603c8e568697386c5af41f383e639f40e882d306962c4c56282e3020a2a1a1a5c1f305a639f414080590b322c941ac834305c606040b28a4906962a345658e8d01f6018c01c8a66869708cc7488a7f14f60d2c0aa87bc9d2303fc0828a591ce63a42524ca49147e041451d45b98b72025a744c063007200ec52e4b2585a62c92725c07d01452c965928ac705c6041454441f385a607cc72581851d113a460848a0e9d1f1a842eb4e8d9596040c50f4e8b8bae1a842e54e898082016474480630c3f187c50f820114693a265638a89020a2c92725c2810b32392a30fc1ff04062cfa2dcc5cf052216e430f4e878aae153c27581dc9d0b142454b4e8380e201cc55541f3850216640f98e829cbb147442141f380b2061472e82d31cbe07ca72ec05915062b0407d810314ba284c01f80629cb700dc02c80629c8f1a542f441f383e6286c0fc8b2483e707d40f98a1e968316640d0822c886310c41698b4105c63974551443188622bdc72d8b0f03c628dc2ffc0371c1910c672d84310496010459b8e47013a3a1458781e90bfd3a16723818515462b74169810516813a0e1a18e8185a60d62736c28105d5391e56e8e47013e3a047368a369d03391c1408b0f1cb610c41258e7183d22cda736ce6d1cb5391e72d8431049601042cc834306b239c47234e5b8862166c72d807b01323a0c12c4e5b88622b742cd8e5b04b23a0c0c28aa3020603ec7404e83886239f456e82770b320d0c1a78b4102220464740ca79146e01147064e7f8d5a179272dca53086239f456e80a71cb609dc037822f0b32165c121822d15ee008401281a100662c3c7358abd02aa020c2df85b10bc639fc1a18189030a0f7c5bb8aa316da02d423d81349cff2bdc2188e7d069e07845a04e7d8b36166412b825b00f609f473c4e7b84b639e60cd822c9cef179473ac6ad0b9110c62188add10ee2d04088811914f228dc739c03900c5398e2cc807700f2059436782110d75052e03c814a9ca7394c0aa807714a521de2ad854f00ae016417544318862015451b8e7115b910c67318431166e0d3c14c443183a22c8c43b84309ce30b54737c103154539b602080629cd706047214e6383a22c8c2188277166e21de1188af70466294c16a8aa300822b7408185ff80c628da2ecc5d90d2a17fa218c8771cc60c1443b8e63069e2cdc21881c915ee077c1698b0e9cc710c45a08e6303922bdc0fd8b789cc72d04218855b0a8e0b0c16280450396066458781ed1c8d21de43b85991cd60d0a43bce6310ed39ae04f828104ee2c3c59b81e903be28dc57b8e558076018a43bc5970dba15642a78189030a06045bb8aa31caa2db470d8b6508b610e443b4e698d661a720e8c59900f60742733c07d07bd39962dc86009cc7165c04c818903022ddc55e8e6188f60f745b64e5f806e018a72ec10515b9395e2cc85971cad074613e82288393072400781d09cb705ac2cc859702da05bc55e8aa31cb301e472bc0bf029d395655e8add1ca6165c23d87c702ca058c01f808e9ca705440a9815514f2294c728c03f0115393e2cb83ef07d6163e5b28e1b16d910c62188a3700aa392403444318b1e10c42cd85570a9e151c26984d10b22012416a83071546071c01080fd14f2108c0754e4d80b20a040cc81dc9c970d641a14e498b36155c2a3803b007a135a2c7c59b0aae151c26984d10b1e39242d588689c9301247238b790aae153c1da8b651c2213b416982e316820424551458f8aae151c2cd84d309a201245bc854f10ce383427f8a371112081427682d3168110c62cd85570a9e151c5b9843109a613442c78b790092219c1de8e479c1a28da722c011004a071a2c5c03d1c1910c65b9843105aa162a721c5990b2e21ee03c814e8863390c5b9859b0ab2155c2a78547154613445bc84ed0862384422b44318b2e21ec2188b770312129243dc4fd10f5390e5b982d30b172d042c58b789c830a142954e359c6a18b271fc56908e2164a0d1c1a3034a158a311c6af0c4538f62b5829f058938ee2bf85650612164a71cc19d004d38de02081ca9c6b1acc3104e3387f2105234fc69f0a85198e35286628bbf15942c845bd8b7a177a718c65f0cd71acc3354e2f8aca163a716c59906420c8c15682268c4b1a943124e2b86aa38a614a80a29c4f0fec23f4e2584f6089a711c45f1c430fdc2094e1f801a008c1c44e1d8642067c03d819b04fa089a70dc07d06d60f7a192c0e5004207320cfc599064906760ce819f0ac5114e2c08453074b016c1d24e1980b60e8a70bc2c101c9103e05e840e8cef1aac33b4e15816e039a2cac5650b29116622c855308a5384e515847b14610f6603e836507b1384602d83630749383e02a83a49c1b01540324e0b838a06f40134e09879a143a703c6a30d031abc3404e05879a120a701c5610a96037416246b18d661ac2700c0c5029137fe2008403004d) (q (ReplayFast.packedGroup 6 0x7c459a4e17808a385a783c0a1013216640c981971e0d2d262538b489e9b00a47a64f5189b614aa7a6c15501053d1e5918f2b15ed3ca62958b36904b3d1c7948f55014202642cb8f2d1eba2d0441283eb07e60fbc727852b09ce0f745ac4b4180e601bc03a8a59948a3a4458d48259e5a3ca47a68f2903021ef40b58099009a165c2cc8f51021220940818acb159a3d7c52c8269005202e404b814d0b8e054435585bf010608bc11a8b4115813d4602e80ab1d6e02947a88ac69ec309a412f8b269ebf28fc77d8a589ea304942a380ab147e3a447a88ad2968306645a08ee49ebb3ca40c18f449eb702841f483ed16be2ddc7acc4e70a553d5e2848b689eab040c5614ebd8b2e3af27a9c27116453d46284853115b93d3e0818ad29e9b040c5624f4b82062b727a4c3af07353cee26d81dc9e531ef479487bd03062a7479d8181151e3d1c5428f2d150e09a453f80ab02d6013403980970b9e19ec34b80a1013a3d24541819903ba136c7a5853115453d2e2d385269e931ef40fe8aa09e8f06043de855b0a9e074c1774f4582062b5a7a1c3f31c9d3d065698e1b15a13cfe34a86349e7b2b147958ac09e77165c1f583ef152e386c54a4e8f82062b3273cce8f0bcd39d600380971cea16ca307c67b0c1d2b8e2cc8ae3162201ec73c4f2b83363caa79cc3df16593cde0cd82569e6b09cc57c4f3380ee166412282289d433a8404b4f318082091c0cd81c69cef0c4c04b8e7702653cbe5888313164d3cb603d85f89e57166403d82430455209607e882495ab0b4c1aa4a9b95aa2a6a791c31302653c7e05580a5158e2b042c88a3e9e370c4c10b4f178b320604788c27706853be603982169d3b3c8404b4e499c8602e40b44b4180f2165c2cc800d008a01047924a5784e608b22fcc5991e61151e03487bd00f2165c2ad854f0b32151c1a28a57014205ac0c0818305de2d0402f8e490f623a74087810314aa3c4c54380b904d2053419881510c6e19ec2fc81909d3b013403c8acd15ae2b1413483310c6e19ec2e7809707d63a345694e498302060c7248acd1e462b5a724c7bd0302060c0818f1b1e25295e44880688c1b1a5430648919c8602e43de8ef914aa20960878a7e8a8f01a43de855b0a9e16642a382e905d6060414083428a8f01a402e87bd00f2151c2ad85570a9e166c56a8a9b104a295c087810314aa3c444488a8894af1ef402e8ad5153601e42a3855b0aae153c2cd8ac714fe03f452c8eeb11233bec05c82ef04ea2d0414c825903320b0402281cd01d6108c268482584062b6c0818aa080d301a452b8ec10567282c44882b305b22092448cf1f14f520965578811840a2aea2e2c60f0cf617123efc24b0531164603b824b1d4d01a60348aa71e5e3bdc50542b3955207c455d40698b220acc55780691416078c55482d901fa29ea034c0c90a8e156402a87df102210a401e80688fbf015474e45918a8e03242ad81ad05921f7c2cc889111be228c2c8832915620b4c55481e515751f7e0648f2b1e5a0c2441288dd0fbe3c5c55d48259e5e282c06480cd0fbe2a9c0da805502c6018c72488248fbf3cbc50580c91e561f7a798c1a104f608b23efc7df1c193cbe0878aa48fbf03242a385590092010421481671022230c06787de9023033406888109e5b03247958aaf05f2164655785470a9e0c0c2c888dc9e57151c2ad830505893c6e54e85a71e362a8a2dbc60f000e19ec2db46058d361812794ca8904062a82793c00d006e3c960b4814c9e47169c78d8adc9e431a542e64ad595aa29fc08d8a0895ab042c0838a0e95372a6c56a8103145d3c7e0818aa49e3b02747394f1b8a620d5278cc1f7157519b6357866c9e2f151c2ab859b0a06134c4694f158b9e025a789cab10f7a2a3a788ca7b1dd62952787ca8d0f7a2aba330c6af0cc13c3614e82b69e170a7418b4f0987be2d1a783c22d16293c1614e82b49e072d1c1f68b4e9dff01e42cc8efe9e0316ac46e4eff845608a401080a11c853bf62d789fc8f7b05fc3de4efb80f2165c2cc80b902be053277cc10301fa2962765caab0a122ada586c28903e63b2c0f3820116193b2e14481f31d962bfc0f58b3e9def00ec7064ef59c26282a779c0b51d153bc612f826115f13bb60818a169d973b2c77682d31d822854777c20316193af61f783eb1d793bb616a82d3150a2b0c07d8a5e9dd702e47354edb83323b92728c0991ca128e676d8eeb1472054c51e4eeb82b2055452b4edb94b22a940ab8a3e9d973b6c706803900763b2c16a81df14ba03ec5414ee981f62812773ced315893b9616081c69d673acc53d816d14fd3b8e1448ee09d9b025c73a860a8c131aac3044eb19d9a3ac45224ee18b3614d276fc05500d53b761f680551d76397c5274edb83d207ac51a4ed982062a5a76bc10315293b562cb8b1b1c362c62769c103150d3b460cb84e303a917f635085fc9d9f077c0f48a129d9b08dc1198ae09d9700ec0ef8ac09d93165c5158e1b14513b0e16a8ec29d8f025c2e385b18b623b162f881909d8707cc5428ac3020603ec50a8a5f1d8301547394ebf8b2e0fb41f88ebd960a386c5814e8b809e025c74580f28c5b1acc3164ebb8b2e3ae603e83dc9d6f02bc0568a0e9d6b259c2d589689d6705bc0ba8aa49d6308c45204eaf960a138c5ac45c18d5a1702756c59715522adc2718e1b1569) (ReplayFast.packedGroup 6 0x155c2a7818b08621474275890095b73b4c5248e871cde3cf44128aa11e5a3a0c0b5804d15262b6c04b8f830726165c2a7855908b6062c7be843095b72924743882515423cb4741816b0b921ab42f28135016a2a3c56d8a7e952729247438e6f1e7a20945508f2d1d0605ac0268a93012e3cec7c1c1891f032c541358b4e9e772a84796882503162b2e218826b1dcd2a4e7438a93092606247278f6295272924550882503160b4c5658103149239bc55080a1013a02642cb8a9d08f62a5c1ef8f3b06ca2a4a524ce871cde3cf44128aa11e5a3a0c0b5804d01e2061458b8b15169e09ac04b85c90d5a19347bf8a49168d3dfe4128aa11e5a3a0c737816b009a3a1c79e8b4f162a09ac04b80a1013a02642cb83df1e760d945a14ed382563b4a7bec26b150e2c7c21c89c70a42272a769ced3030a2a841698a8d9596040c5464ed382a23a1c7378f3d0b7220945508f2d1d0605ac0268b15169e2b34135815302aa025c5348a4b0b92164472886ad15ce08bc2d9860b1da53db67378f3d15422094050809d0132165c7bc83df1e760d945594f658b4e1272541ca8714762a0c7288e8d832a3d92743c82515423cb47418e6f02d6013479e8f49012e173434a86791d1a3de47438b2316363db45624e879e7a3a347bc882515423cb47418e6f02d601347a480970b921ab430583131d0e085c1178f7c9d0f3cf45508393014202740c98e869efb3cf47468f79062620945508f2d1d0639bc0b5804d1e92025c2e686950c6a16e40508299068a0cb27bdc34505313de65508f2d104a3dde2a38f739d962af21ebc50907ad3db67308f6b9ee62c7a730caa11e5a39827a9c5970b4e11ec4114f4984d23d4a746c0991d193cee2e586a10c860d6c012804d075e3cec1cd4e6f9e7a0fc41f78b77030e39bc56e4f3d8a6216e279cc2d3030a2b2e565810914fd3ca67b18ad695b70b4c546c119151916e62dc8adb164e0614563810315112b6e55085b9014202642cb8adb16262cdc7ac8b2b07d20f745964adb95423cb42dc8b11104a2ab418980a10b2e166456d8b2b1c362cb47ac8b3707a314242d18914800b09a41898003000a04e41e8821c95b720945508f2d1d0616e4588826902d6013404b85cb0d42190c04c8597166a0ed456d839b06b60d8479c4adb8142136c26e8f288b7316e41018ada9e13386c5b44edb8b5a27aa769caa11e5a2c544128e83013201342cb802d032a001c10c835b0a123c22730c1871da516e62cd85b90a6917462e88b6507d22db258bcb4b030e2a3a2dccb170b7208bc730823104663b6a776c5c7012d3b6e55081191db6061c16c8b3a9db7040c087811914762a0c52a8a8d00823b6a730caa1162e3cb402e8b1f030e3bb454345b995423cb42dc861f84062c822dcc59b15423cb473082571d22028429584e7162e2094741816b009a097c30f81891c9e3cf41a38ab5156e0fa42dc4f3d84be166c5508f2d1cc2095c7488b17104a3a0c0b5804d0b2e16641aa8e4f068e0c4c2dc88e911da0f3c777c20316d539865508b171e5a20942cc8b0d06aa393c1018abb10962c82727cb4b030e2d560818a8e90970d1c189884a962f124c30f4af39ec2098c58a461f9542209402e861f05b20b4c0c54aa195e62a847778afa954314c45504af7815a14c45634af3954207a40f8853116692a962cb83eb07de2d1c70d8b4495432a840c28aa515c72b8c137827116012b8e587826d169d2a965528aa1030a3dac05080990b322b8c5878add169e2ddc5798b23045a066c0f18af695e7209455e807102d6013472780970b921ab430585e50132165c1898197042e08bc7298e61026d2b8e5528aa1030a3dac412859715c62c245a58ab915e62c7c1898b1707da0fc41a5c34b16d12c5e5798b1f032e209455c807102d602640268597012e17242e586ad0d42182c321821d0a122da470d83df16be0d6c1b284e31e922d52579c0a101321664116819b03c62bca571caa5154206140b5804d0b2e0fcc79e83551eda3ddc03880970b961a843218b1715c62b0c5808b0515f6169c7bc4ae3814207a40f18ae29ef30d1c23d89589eef20947ba4f6d9e7a20947b68f75955207a45564f3d87e62a94412816b013201342cb8f3d0a8e2aa47ba8e8315563b2c04b85091c360f7c2e58ead156a0d6c1b286a11566190c7a44f75904a3d3679581e3154d3cf67b68f4d1586078c79e4f4d87e62a940b5804d00e2025c2e586a10c863db458b85cd0d2a19e42e386ab0b7e2a840c280a1013216647bb85a71eea11ec58d82291e6608bc7a68a4e9eef01c405080990b322c541148f33045e3d345254f7582d612727b9c5a708f612727b8c597162a2c6c2d3847b13cd2c5e0508099009a165c2cc83c507be00941ad8365045a2c5c57c8f711da93db61f98aa502d6013403880970b9a1a5431a8aa1030a02642cb83dd1ed93dc62718f489edb05ac2cb8f5506923db45a343498b4e0c4c1a4832e9eab165c2cc8f5515993dbe2848902954b2a840c28f6b104a02842cb8599015602b40528aa5159a2b5c56e8ac7147e3ccc7488ac51eab2b4c189850908f6240a550cf5515422a127b6c47b1d5314247544aa183e22a827b5c18703123da62ad854f05dd3d062cb83ed07e23d027b3c50916293d8e0c48acc9eab3d540818f629ecb08bc10b4f6383e22b6a7afc1e91ebb))) (q (q (ReplayFast.packedGroup 6 0x2c241698b3b02322b5a57bc34907970f2c016859904ee0d0c1a781ed167504b657b834916ee04b479683d1163d04b657b834916ee0fb40388177009a09c404b85c90d5a182c584812d163e14241898197043904b61a48b0915ee2ddc1f6807102ee01341388097025a0f2e0f48b30825b01ec2e486ad0b66171c35585bf069201c4026859904e63ccc114822d14a208bc0c98029010e020c1e5812d000d2ce6561811915fd292603e859714911c7638e8096949329241ef452788622d3a043c029010d0d262cb8eb908f60d242938b47050209dc728452795ee11ec5b6852716360d2412e8f4302f201c40268b3900be025a59cc5a7062605e438ec5cd0d2a18d4199452795ee3d0c038817906920974026847b04e62cb4056809b0bf22c145b6827d168e169c29384df16d5149e04b85cf0cf61a5c293434995ee11ec5b68f4302f201c4016804d1d1a2c6c135871d168e3b4c04b85cd0d2a18d459c83488e3b2c6c2cc83130b4e1c7c38e80a29da702ac5694e8f89ba2daa488cb6d0aae153c2cc89109d1b11ec746491189ea3abc4884349805a16645828349168e3a3c1a1434984d605e41a48ad29d1b166403d8e8c96730b8c1698aed02122ce2747c1ed03d22ce41a78b2c9d1b17e41168b050336078c5774b7583d22c2257bcaf70a622cc41018b749d0f080c5a64e85960639be0f48b2a9ca707a457c4e51965a07a45824af788f63aec565c5311dde2cb2560c59900f62a86116801715192a4e5278257109708cc4254a8d80f6028a541c42d01f129ce75080829493006405148f98b3201ec13f822d004a165c1ef48258aae153c03d85f904fe086e278852a805b209410d80ad014a00b45568a3d1d2214c47bc45b79eb214c459540938a622c42016c21b01562a8479c821b0156029451f8e9115a62a847968ac514922b7428485970b322b34016831312060f2c47c402d843602ac0528a3f1d222b4c5508f2d158a292456e8509015a2b1c04988251d06156c2a78acd1eaa0c4c56b818714fe02d40168f1f1582058c0cc824b00823b94174402d809a00b40ca85b70439292610d80ab15ed086e55088250142165c524821b156a386c7ac8f788b730c4c09c421b843629244128aa11e5a3a0c0b580a1009a165c2cc8a8d0312061c5418acb0b7229cc70d8a931ca2179435685c91ca6025a728c135026e02d41898a8e8b732b2c54681870312086c2cb85991ca216e45268e1b1ca7393c7818313120e240c28f8f4a949b3aec2e845b99ca22b2c0508aa114922a340c48a83030e086c2dc88251e5a3a0c0b5804d0b2e025c2e486ad0bca182c3268e53149a386c73780b502720c4c7474e6f951e2a5c00283d6949b2d141898a4c9ca32a4c5464acb81422a845468f5914e52a365248aa11e5a028479e8a8d150606145654a8d9e7a2a842dc8a491cde086c4128f2d1d0605ac02680971ca20b4c0c28a8c9ca3173434a86790b921ab4326860b0bca3a0c0b585971d0a04dc09a80031ca20c4c5a28b4f1c360f5c5a34e518b9a1a5433c8e509d0b05ac04c81511ca2394c7428acd02a605545348a4b007e0232742c5970b320c4c52689071206386c730c5a71ead394e56e8b4f1ca60c4c11781390002085a728cb15163e3d9459143d1862616641e84aed953a11ec54b432f96ee11ec2c7421b94922a840508597065e06240c38a83043629cc70d8f591c9e040c5764e4f95460fb454b4a73830e29ca54acf2d16323d6452a4a83950609a41358b451eb22d3a541cf2d162a2c647ac8f488437086c1978187031229244128aa11e5a3a0c0b580a1009a165c04b85c90d5a17943058a831c363d645498a950266000405a821d1d0a2a8a54ac32f1526062424983131c9e2b32549caa11e5a39845624a83952a2c645a280b51e45086e197818704362a4c5418aed9e822b72541ca4915060fb475d8ed8950704bc2cc858f14db0f3c1e388f894ab3b541f68b2284370cbc0c3818915423cb4549821b07ab3d247c0421b865e061c549812f02a229242dc882515423cb4741816b013201342cb80970b921ab42f2860b0c9a3a1c5268e1b14aa2b747b18ad3000a14241ea821b010208bc0488a3e94ab04bc0a881870b7220945508f2d1d06054c0aa810314aa28ec2c88a82949b0544568815302aa29b452685911ca23a345764e8795423cb4773432f865e3a1c7a28a9c9d0f0cbc2cb847b14e6386c76c8ad294e729245394a93954229240508f5914e73b5c568432f954216e45248e6f1e5a2a4c4128e8302d601342cb818515b60c4c134809714e6172435685e50c163cf40998001042e0874117832f16be2ddc70d8f56865f20945508f2d1d0605ac02680970b9a1a5431a8a490b72028423d858f0b4e3dec1974e6f8b2e14c47a18b5f1eb63c22539c15115423cb45248a93030a2b6c1348313104a3a0c0b5804d0b2e025c2e485cd0d5a1a5430586351e7a39bc5af8b7715ae386c0a9815516d229cc52885091ca208bc10d4e6f95b609a4189859708f6163c2d3832f031a2b4470d8f548b1f165c2c74adb8b2e2d145a58e1b08f62d1a549ced508f62c7a524c82515423cb4741816b009a3cf47378a49157a2aac7b6826b012d29267438f3d15423cb42cb859915b62a4c4818a4903122c545a78f7f0a122d1a524c59715b616645498903120e292479e8393104a) (ReplayFast.packedGroup 6 0x2dcc2538e4f07390016094802d0b2e1664298800516122c3c2d389070f161e3405183131e6900160bb8071009a14c457180970b9a1a5433c81290b2e166472883931c3600145468313120639844834a8d80b600b4546817702523d922c7c1551ea500160bb8071009a025c2e486ad0c9a182c2f281290b2e1664742858f0626065c00283d30e2204dc10b808102a208bc0488a529ca304a401685970aae153c2cc84f516923944271877b1202279c18985a7151b2a3458f4e518252165c2cc8b771d0a0c4c5bcc5a5120d2d8e3208b5d8d5a19325a4c5970b322d7c5b285a7120e1e2c1898b19151b09cc5464a6d9d522c521eecb0f09c22de21cec39307320e741ad83611e663abc5b6412d94962bdc58a4129805a16645368129015602b40528acd158e28fc13b834300ee0d3c78f4129825204b4016826580ba129c1328b2515350996568811b16b9086e2938285005a16641a1805d094e0d6416a8a9a825304b45368129043607cc5a4811b1599086e0948a6d025a01c4026821b0a4e0fc477982650c861a842e5809702da2b1c0f48ac284370e4c10d8b6307d2165c536863f01360a141ee8b468c7f0e4c31f421b8aae153c12e821a96c70e4c0968a6d0aae153c5b183b316920a1410d4b6382520e4c0968597005a12942168071009a2d8c04b85cb0d42190c1cc835b06c23ccc7284b6394da05b431f8285159918fe2ab854f043504a61c98597025a00b42528a6d00e201342a7855902520d2429885270ba22d641358ed3012e2d8c31f8b469da704940b68eb305c62b325b1c36104ea0164216802d009a172c3508643073e136c0ee801d1da52d667968597094a153c2ac8b150c7f129c171845682530e4c536812d00e200b40268acb0a4e0fc47918ef30c861a842e5809702da04a45698acd04ee2922094ca6d07262b2c29383f100e200b4791804d025a3bcc32186a10b96025c094813102da18fc35585bf024a16641e28b6316b201fc0148085079a05943f44ef387e20e4c2cb802d094a10b40268ef306b60d847998eaf1ce20e72799c5971ccd3c8e2cc825d04d609bc571834315f20d3c03d8f1f90ee028a779c3f10b2e00b4252842d009a0e641cf83b309c63ce2132c26504de2bea536c12d005a156c2a7832714da02ac05680a5158e28fc03b8ef31da63cf45684ef394da02ac0528a3f00ee02b45638b59062600b47698e9116c53b4e02c827501452d8e1c985570a9e166456584f515a62b745618509169d2d665628af7147d2b2e2ab854f1da529b62cb8eb9025a00b42cb8acb094a2c0c5368b59164a10fc5b18a96960f0a0c7ac4a6d960e2b2c189859914d93a3621f8a9a96cf0d1c4764b0387d2129c569811b16cd2b2e583812d005a165c5658b0307a22d645928a97094a10fc5b1c10b16cd2c0e565812d16e62c0c1418f590a622cac1018b6296e7165c01684a516ca3b6421f810b16e52c0e0968b031d1a3d7a76ccb65164a2a8a747c17700e23bca746c327005a156c2a785311e7a2d92565cb0704d201c40bb804d012e172c3508643025a00b42cb8acb07a212942168e711d1e0e72738c3b3094e2d9a565ce8d15962c1c134807102ee013404b85cb0d42190c2e486ad0c161794096802d0b2e001476c82831ce21292746ce8d1ca22c1c134807102ee013404b85cb0d42190c2e486ad0c161794096802d0b2e0014252842d07320ed41d984a716e13a3674682751db22b2e5658b6c9db32c1c134807102ee013404b85cb0d42190c2e486ad0c161794096800516393a361c985570a9e3a345b68ed384f2086a746cb0704d201c40bb804d012e172c35086430b921ab430585e5025a00b42cb8005163a129413c8e71885a3b641cc4e4f87662dca58ec02d009a165c252842d07320e7c1d984db0a563a32583cebb025a00b40498e71160e17441f68b251e9e393a583ce7104e205dc0968071005a01342cb80970b961a843218b071e5a2c6c7378b19164a2a1c252843f02162c72737cf2d06c200b40268597094a10b41cc83b31da52c1e738812d1e3e3ccc791812d1cde2c0e016859716062c9454284a5087e042c5834e6f864e00b42ad854f1cde3cf659282ee9e772cbc0858a889e4709c40bb8e5100e2013404b85cb0d42190c016859706c23c8c252842d07320ecc79cc4a7160d3c8e1b0804d012e172c3508643005a165c7914f3380f600b42cc8aa184e62a8278fc27100e205dc02680970b961a84321802d0b2e2c6c57c8f3316322c9478f8a869e6700b4026859706c23c8e271839f085a1292738c12d01262c8c03d85f9161e3a147384f1f894a02d42168e8a9db30ecc746c4a716e53a16591807b0bf22c3c0f18f46812705dc038804d1d0a3cb41418f5916323b6474686430d42172c04b826301253a162cb802d094a14c476b8e851db22c9421f8ac11ddf2c740858a869db32cec4128b1896770e4c1f48b3a9daf098c1368afa9d0b00b4298817700e2013404b85cb0d42190c7468e850b2e1294216817700e22c945608ef3150d2b0613f8ac09d1b165c01684a5085a01347468361073e0e6426d83b30a5609fc769c4a716393a361c98b3b904a2c6a096cebb02590f2e1e58b3a869309d4524412d869204b40558ad696d72c245bb85570a9e16645af84f5169f138c4864af784e63cca096c34916d204b45a58af71677)) (q (ReplayFast.packedGroup 6 0x2ac478980790461086e298802d07be3cb413a821b0ef50f7e002802d0b2e16641f8870f00fa386c1ef8ab50046053a094c5970b3201e4016814f01721ef42fc817d0b2e166403c802d029e02e43de80050a8e142409445f98b2e166403c802d029e02e43de85f887e314c45718005005a01342cb85990f4a1294216870f078a01f41ef802500460d6c7218abd15523ab41f8839f0c8a19ec3008a57000a01347688aaa8e1f00b429888910e1d1e962a785310aae0e4c27a8ae3000a00b4026859701261e941e2807d07be008c1ad83651c862acc55e8ab91d5a0ebc1f885a707361e9c32186a10b96025c0528e9114791e962a785310ab620942a78557072613d4002802d157a2aa455c877f0b4e138c03d82730f4a028a412c7bd05dd086e2cb859904351dfe0028f768ef700142a3802d157a2924765470f800a151c55e8aa91e9a3b2a30fc509150d17e655180fd14f105f60be8a968bcb1ef47b445b99646138c57c412982522a1a2dbc26d15f10d2e7898ab10b2e166403c802d0463053c05c80fd14d1086e03c814f002a028a0bec0fd14dd04e63de8a870b2e166403c802d029e02e4094c0fd14c1024e0bd817d153a1ef455c405f9602149c2cb85570a9e13d45a284e313c5001602f80050272024c094843103e60d240f48ebe8253024c09c8005005a166428d828506863aec7408327043604a40f48ebd161104a659683eb1661024e09c80050252165c2cc809304620d241a583131206241c28f835515ba0e761a388e8869704e411885971e06386c5264231812604e41188059160e0a0c75d85b9168a0fa45a34231827200b402e859704620d2c5528b4b168a12942278e8c869708c41a58093000a04a401685970ab6153c2cc8313073a0d5447482ef068e2c94568439d873a2dd41a5439d82720d2c0f48ebc84630d2c04981390b2e0fa4118813907de0fa4002812906260e7475d8b02873b082c2cb859b0b322da4748825714a208cc426434b827200141ce8283069616da1cec005027200b42ad854f073a2cac43e83eb1e7a2cc21cec139000a0d2e1f48ebb1659024e09c8005005a156c2a780931e860d242f283f107da295403d85f9073a165c1a545e5964601ec2fc81e9161d0d265898b36812704e40168ac1162a0d2476a83c507d6024c58f43499d762cea09cc005069204e40f9877e84633ae45a3413984620d2409c85e51d0e0a0c02c85b88bcb3cb430f4139827208c60028ee0827308c41a480050bca3d8409c45e586921c3c729423182ee05b45664139825201c402685970b32025c2e486ad0bca182c0f48b0106261c4409c81370002054410b822f046608c45218ea715bd0d26002834903e63d7457d4349800a3b840028b2702ee1dec79682830b6e2c441a483b516691dee0028b2702ee04a4038802d009a165c2cc8ed7012e172435685e5104a2cac560877b1e5e2de45984825800a2c9c0bb812900e20e4c4128b111e5e0d2409c813707660ebc05880b302a22cbc5948a63008e108c073487d8b2e299a3bfc1ff03d23b0c57f477b805a165c252844f087e3cea387c02d158114862d384e313cd0d26038804d000a3d8404b85cb0d42190c2e486ad0bca082c094802d0b2e1664797870f027202c400180b507322a0c5444005825200b42cb8289000a016413a83490a422a542db85b90a4e028c3c6851f0f0516e6094802d0b71148613a8393149214c42e84349800a21f400282751e5a01641448129024a00b42cb83490a420b8c2db84311dce292405180770f06059428486c715a6055452745218692001413a8f2d00b20a24094802d0b6e1dec59c85b90a411dee2938a490ef6028a2dcc5970b322d22290c59716462c542d3878d01450f2e2cb85990626169c4834349800a04a4038802d0b2e0e4c1a4832705c614c421885b9016a14841e584a516b210b41358e8a8a430e4c2a785590926116c29045b986920014016827505c63cb40948071009a2a1c524826b152e025c1eb8b5d0b9114860388597016a10e44e389cb0a423a2a1a4c00504ea3cb40948071005a013429883d5012e17242e586ad0d4219343218b5f16aa16e453683490efe39c41b083d716392d56038804d000a3cb413a853107aa025c02c8129005a165c2cc8b4916a92d7e58a852714920f5c5a34b558b9a1a5433c81291eca3a123bdc77b168d2ce613a8f2d00b204a401685970b322a342528b3916930c4c38880a296732c64227843f1ddd2a362cb859916be2c7c5bb8e1b06263dbc5b445b98b961a8432185c90d5a19342f280051e5a04a4038802d009a165c53684a5085a0d241cc877f000616e2536c12900e22ddc58f8ebb16d20f5e1b083d690fb05dc769477f8b961a843218f2d1cde2c6a132c17702f22d2a002c0050b3209dc0168343069e2ce4016800504ee16641a1834f03e207b459f4005800a04a4016877f16962b342988265168a2c945aa477f800a04a401685970a62149c1328b4500b6386c5a3877b014609cc536477b8b2e01ec7b3878284cb149c58085970aae153c2cc839309c613d43bd877f13c624040518273162a0a4c108887c800b04a4016855b0a9e00141328531073b3cf452642658b2e14c47a18b7707e20fb47848b48800b00140bb8071009a00b42988ae3012e172c3508643073a3bcc132439d8b2e00b4252842d009a) (ReplayFast.packedGroup 6 0x2320bdc4931dae05dc038859702ca1294216817b15862b747a08a3f00a202a404b8e8f0b9629fc3508b250c863a4c568417b82ee01c41a380af065e290c0aa86bd02f50cbe0bb807100a205ec0aa8a5307da3a3c04b8a3b0b963aac350836109c6190c1cf417b8b2e05ea02fc02b06aa019402f85ff000a165c51b8a0f1dea28c41a385a712b1017e1aa8165065e027c02f834707e20e7402887330b4e2c2202fc16500be2b7456b8f530a8f39cc51c43f1868e0e741f6828714a205542d187fa873b165c5bb8a5308f605543f8405f800a28dc507805f14610d2e1aa8ed715f62b1c1a48b3700a20a1c598839d00a205dc0388597148e029c04b85cb0d42190c252842d1d1e2a245928e94865f01ec2cd85991cf608a2143ced702ee01c42cb847b0b4e25640c7849d012e3c8433c421780560d540328287065e151c02a821700ee028a10bc02b00ca0d54197859b0b32095c0b2834b07e200ac1aa8ed7042d0d2e76b8af900a20d2a2a3c0050b3228dc50b8a0f0a120c4c5b3432f96220f4459b406580560cbc03d827f0b3208b40cd8017001e151c00b800f000a019450d454780c600147678a148a43061c17743f19586212c521432f80560cbc1efc00514560d5456983cf006e0f760028e0d14550f3e58d8b2d0b361664549432f8056165c2cc8355065e2be457d8ac307970c4c1e5432f80560d5476b8217065e0c4c1e785ff000a165c2cc8a0f07970d1c47683cb11d10f3e0158ed706aa085c1cec0050bfe286a197c0050bfe285a10bc05102ee01c42cd859904ae05941a58313032e0e7419783dd147e08cc054884f042e0f3c76643dd86260cbc2cc834711da0f2e1e688e4873b0c4c0288071000a165c2cc8a1b158e291c02a80a702aa1eec3f487e7046a0f341e78ea300623a221a5c17700e2165c5888a45158a0554054834702f706443fb87f10bee0f3c74e414f8b9a025a016c02b06aa00b42ff859b0b32095c0b2814f062605ec197847b15ae212c528432f8b2e1664474884d068e08cc51f417b8b2e16645638a471662055423d87e6829f165c5888a45158a2c7c0aa834708f61fc2016c0050b2e166450b8a1b141e3bd4189839c805716640158099014200b4298821b045a003c0028e0d141500b601580a1013200142ab854f0b3200b40a78a210a6205ec58a822d004a13b4707417b829e14c4781852715c600ac5808f07168e0014510802d02d60274284817b03163d8c72f8051000a28840388a4b014e025c2e486ad0c16019c10c803b046a2b9a0bdc18700d5053e0a780051dbe28aa0a7c55b0a9e0bbc298802d072600ac05080990b32061c0968e9f029e003c01b822d0271053e04e80668273165c2cc814f062605ec54683cb0fce04e456e417b8b3211ec1978ad714a214240aa87e8829f2c8c5228ac50b1e2c7a096c005146e3bd45188a0f0796285c57b816500bf163c500402d80e200ac0b58e9715961744571802d168e2c042938b451e0e0d84271814f151e02d402f8509162a04b47958ae70066001c2d986ad0b92190404b8e57014e3ca202fc54f16022b2c2938b4509c60014510855709ea166402f890d025e20ac78e8162829f2c045658527168a138c2a7855709ea165c0788b17159a11ec02f8509162a04b457b815502ca2072016c54f0056156c01682ef15962db4757854f0aae13d42cb818716d2169c48889e7062604bc58d882f15ee0592016c54f0ab60bbc0158acb014202642cc818702f6053c1a5802d163d0d2e098822c80571664015807b154105ee2a7855709ea00142cb8a15146e28a477a8521146104c600b8093801e018a015c5570a9e16640158093043605dc0ba8265168e2c0458a8527151e2c9428484f5168a017c27181311219024e1ee8ab102f6024c1a58a7a87bb05dc0ba8265151e0d2e5928aca80d70014510839300b6165c56d8067007200dc3238a39103d00ae2ad854f05de00ac298806b043504e60aa8a5280d704e402b806a829f0c4c2cc814f0a1224542d38b6a829f153c2ab84f516ca2ddc23d814e84373dcc034414f8b2e166418983cb07ba240209cc0050b2e155c2a78599142a28845158a37062614244818ef5164a13d45a78a28805b2c8c2ab854f163213d42dc8f7080572c6c2988b2307da2be40288005142e2aac02b802b1d062b140168097014e397c522402d96460fb457c80510b2e172c3508643005a2c942528b19085a0d842dc839e805b173434a867916460fb47b58b14805700ac1348267160100ae2db8b14800b053c015802d05c60b4c0028aaf021229ea056cf17069e0baa016c14f015a00ac002802d0ab6153c2cc827706860d3c17580f10f7a2044787402b800a00ac1a5412987d22c1c5a2402b9d7600ac09c8f2d02521dfa0bec61f1545053e016889080570014016802b027201641418b07156a01e4051413984361794056c0051ee900ae01685970b320f7c03c814f002a00ac14180a280570f7c3de8139043602b42cb859900f200b40a780b90c7e09fc015817c827305ec0b88a7e815b02ac0568ac680570d841f480751dae165c2cc8079005a053c05c87bd009a025c2e486ad0b6604e40158a8501fa297a015c5970b3201e4016814f017202c40268197000e00ac0f48a6287bf086c0028aad000a080c55d42319ec22bcc588421b800a00b42cb85990436)))) (q (q (ReplayFast.packedGroup 6 0x123e2cb848e8913165c244408d80ee0232045c0770115024603b809081f3015c07c44d18ace134224ac56709b112462b384d48863159c26b442b8ad210aa212c569084910a62b48428858b15ac16242cb8ad60b2a161c56b05850fc62b2859286471664191431f8b320c7a1f6c0791c01052603c8148828f01e40a3414d80f205321efc59709210e9e02d83a680bf0f1402f412980f604a21ebc0051d910f562bd8e2e87a30dac70c43cf800a28da1e5c00514610ea60028a2e87470014515439d800a28a21a5c00514490d260028a1e865f001450d4287800a285a132c005142908c60028a0e843b0014504421b800a281210bc005140107460028a34831f0a14051417d80e202cc0a9813282f7189c09cc69b0c2d02b6056815502a63182056cc7d02ae335a033c07302ee0c4c03381328153125c24a871c8127016c1d44067843a18342f440638cf618da02fc02b0ab6153c02f87bd0159017e03188770152017c03d80930251017e054802b04ee153c2ad806305d6061443b806702ca017c7398a390271019e43b8e5e80bf00ac2a7855b00c60bac0c2887704ee155c0b2805f164a2b2c27a84310436142457c8ac5148a2c640aa84e30d9a028a02fc05f00560594054859904ee153c2ad806305d606141a188770b2e05ec033817d15ad019e0b2859700ce05f623d85470d8d019e58f806714a105ee015854f0ab6018c175818510ee05f2054c063000a287c50a80a91e56078450940a98056153c2ad806305d6061443b80a902f601dc015817d84ee028a0bdc02b000a283c505827702ca28040aa81398d9e028a033c155052e398c35b4063805609dc03a8599069e0b541a18eb3013202740c4806700c616640158277069e0d0c04e817b1cbe00ac13b834f02720a620bdc17b0056166413b834f0686062400285971dea04b20bdc0670056166413b834f0686062404e809905aa3acc03a817b00c73cac57b81d1025208bc0078063000a282c5078ef51426280405a803302aa029c04181350b7e1aac2f1417b8b3200ac13b834f068602a414c809d1cbe04e62cd8ef704b102a60028a170a1214c451b40678056166413b834f0686062416a859714f62bb40548067025b3b6c4aa40a980560b542cc8277069e0d0c0c48a7b15da29fc2cb8af702ca28ec0aa80978fe216b441140678a6205f2016c06f015208dc0198082805700ac002812d005a019c79683550056025c3de80051436282450783471dd2001450b8a1b0b363bec05c8a0104ae390c119818310ba1694518412d9442025e0358e0c805b019c02c802b000a025c0168a20812f019c02c802b005a019c13a8f2d00b200ac3de80051456283c5048a1700ea05c402782690a6228dc1f68509025a28c42d3813912d2149434b867b0b9e063c04b413987da09a400287bd1412013c507817100ea04e404b80fb014e281477d8a00825b01e409641398b9a1a5431a8269000a283c0b88079068a0cc42d38a31025b060c05141298b32295a035c03900f2165c2cc8f2680cf1794015402d80f2165c2cc80631cbe003401c8f24805700b4015800514163bdc5568f19154d00ae016802b1e5a017e298821a805b00ac7968e8300b200142cd802d00be28845a38b27162a01ac293850900ce00e401d80370c8e09547588a390f9501ae5938acd015e05b40028a211e5a08c41418b0702522d140298361012e172c35086430a56136c5a6839b075a162c5a1405f805a0d540158f2d000a017c5158ad31cb60f3a032c1990395017e015802d06aa017c796805900ca0c4c03185970b3200e401b864714721f9c3f483cd0fc901965888b2103ee3954570405f9e5a00142cb8599142e286c1e58a0e805b00ac02c80050aae153c13a805f0a6201940168a2080cb14c402f802b04ea016400285570a9e01940168a2a80cb14c402f802b04ea01642ab854f00ca00b601680670016004405184a3074501967968005146e0f4450b405f80563cb47418059000a165c132805f14422d1c58a8acd16960fac23d85310a4e0f54284878100d62d141eb864d0d5a172404b80a71cbe292a02fc05f16d214c45b685a700563cb458d8ad3000a28ac2cd8e5b1dee293c0b2825915de055411a87ce80bf00ac298812d04ea3cb402c85570a9e396c0b28139072600b6275809303b900ae015802d15522ab40f58aba805b00b40158b01164e07ac5a6402d80ca00ac76b855b0a9e0d540bd802d160a2cb45698051068e02bc10b852116d100b60bd855b0a9e1484015835500ca00b402f8afb158e0d2459b8b3100a20a1a0bdc02b06aa019476b817700e200140bd8a2b160a2cb45b68ad300a20d1c05783df00f60d2c03f832f0bee1a542e68edd012d0d2e5968ad3015e01c4527816502aa1fec3fb851f1d8d085e5698b6d02ee01c42cb85991e86169c04b895911e2171c09785b082f700ac1aa8065042e0d2c02f817b073a00142ff8a0e873b01ec76b817700e200141a380af073a2c3c50a8ebf065e17dc34a85cd012e013c74b8b2515090e76057834700f605dc0388051073a0fb404b85c70d5617c4197817700e202bc02883ed012e172c3508643000a165c252842d1d1e28245928e9314510e7602880af068e01ec0bb8071000a165c51b84a5085a0cbc2fa85f70d421a542eb85cd012e0fa476c80b501e50cbe01b819102a2) (q (ReplayFast.packedGroup 6 0x1a1a53cc2a501b60b22537c5470a1509060d9828d048129b6021808a94d32fe46d483af1b55299e256882f898620bc3444a6380ee01ec28c81c104b129866df8c990466372252fc0cf145d295e0d984c8891b01f403c848c94ab15ec2ef4a538366320a1f8c47307e129462dc8412949b130c525c58f0c4d285e03b807b052e285a524c46f0f49149e2938f14948f33240aa8c549487188c7824a3f836628f625684c2941f01ec5078a3d02aa055c6664a3d941e01dc03d8c5902a631da51dc4ad0422143251bc3cd08f928d6238857d1c5d28c603e8079143d1bce51880cf019a1bca518c6b901a21b12517c3f708c21052515c3cd0a2128a620a8a25856e28862e88668943f0ffc2474a1b80ee01e40b24a178a2e095a50ac58f0981284e0d9870e941f01dc03d807918d635040ac8cb8941715ac2cf4a0980fa01e4202848e87e315f41f84a058b760e62500c27b034207724f1c2751229271e021808e834f069c0d48562922b06640ee491180ea0fac2f1414783020c740a3490d89160f62481c273044d24061398243033608920ffc0230f1e37fc07341e783ce30740f68da483cf08040f381ff180923b62d585af12c91cce20287328d3711bc1fe869a903f12b42634757809218da3a0c81f014601e40cf473b8e821cec1be87568e830dfc1bc874091d315f42398e2e912311ec1e9487d808a03aa412c175016a04ca40fc07b04fa028a3d0c049004d1e7e0ca82351df11e3e25b877d8b06158a3bac43f074d1da6127808e8ebb0cd4153831e8e8b190c1ac470f8956130a371c4ab1cd11a962bf85de8d43101424540ef8172051a074c0ef001a03a22c9c5930d4a1e84350877d00e201d423a87750ed11ab61ff84248d43165c35287a10aca01d4037859f0a2a1a843c786910eba16dc1f3837b0e891a761b583a48b271a742c986e28d3b1a7435287a10aca1ab43c785190b3e207c2ac84250ed11ab63a2807500de1d743cf837b0d59164e3a2869d104a032443e878f0e1e164c3b4470f884a1c3c33881390d95164e1be859308d2106a43ec6a50f4238bc35287a10aca153c43bc5150b3d213e2f4868c903f1a943d08565103e1df4426c5970b3d207e03880750eeb207c34c46cb80de01cc35ac1b3047d1ab61c886aa8d3b1d743ba837700ea01bc1f386530a8e1a741c186ac8d3b0ddc03780750eba20943ba83e70cba173c2e58047019201c4039838b0a2a1ad4371815d047e1b2c070869c8d6b032435a806d00e201bc0ae86cb01b2009c3bdc4b50376134a3bac75d104a011c1bb874500ea01bc3b4838906ca0f9c03880750cae194c331866b1c461a643ba86850ef90e463bd83e6870f0e1c00883909097010c1b28388905f174415a45938b261992412c745104a1da403a8071103e1a643be806f0eba0de41f386570cc6388c3ba882b894212a2412c4270e1e207e2c9867090230ffc21347e98542067a3f3c6610d02130429e84128f970ffc21447bd8b0a116a3ddc58505d11e9e2ae84d309a201241b383888f4b0ff421347818a8e184a3bfce351e191dee2a386528e67050c245470f80e201d41fa83ff0e1d1c7625a84b3004d1c3e241877c8df3038416446bd81a60572359c5cf047d1abe14b835486370a7418d46ad8f3e1e3c355c07500e61a7a352c5ab0f4d1a8603a80730a2a1e3c3cf869f895a14422c9c06f0b2601d41f2875c8d3b06c437c469b81c2109a34cc3f909051a5e00681c68d2b010c046433386260cca347c2c1008a0732345c5c10c810cb62b585670399018e13183471e2a018c1964485880a12221f6c48507d91a1620284a109111a0e1b1844f1c3103160a3814b018a122233ec34f068519ee23c84a4897712ec2b1467986de0db42b1467380e609a473b46678c2e0e222f6c5ed0cde11f232dc2770531196614f82c28cab002c706427984f20a62326c5330b3d192e189817702651926153819e8c8f0ce4051464384ee0624051463f86ba0e6231dc42d01f118e60248388831f061402b818e8c6f185c1c646358b260f8a318c025071518ae0ce81ca8c3f15942cf461b86c60e3230bc36906ce158a128c2510b3d019e0ab80668c1b03e4176c58505cd019e059806685cb0b942aa82ec88a7114c22a406784d2019a305c0731e35181e0298ed0864b011419246018b323872043c06f010d17e60028ef48bef011477245ef800a384a099c071026508660398218826b01c409a439b80a60e6a041c06f01050e660298398873f014c1cf413780e204da0eac05103a903ce02780f287a701d41e9408580de02122f6c6a50d3d17a635286828bcb1abc32a40078d42001a2e9c6a10ba5178e3558eec8bc31aac32545d78c7618c22e8c63b0c55173e31d861a8b9b18ec30345cb8c7617ba2e4c63b0bc1171e33e86728b7319f433345b78cfa196a2dac67d0c9116ce33e85ec8b631a6c34745938d3619622c7c69b0d09147e359851e8a8f1acc34545438c721a62293c67b0d2d149634a86788a431a542fb44d98d5a136228fc69d0a85001e2da800689b316cc003417d82da05f226bc57d1c7d135603d8e24811f01dc04744d38ace134a163c56b058d0b262b582c887b701f41ed41dd80b20772116c07b0459089603d8224844f01ec113422980f608a2115c07b04550c862cc8320884f15a4213448b8b2e122a246c5970919) (ReplayFast.packedGroup 6 0x1acc34946db8a2e01bc03986db036e1d7c11f87810d551bbe15382e68dab034451744bf8dfa145437b86ab0d2216dc03a806f0dde0f9c28b86d500e61a4c2e78b75097e08fa5bac5170daa145437b86fd0d561a342f48a3e942713ec5094b738d02180a5b6c56105d52dae15083208a4f065c2934b699bba37842848dbe96cf0dfc40f4b6581a60dfc53545798af215cc2bb89fa96a316142c180929697160c25884ea9687066c0e54b3987fe122a59ac18301dd2cc625c802695ef0d8c70c44d5834213523b8caf703d21dc239dc73b0f7206d43e4473b836206cc3ed426f8a2e0a62025c04b0e7609bc1d783b51662015c02a821d0b3e2c5c69b4b3180ae2cc4548426f80ae0154025821d0e76281c137859e964b11ec5da426f962e2d92025c04b01fa2c94025873b00aa03ec1374b2f8a96151422d4b2d87f2104a592cb25162e2ce402a8230964b03ec0254b1d838e10c258cc3bb16a11cee0258b1d01922c6439d4b1d8096043c39d47738b82020a3b8c1e31b111366039819709b11cee02a805b00ae2ecc02580fb17b10a3e2a9842680972c7459a805b00aa012c5ec805504df2f5c02a83ad17b9012e58e8b3500b601540258b2d1845012e5a58b1d164a016c02a8b6704de310402a805b073a05cc2cf809f00b6015402580170a66145c2968b131832089c6218c3b04c230341f984df051d09be5978b35163a2c945a5805b00b21dc439d846f04de2d9427084390ee614b4277426f963a2d9c59285f9168605cc02b805517762e0c053826e8e772cd458e80550e762e541d68b9e8e772d2c58e8b3500aa005400480eb05821cec1d681e517d11cee59a8b1d00aa30e43b885150e751dc659285f9163a2d9c2cf45f98926027402d805700aa006400a85590a9e165c10e8f331c86116c21c85f90ee12d9e02a8015001215ac2b480eb140509be0378b1d164a10e41f78b4b00aa012c51981d10b3e09bc2968c4e96cb015c02a8bb1075a2eea5a5cb1d166a016c02c805517fe2ff41d68c04963b2c741dd8b4b00b6015c69c81031ae52c7602d8b351696015c58e4b638a2a2a0a5a5c3b5075e2cd45a583af166a0ed40818d709697015c69b4b35965e2cd4598805504362d2a5afcb8516bb0ed46594b598cd2174415e43ab8756308c1dc8dd087570ecc1d58c2096ab0ec41db8c32964f2c9c5cd4b45876a0ecc6844b2f965e2c92594cb291bd60ef46f64b2987722ca259bc3af076a0ecc6f74b2f892612a2592cb25165e2d1459b4b4f836e2d3615e8b49949613225a2c3af07662d145988b52968b0ecc1da83af000a167c58b8dee966f2c94597800500b62cdc5ad8df507762d2c6f54b37965e0ef41dc800500b637b45b08b4a965f2c94597805b00aa2d145a483b1076e30cc58b8b3700aa016c513859e96932d145a48b3716622d2e58b859e9693016c02a8b4798820eac61c4b45966e0154516805b187a167c6258b17075a30d25a1c009011e2cee28b859e96572cac61e4b399662167a59bc09d00b6015c2ac854f0b2e115c2524ac380aa2b0c1974b31803200242b4856707192cbe02a805b187e31241d88c4c964b2c9402d80550032002459784a7187e31341d68b31186d2cd62118b349587016402a80191e661d9e02f83a28ea7050c561473b8e761d4c1bd8766965f2cbc1d783bb00b6129c6fb4b2f965e2c9259ac01900120e22597c01900122cbc598c42307112cbe02b8b2e963b2c746994b2f894e34d40818d6e965b30ac1d68c20965730d41d68c4a96530eec6fa4b25964a015402d8b971a02340c1de84a719fd2c9659283b5076634242538d0a964b01545ce8055164a2c9e1d88b9e964b01542538b9a84df138c1378e9b1d320e7c0018e8a964712c42694b218aba154422b4adf95be3012353c5b50d4d13ce31182bc89df13cc2a884ee963f2c7c6a2815718f52c7e0ac815318dd2c760818d6c9633016c02b8d1501fa335258bc019001214541c54b1596c60f4a589c01907b52c460da8f04961f2c1c584cb8916f605545c34b07960e2e040ab8bbc960f05640a98b7e960b14542684b0389561302580c29706b12b8e02b805515c51a2e345808495f715fc18485de95f314642cf4ac78afe0c1c5634af79afa07d46d14aed87fa115a086cba3021a2f52571c11515c62bb4579cb91020a2e12576c05700aa0444573c0fb17592b8e02b811500aa2e8c5c480ff17a9045608a81190206043c6544115822a33440848ca2822b03f408a8d1295bf077c60e4add89c22e3256dc1eb17c52b5e5e881eb17a52b4e0f882031abd2b460688f0d0c5216e45174acd99e62e3c0f88ce4944328847864acb83d2078c6c24ac780b2015c14f82ea958b12c42784ac3854e0c82560cd6503d2358a308c0b302ae04d2079c175016a03ca2a1c3730ac5149e13381d48a47057c077428f80ea14240cb828f043218442a18522851f0a3c293852295770dcc1ed4ab98b62142a559c5b10ce12ac62a38620955f03e41774aad955a0334068880e955b1f6c06788c0954b015c07c801b01452a8e02c81dd003a028a550c5990b3d2a761fe8a978b0a158a54ac57f1c5d2a4e1be841b0cca19a42c785d1098e14fc15c4a8f86fa2a3625684c0945314e429d8a2895131014244869d08b52a1e1bd850109812a160b28163007e023a541c4b109a129fe1f18a7b8b6e))) (q (q (ReplayFast.packedGroup 6 0x22aa3eec515113e229c4508d651a6d144e28985ad11b5144e1a283c501da0e4428a8517095e142c34685e91a6a16b462143918a2a20ec6548cd70eba050c1058513116e23441c887dc8a27147428988bd11ae1f8c348837f01022b2a41dc5150a2e0d1469a85ad112e236c1bf8387115e072427c81b31b250dc628a85170b3a16641e2884110760dfc15388430b062aec1ed83710ac5210e28b8515108212b45b288430a161a342f484fb098135be0d683771579359634685e91425358e52582bc9abf160c1754d5b866e1d026a2c4d50ddd350651286d49a732254452837d07aa1174067841a9a0713e45474c4398862122654cca9114d310e50988da96cb39744244a7b87ce29ec263427386fe02042e5425587ce29ec54640ed81da09cc3ae82548e930bc42ef465d8082022a12ac599188503b613987490cba03b441985ab069a20c2076c0ed04aa03b413987490cba2d942cc83c51a0634e46a08d45036e0dfc53f8b669a8b187c4134d418c3e20223f6c80b0b5a1fb269cc5990c3e1f32681c7490eba2dd2668c5ab0fc12d963f185990b56340a32ec0ed04aa03b4139865d16ca16641e28cd11a7235040408d450c3e27ca6a2c37f0b9535062cc861f111534e61a689a88a870dc42a14cd18b0e1d7461b4b6591be16ac1a688dc8cbb03b412a80ed04e6334432e83c51a7216646a0808116ca172c1bc861f130d3506139875d0b32187c642465d81da09cc66883c51a7219743ae85ad01da166430f885a8cbb03b42cc861f111d172e06983e70cae197433185cb08321af41fa8125091534e62d785ab1a7235040408d4516cb06dc1bf8b649a8b1d744b04d418eba24da69cc5ab0b5e1d7442e4cd181da334412ac3db004a004412a4d37895e14742854cd199a203b42cc83c50c3e235445d884706fe02041f386570bd206cc5b34897917a16b444b4d35913e34562d688d699a303b41e28cd1095a16ac42488bd01020dfc1f386570bd22a1c4574cd18b56235a58ecb1d0ebe1e0466846b39a2a1acc699c5ab13851ace2d5899710ea1acc4dd4d158b56231a681c61f0fc1337e2e882ba99af0a9c19a8320872302041bf83910d3d33460a180eb02cd09ce07682728d6706dc04086b30d3d09ce1ed802504e6089a58ec02307b52b2e2db83e684ab0dcc1b28b1c81db166430f8acb01da334412a8ab499a32b2c0768cd104aa30da668cacb04aa3084550856719a2034c41ac83516eb16bc5ba4cd199ae321466f85ad19a2257a66fccd113ed335e2d785ab126e2584668c37f036a2d9c666c6870d1217442dc8cb999320aea12ac29704aa095c020808c995314744504c998a82106263fc5b908352d965b38a7b07cd03b6076834d156a0f6c1b8848b063a1aba076c0ed069b159455040ed98de2b2c1a683db004600441b280ed18fe27cc46e89a916ca20c263fc5ab13ea237c4d5883316cb2d94550434d84162b2c1e28aa10a96122c092831d0d5e308463f8c85069a20d641a85ad0ff10d361a6895f0d3e0dfc34885b707c50d3606985ad13ee1a7c1bf868d0d26189433185cb0832056c2a0834d056d321649a85ad135931fe2d585af184224dc3fd896106fe034c256869f0d1a17a433184c10b12106a0a2c40d028a122a63ec1b50e1d31ee2cc82a70f1d31de1b583da8a271a7c28988d69597050c5654c6f8ace2a82630c341063d316624b847c8c3301f401380e50c31312605c80e492af31242d685ab12ad31264ac85af13d9310e30f8ab5988616b455a4c43928a16bc4e24c379d6a16b477e4c219842308e2d78a9c984323842d688a497fb008c00880ea97db00440e64be3861a2b92228c57d08a12f462dc8686970709fc5c144839566120a5dec1a90336134a5c1c22d004a399a5c0c17f017e05225bfc6a3082b188c33082b70a8210525bcc4090ac52dde1fc86991c62104a5bac5ab0ff52cde20480f50f7909ee2a2859e84e709cc13d49178b5a16bc48b431b863638d478249b3927216b44d94b29938616b44a04513895e14742894ad3813e009a565c48b0a962132561c1c308612b0678088de957b2d6420d4ab58b56250a554c5ab12c109ee13f85348343068413d822c953b16ac453475980b6167a339c1770ce51b7e5698ac0866709a419944d983da2b2a028c05109b1182e59b8b288c0f15a454e45f984d2182a1e5c26b0c0d021e0528086829701c42cb8075156e386c55a807315563cb455488f9157a155c2a78758813b165c2cc814d0046052c73381810055016e2cc8017013e08b400a809d1c863a0c02b8055043a0acc05a805b073a00642cb8e6707460fa4561805904ca09842fc83cb094a10b40ba8eb71d15164e150831e87db060c1f644bf96ea164c03780750a2e145425f86df0392321236fc5150a2e1b7a36dceb907b60ffc30cc3650851164e2c98b7500de01cc25f85170a2a072436f8c7e8b2712fc28b86190db601d4037807309aa14b41f283db0ca60dac27785470b2612bc2884b75897e1e4c28b8515011e00fc02080370dbe01d45f68cdf021e356a3c9c5170f03023c3afc01107b51d260a1848b0ac2067a36fc1b503621b7a30cc6db00ea01bc03986188dcb01c4039831a8c331b9428a8793036e08fc30c85b707ce0dec3a4475989c613d42c946e58a2e1b9237ec14316711b6e28a86db0eb11bde35581b70d67) (ReplayFast.packedGroup 6 0x25ba42ac8551276272a42ac855133e22044db88cf06fe1e4e1fb81b70f2524b62d6892c927716b44a34855927616b442a493b8b5a24ea71fc875132e06cc702866f0bd2207c71bc37b12f1180630087ed14de0c1c1614879827a21e2718ce310da938d617882c29c6338c423f4c9d86fa3272716c37d12d938961fc83fb13611c8602587209c4712bc2864e1d833638da6b2cd6505692ace71483588903142c55984809c2716042b18b31896e2cc2707c80b004d381e024838b004a072a700c2f312d533e62f48625057a0ad4064853f19f210a26f5c2ff11492d9e40f83cd0cfe19ac24047f785420abc3fb48b786fe121c5b347f78eba0cd418284d50fee161445b45e18bc216fa62ccc59103d37460db8d409b472f445b34d659496207a497cbd1103d2156497894710aa0dfc1fb87938f262d9a24dc14f0a4a126a3afc0d10ebd1fde15387f70ddd0abe01082ae9ac704940b14d458a0a01841e18a569a8306d44244d3986fa265a69ac57f1a070c1c2ef4cf986ee131a668c07f02c932e6256850c995305ec15e4c9d8a0a1efa63fcab30a1531de20c8bd11519287e0a18a1e98bb0f341f143c38d0e16d41e14b778a0a246a1b8c3cd06fe2cb45bb8665024a16c41b8819e90ab06cc42a4c598cd619fa621c37f0f7d29be007802114dd2d960b18165163b00fc0754abd81a22af2589c0d108352b2e04781648b270c9c2c94abb880e382a55cc4070ac529fe06e81c5059129be075816294a71354528c2d3063d28960688d4093430de471149858336240a469c5151645234628a849491870f345bb48c1801e00941c4477d8ace12c43be4879813221e245cc079003a1fb245bccd7066a04f407c82e4916b027c11188b486030c0445342ad86420c8c03d82ac916b0ab401382af82821fb2156c2ad055e009a458c07900ee059a0d5c4b5035521de2b3887691570d941ed489789aa225a454c5150c3d225e19a82a7155d222e0d882b491073864278487981420624716486b87f63162431c31f0642135409e8141155d217e4fa837f135521663ae83351a8921160928cd69087145c550484194961c3a41dc2f312cd1f9e2cc87e68033006475c483380460044072480b8b0612e42b147f789aa0c7a3f6c19f064209f411347e7854e181a3eece070b191f6e1ff842510221bf61b28145808e0e2a076c9370102217200cc0ed0dfa0ffc0a280188faf16042b146199ac6207a00cc3db004a006400886188f93012402284288f7f2a343c9ca510d0d143e1bf850e8e770fdc4e446b399a21f8a2e5c9f70b4316b44af439180920e32139c37f0fcd03b675c80ed0a2e2c741398391102a16ac2d688130a261fba1c8c39101da145c58e82730a2a1e4c2d085cb0d6606dc39d808101d203340e48c548e77145c4cb89950b5a144c49546b38a2e21d443985ad0a26214a2e5c5150a2e26ec4dc85ad0a2624f22d0c27301da145428b83c50b0e2ad43ae820b0d650e460768517163a09cc28a8793078a20f445888c30fae231c4608081095a0e1c454837b07ce327432985a114dd0dc6105869e84e703b43c98517078a2c741b88273106616ac41885ad0a261fda139c51707221cec2e58273135616b42d589330a2626a23afc4691525172e28a89a10102172c1bc89848e77145c44685ad0b562164289888a8723145428b88b911a62114040837f070e03a40678c5c86e30dc41c8873b0ebe06dc1bf8b670d0e1a242dc85d101a232e23afc0ed0a2e2c7428a875f105216b42d587f30a26209a20dca2508351d7e39d8371072203b428b8515078a02042e583790ebe16b42d589210a2614544c3475f8e760f140768371072202042e583790a2a262239dc0ed0a2e2c7439d880b0fda16ac28988088e770dc41c880ed0a2e145439d875f036e143c1be85ad0a2e1efc28989188f7f16ac4b6475f8b5a16ac498851313451cee28a89a5036e143c1be896e8a1f034c666881e88a31a7c105875c872303b428b8b1d0a2a143c3af837f08a20e1c3df81c90e760e423e0c0d1090f31fc34344518a1e1d7c1bf84ad01da145c58e837108a20514589859d078a034c3e084870b5616b428a851710b60f5422e838701d2106c67c86650b422ae23e0c75f078a03b4287837f06e2034c28b8b1d08a20514589859d0f82121c42e47c18a2e16bc44783d508ba106c31ac6350cc91d7e28780ed0a2e2c741b885150f82034c1c3885f01d20df42828cfa8a1f03b428b8b1d06e211440a285151626167444385ad090e215a228cc77078a1144287837f078a29fc0da8b668a270a9c3ae83350afe0c2426a82e68a1f145c43688711a6e1a342f48d0310bd114628a851710d6221c3e4888301a634dc34686630b56221443183791c46106c20c887908ba0fd422843918a0a364a1b8c39106e203b428b8b1d028a1e4c589859d078a121c287889706fe144c3e988a701020f9c2d586570cc634e2289c37f0a2a145c2d687e3010207241c38a528a1f167458981450a1e121e2c1859900fa335c3ae84870ebe069c63d80268a1f145469a439187220dc61b880ec872303b428b83c5054e0e4428987dd19ae1d7419a814304161354287868d0d2217a42db87db108220ec46d85ab11b121062bf830905cd20ee257883b06fe13041f384f701021f8241dc8bd0b5622ea3edc515116a1f6c04083e706f2)) (q (ReplayFast.packedGroup 6 0x3adc0cb8c1502be0b54759833b1dc606442fa85fd1ea2075260ac515085229241c1888316ef390429a4b6580822c041ac81c703323a443b34b0d8ace14542cf8e91005500d628a88b5008200d4178813b15772c040474035827600d4425427d84fa08b2425c5150bfe159c2cf8557069210c4425802b0c3b0d3c1d1cb0d065d0a46586802a806b04ec2ff85150ace01042cf829116c600d443e8021038e0a5c19783551dc60cec295429196ca271a01acf3100820d1428a85670b3e165c1a58349050e086c01a8abb038e08bc14b8eb9065e00ac1d1825f05a60d7c13281631d6e39ac14880b100a2187255dc163128f00940108e6b10773ccc01543cb85d60b9c0c280f883e7159c1e58567150e2aea09dc5150ace07cc09d859f0ab629fc047460d8aba123a09dc13b0a2a159c306888f086118360f9813b0a2a01040e384b509a117ee14081dc879f35d462581031a750f2e14f8a9685ef183417241f382762d8c2ff85150ace08bc17b859f0aae165c2188e67048e092c4a383a300560a1c19783cf03e6097c1d2850904ca0e740cb83cb0bf6086239dce250e7626d217bc13b16c617fc28a8567096610c40e082470b3e165c143830d06920bdc75c894707460f3c28485ab1075266e28a8c6e8277010c03b85150ace266c59189c70376092c1288b650a6a016c1c18529004e028c06c813a96cb212c2b381c104a2387c0158e6b16c92d2670582a516912d9e2c189d90ac52d2606b82c491bb13f44c6486391e208444b444d990c62f9426c8d7a907720ec46e4b2983623c12549c2eb0187030c2b1499b9336271a543c58516f129be269855f096612d416489fd81ae009a152c2a3054a009a4ecc2a913b1251e4a3859e925b111c21e85628ea30bdc2d5875090c724b4431499b9156266a4ecc2ab004d26c669584391b950a0e14181dc9337159c28a88b9049626662cf8535128f390401545399b8e37a41898d58882714e4209493b8692167a499c29f059104ee09d8162925f06141a1492d83ea077c5fc48b98a2a22d62b384d3111f155c2cf48798b0a10241558562860337fc01380d9084d0bde18082f71c022382180c96b05fa229a17bc2f70601218e6d084d918291ef6023838901d60a7c30b475185f237aa113c0f70f79079e113804b0b561d4205ec1e7040a08040f78bf6817702ec05e856290ab21546d081f11829218625180f708b5217e2b889d690ab07ac1018bf88c8f0cdc32345118a2211a4230897a8fbb11ac23688608caf16042764511936211944bb42af96920ad2096c599025a15a41578335057719341aa42af854e04b415d82af10aa1442157c657025a0abc2c3846f0b5616bc61b8951126e24a425682fd0ae614043ee8a868caf0abc2c38657184121562b4859910a91d362568a86855f0a9c0968569055e16643a6885594920ff406f84250b0a211630b838a8fef040c696474d825a0aec1578511895221e425242bb87fe050c3f680250f550abe32b812d08de11d41578c210e9a0aec0b18143186e049442a42bb825a0abc0b184750cae11bc0a18c3718421d34092851108520ddc6b285410575144661b8c210e9a0fd415dc9570576264c4d6837b06eb316470242af854e0abc45c812d08ea195c23780df083e108c3fb813d01f230dc2568c210e9a211418f8863041613542a8858305ca0bc41138cf90d1a14441e283a701460dd445a48458cae04b42378475054e1fdc0a18c3718421d3409e8125067e211442ace010577255c2d682ba908b089c3a047f7854e0c843f68341067e005c3a047ab87b6123a3a6c74d036e21123c2c3630125142e256850a8e9b06d44524657825a0a84070837105910aee4a7893512d6249c24b82ba86e305a40208370844f012c3a6412d854e04b43fb8226852b1a8c2c64227855e1d7419a8355052a089c00780eb06e3023c0b4412d854e04b42c38c37025a195c2d787850b0e16ac4ab8371126d1e1639985ab12a224dc1fb85031885195e09686018b0e2ad2096c2a7025917a61bf8e2c88a30344549412d917204b447484510f56180461b44518bd204b4474865706e221bc4b6837d0366114232bc5e9025a23a4399865711721e14300c8550c0204f471480a3066e0d5242ac5990ad619345428355027a356a32bc73310aa255c1b885ad126917a609688e90e6627044ca89b5079a25dc1bd83e30cae17a42828a8c8e671284399485390b621162d6888e8f27264c289c5ad124d11464978b2c825b04b4289845110a61e4c4ec89a913fa27a41fb837f092e104c32f866b108a11fa3c9c8550fee1804092885f06e20dfc43f89c90f26233242fc99d133222ec71284971c6121564f683711359214e09685130cc7050c66b4451825a144c4e0899519ae04940a189b51c4a0f3470286710b621142289cab50a26255c61b83711909180653787ec8a27050c3f6800f02862b2a096c51302590aee1bd8b66825b1804092814310a634d40968b29057621541fc849708fe19bc3318b2d06fe16b449942bb90be223446f8b2d036e1994334858f0ba2131c29f80d1057521562d6894c90a718040a18d3510aa214c4d98371125a266a429c601024a0fec49d849710a60dc423f866f0cc62cb41be89198b5a2462429c49707f611fc33785ad0bd2214c44c8b77036e28f249dc3fb0c02049471f8371193a) (ReplayFast.packedGroup 6 0x6bc1588bc3177e08940e784cf1541032e05f80cb05aa335c1828bc70fa20cac3f14135821e02c62c5807f02d2292402580b1026a0e5410d816d02e62d7405f8cc48437029c2c5804b00fe05a4058813500520e542548a490ffa2bdc20e83450206013410d806f0ad206442f985f10b82021404183ed017e2ce448687ff093a341432683c719e20a2c2f1449d892e200a1f6c21b196232ac1f7864d0bc60a2c65343958206129c579811b195d04d61ca8a4909522e7420e8af70ffa2e5c21c8b85017e2e1c59c890d19761ffa058c0a70b1601fc0b48a4900960d1405880bf07da11d4253813516ba064424e85f1170a2e7433b83ef0872127c2d58818893b04d41da80bf0617040c6594135817e2bdc5cb8103195502c65248af7014e162c03f816900960d14185816d032217c433b80b1172e04d42548b391a0211d41ec8cfd07d6127209ac4a7023633fa058c345014e012c2c58a49061605b40c885f10cee01fc0b480b1026a0e562538af3168904d62548b39173a11d41ec83ef093a2e62058c395068a029c025858b14920c2c0b681910be219dc2f98e7f00fe05a440884a9167211d41ec81031046061462480f9016204d2411c16d196232b41f7849c902329242538189102212921cac345014e012c2c58a49061605b40c885f31cfe0e544114b4597362c9e0838b8490472d7c05a813508f20f6462484a7168a2c9a1cac053068a029c025858b14920c2c0b681910be639fc2f88af700fe05a40378af316720f645c98c49102e04dc1ca85e30656208a624cc49076a2e7465dc47b17313126685847b1a0d2bce52484a7030e109c20180f8893b11ec41085ab09390c2e57b8cc68097012c1858cf514922bdc0aa815915e632ea5aec17302de32c2579c159017e2bdc0818b5d1955012e1858cf51492162c624815102aa05645c383ed00962bca686c4790291012e253815105e2012c0c080791156191c0624cf598920cd421184a902a22cd42b4858b02aa2c5c624864d1a1a0d621f6c4a907da109a15dc56905752e4e5c98cf5076a33da663cb87197732fc1da8cc6989315a42c5815102aa0aec58bc09d05650c2e624830b060a0d4a185cd1b1892036c730859b084612a40aa858b0ad22c5c3268359061632ec686c2d5179932ee0a8807f00f2051c321835919760b041294c499a36108c02381510b1631240238d0c9cc3346c21184a902aa05442c5856915422cd4159859e9a1b05540a880e5016e2f365e6811b020e2e825e6cbcd0206343268dc1590b1615a410d8e610b3d32ee65d8d1a9cc3398428b8cbb8b5632ea730ce611cc711d471d4e618a2e346e433808112d932ee434808112dd32760068c9c95e7346c57980bf1975346e178811915e602fc5c34b8f82222bca55ccd1b15722e3a579c11515e53276011838a817f02fc64e4e5f807203aa72ec36b012521c60e4806510df0a7c18280450589073e02481ce90db21b469a886e90db13f443685831a0621c44374e5b896e0e842784e5781c238f2438c5ab10e138062b58e009cab37fc21244998932053a729c3051c792e0e182865891f3165c50544e38092212a26fc4e309be376200cc8f900322e0c297854b091514be297859e80332dac00c4d2587d20d841cc4d1f816605b409a4d1b821e040c653470f8206347a27bc4f70e1d343e07e80fb17b9147e14e851e994b016402b8055174e349468781fd021e346c1608ca49ca3145c14b85348507139c141433382ee0cca3bdc5190ef5393e70d802a83ff00940ff406382e2018a724c0471c3e039a61ec39700c230f2721c3fb025e11fa71fc04707112cae3058b2a9c6b03d41d284569c6303d41754e2d93b22a1a712c4b3070613425b2c9230a3a2492569c09b15a52ae608780fb17551ce62d585af0e7126660c483428387160c2784035806a26640e181c113362ae20e1cb650ea2070a49dc5290459070e5b2830d133200d428a856713362ae40e18e0d12752ef602380ea9573145412c8bbd05250ab601381410559217e2c28ab88af315e442f4e059b32312c0f18db88527096412d829304592d260e28b489b9705a40b280d71b95380614f878e97ab16ac2d7846d12512e46108823a8d43128435049998a2a26645b18567006a3802573c11517aa2b9c5c84e019576167a558c21116522ac42864999933214542b3884c933314545b28eb90ace167c015865b13311aa62e886a90b1937ae1c1840108512de62c08b789b9701e40134d7580f201ec0cf484b80fa212a148c291065d356e04d8298952f101454b4d2d8b3e39240b24d2b84220c5264ec17f01f131be146820898b3028414c4c438a2a134a5b2c0350a2a159c2cf816502d22d9477586ae96cb159c2cf855715762d942184c15833608aa5b2c16502d2251c77585f706a52c360c0887a8d2f008434b4abb80b605940b48079128e02e477580470056212e1b280268c3b187466c8b9b020632ba09dc29704b500d609d8035161a212c0208aba961b14542b380e10b3e156c53f82c915770704047484b8a2a159c2cf884b0ab638d230ec15f176e043c68b415f81f603f45ed4035827617fc28a85670b3e155c2cb80350862010c75c802b0c3a2aea01ac13b0ace145401a859f0bfe2c345b285ff0276159c28a859f04623cc414385570a9e15641a28151069e0b4c19782651de2))))) (q (q (q (ReplayFast.packedGroup 6 0xc1460545d3981a13845fa4581831a2e22053cb1f014d10be03b807b085d10e636684ff0d8110be28c825687bf0f7c39841798caa05e21efc5ad0f6d05e60bc809b01320f4c1ef87a30f521c5457d83430e520ca42bf809b0016007468181dd039a2fec0f28be687bf0f4c0bc85d309c213ec04d8099003a1e643ce871315f60d0c393832903ba2fea1e9c07b00f219221d8cadb17bd0e7e04d852a85c72fd42848c0682f3160c1d8839f02f203c42f985d30136026403d807905c615742af845b07a62bec0cf834287a701f43c487af0eee10e462283cd0ec90b8e27882e30be50ec62f9807d00f2123c2a9855d09e20b8e16985df0be105e626d85d300fa01dc00f800b02f20b8c5be8bb5073e11e451883b1071a2ec21d8c36107d20eb41f08b1507350e7e1718099094a17d42c083b1094e0e7a1d8c3fd08de115a171c5f3003e002c171844b088228242fa839f071610921cfc76f0f32174c00f800b071e1d941bf874f076230d2171c09900fa01e425282e30c1a070a0bcc5f300fa01ec03c81791786303c5d48c1108f60f4a0bcc1790be60e7c03e82d505c630940f78c00873f17cc1cf83d380fa01e42c182d505c6070c2ae83df0bbe1e221cfc4db0ba601e41cf86451cca0f4a1cfc36107d2136c04c801b073d0f4e1718527178211ec601439f8c760e7a0bcc4db0ba601f403b801f001601e45d08b7d17722ed423d83ef02f20d8430483d30c9e194474c8e47073e0e6c308842f075a2e145db8bb10c63108c1c6460980fa2ed403b8b7d003e002c1f0838b176117ce2f985f08beb026447484a48be715ec2ef807900f60c8c57d83070be618242fa87130a0a1c2a2fac00b003a073403d807906521c9c2fa86ec8c13002c00e81cd00f601e43ce871f0e0e17d60da85f48be7002c00e81cd00f601dc5f3809b03ee305c2f982988beb2efc1898be08be31e64282874e8bdf01ec03c87e88ba7174c2f887af00fa30ec3cc87650bde1d3c1bd8c328be315ec2ef80770136002c03d801d15f60c1c0e68beb0be2094c2f9c26f04b117c66ad81f71831174e2e985f10d4a026c005801d03ba2ffc0f28beb060e07322f8c4fb0f3117be00f800b0eca0e3c1e68a310f11174e3c885050e8d170e2aa82c28b7f145c30f45218a320e1456144d9811a0962141c199050512762d58950890714fc15a432b8656044c56c44818aca15a42b58977115a034c40043ed902603443f043958b5a2772195c32b072a140c28283ec883b034446c43ed8aca15ac1e3c0d111590e5619585670aca15ac1ca80d111a90e56235832b8ace15942b4832b1372141c4b9432b8aca15a4281850512ed0c962c182ee85770aec1e68e090a7a120a15dc3cd09010ab62b4859e8517123c59a848884ff003c318408b807e022a119c51903822c8a10dc51909a5083e7168026841b083456f8bf0841b08340f481e31b1908366c081f51b49014e499830c809f013402780531765073e2b4884c835f00dc047419190760d94015417d949211bc023842482df0fec51b416d82b2054c634416b84fe08b20a4c0bd09b104d61bd84c0822311d471740ef81de055c0a98c7881df31b40ac8d42814f029c62f4095812a315a058cc631986055466c40a799aa055465f4095996e0554665404b836206cc46a402d85820d62003c3450ad2029c2c5804b000e108c0588a9b023a0254070859f01de04d4088834f029200b42e181f503ee14840c8816f177504462c58007084602c454d82ba81df011c28b84cf0c62073a04ac58b000e108c058811d1536012c1a28569022208bc2cf8519012a04d41608324812b029c01980830b7e170c3048521032205ac04a817102da05bc5e680b901de0c3c3cf817d0236349c18e8d3082fb2ebc0a38ba8823b05f408e8107020a309a08ec17d175a04745db417d823604643fb4111822202c400384230b1615a40be41118162001c211858b029206bc088813503ea07dc5dd411186b2001c0238110835f029c2c58007084602c4023804b068a05bc0818107020a064461385f30b8200b409a8111858204420a4c1490236040c694414982922eaa0beca9b0c9904d609a811b0e1d05260838c1a826b2fbc0838ba482231a5c07240d5803e0e2a062c19d0d1d02c60038423095210842c5807f0ad2031406a8187016e011c07c830505ba128407280b102c903560628569019719341ac40c58b2e0f6401582e305aa1d9c1ac40b180ae01e472c81490eba0cd415381a70c2e0ab2003c58b0162044c00384a915e61872003c4a7083a02c408880a70b16012c03f816900620d1407d8135149201bc2b48af7000e2ee410e8bb315ce05cc02983ef032217cc2f88e7f0b82178c04180cb174222ac06a8ba9018a2ebc131864d157103160c0831d018903561348233175e0d3c55c40cb9772049468f890d1649001e5248af7083a02c408880a70b16012c0188345026a01bc2b480bf121a001c0b681910be617c473f85c11a3e05f4042808301aa06bc02985e30196309423d8c28835f30fc23d8c3a81ab0f1c62283ef1875032e117830f0bde097410780cb182211ec60740cb844a0b740d34007814e162c52480bf0162044409a803100fe05a4025806f068a15a42088bcf17922f145e5817300a60d840c885f50be617c42e985c11222020c12e822f0196001c06a8193041a) (q (ReplayFast.packedGroup 6 0x79477b8c5489bb1dfc785447d81e639e44124443858638f421dc04501cd10e621c8a0d021229f221cc119020a281a08fc4430876158a086c10d17b6359c0848d16821b0434085811f1a25045e08581170236328a217c9430ff2034c45243e993b21eea1efc0f70763161422a432386461f0c06887b886470334067883c84030fec100421384260a5c76f83228427084c2b2856b052e0c343a881fd1679084e14b83b104260a5c2b2856b07be04645f143df8ad215ac087887d07bd0ec62b2856b061a1d4456442138aca15ac14b830d0ad6159414b87510762084c05b8a8b02062b22109c3b1052e15ac2b2821287bf15942b5830d0ea229921d8c00d052e3834191c5650ad60c343a88a1c84270c343a88ac9021e29920fdc1fb1b2236cc0f18c2a83f707ec0f881e517c907ee6bd81fd17f107e60fc8d81040a2f7a0fcc1f903f63012106c6df15ae2f720bcc0d1019e1f8a0b0cedf01fd04565668115173e07a4676411582f207ac5c640ff841a03fc10983b081ff08340fb81fd03ca2fda058c8af0b5a2252056c11515ce2e3c5c480ff174501a61fe87d68027038445840059436004c05880050b561c1a009c00500d2004c2d78e530d7e283c2f78709015a298c39582110db102b62f7870907be0c8c108872a80d3001403480ad0bde16bc1ef832307d2058435f43e9801600740e58b8282c31cac392872302c21c221efc005142e140c3934323800a140c370416184220c8a056c0b10036002c05640698162006c0058069015b039405640698a2a298c0b080690d861b3c1e6807b00fa298c35b86cf0bde1aec1088b1b0a2a282a034c5ef00fa01e4034886d0dce1b5c1e6812f156e282a034c5ef00fa01dc1ef83e9010201a438b83cd149e282a034c079025e08440348a0a87d31c34108876087bf17bc03d807906461c340978aab14150c8e03e807700f601e40408c9718d60f34097871682c317bc03b807b0d8e1d5436e80810a56291450540ad8dea1ae437886ff079a02b2058c0b10016006c158816102a203940568077003e01e40668a491c32383405383df06460ed4584432386460f3439e43df800a0f7c280874a87bf002c058807900360ac40b0815101ca01dc0028a390ad2141c2cf85150e8502b603e807700f202b41f48d4702b231c20b0c00500ee01e41ef81610a0e1b021efc2b100ee006c005807902ca0392058c2b1000a01dc00d800b00f203ac0b083df0162140c36440b1800a162403c82b100ee002c00d80eb02c21bcc05883df0562002c00d80eb00ee01e40b086f307d210bc002858700f21d2c23b873d0d420f3439f442f800a161c03c850108ee1e54350875b079a1de21efc3df0b1200121efc00509fa0f7a1f4c07d00ee01e40568cc087bf0ac403b80790016006c07581610de6001417d8e0d07d20014158800b003a0f7c3b588d3038e285c39c43df800a0bec15880770016007403c83df085e16bc3948095142e07940f881c7171510be04d801d07be07721f4c6cd0d8a0f7e5b18d6f11a50c8e518873e84df1c4438683cd0e2d0856005801d0399004e518801300ee007c00d800b003a039c6e580ea84030f3463f847c82f307c41018ce4824f15ec3a44005800a007c09388e91c31049e002858107be1bac3b2807b0f5e01dc03c8a1b0da602040bc871b042231ac09781270f1105e603c8cd6824f007c03c86a11c3100160bc80050136049c57d82151a6a0804137861e842b15fc57d8d0301360a6410281fd0406013403e807700da002c03d801d00f2071c10a8d851b1635246c48c811b06077416c82d307d20d841da80a509b634746c3839b02ea09a42dd4315948e32d2129cc731a7a055c66442158136002c00e8299038e084e0f8820303fa35e2100c077001601ec00e8253085e0732093ca1b024e0f4c38d41278f5e05e410281fd040607c404d801d024e07742f88b4b0a360f7c50b86eb04222e4430a86130c4a18b42a38f050a1a1c0c29f8305062a0c9c1a9412b965205ec5c841278da605e4100812b0426049c03b801b00f601e46a58c891aee055c70b8ce2842701f403b801b00f235fc6498d5302ae385c675412b80ee006c03c8c911aa235f40ab8e1719d1049e0bc8201061e026c04c807700f2049c6458c69062619f4647412786c20fa42848215042601340368079014a00a40938d550a623532093c127025639d2100c04d00fa01dc036807b00f236b46468d4f1b5636740528029024e04ac1f483610426085473a4179801638340bc820109ba10e43d1851506461c6c3d7801d0136077403d85d304221bac2c0ca1707bd10e600d800b087114ae38882110f050c8e03d807916ee0c8a26ec2010036002c26e843995f615fc32a8d031436039421c86cd0df61ca406685808873002c00d80e5003a026c0ee8611087113760bc809b0bea0a64531830d02f21ebc10085f50e62026c14c8a630e060bcc30487a3003a077403e84dd1baa14242958dda89bb026c26e84e10a5636d2308c07700f22c1c56e80a68c1b055c63a460984021e8c00e809b03ba01dc03d80790ba63b0450781610da517d610087a30f5e007404d81dd001601ec03c8cd7142e1c6c37582111c1a174a100c179040217ce2988b4a8403195403b807b0a2a234c12b800b00f600740e38d350bde1ebc38d86eb0422302414682010e62) (ReplayFast.packedGroup 6 0x24425464780122d220f9c00903e5190e00486468603002418042a580120a922f4c0090e81171600489d88a37002455941ff801207fa285c0090c8513060048e288873002470540a38012028a013c009004d0cb60048dfe862f2cec09642f58daa0bd45ac4315817e0ba214ac51b0a1509ce1398294846b28f4387868883cf0fdc3df4195864e0c5a08cc9770bd2261a084c37f123500ce0198235032a020c2e285f8820b002406e89fc819702dc07c40c1818203e202dcbbb0232346202bc109020a2f7202ac6ff0591005e08180fb1405005623580cf0981002600482f1002e016c02b80550872032a004c1e7062a0cb45638015001203ac571432d8612005a18ace63002d027e2bd811080b31184710401780aa027c196829900b2005c18a80ff0bee045400481c700ae083455c80fb0e2a07ac652428f822211d4147432d865a084c28b8758865b145c02d805900aa002400b80ff065a167a38ac05700aa03ec0878bba8e270bbc2b084568dff158421442b781a2326415b43158d4a1bfc18a47118a2e282a18ac3150b561cd218ac72d0afe0c542ef872c862b0bc4390425384a627bc282898a84a713fc27d898682b3367c0f68c1282a70c54129815902a6319a387c5cf17211c3604c85ef068518ce2c28457164215642b0820f90be083a199c17706660c4c3198e7f026d10362cb85630817103420580268c831dcc320440f8842103a10cc19704ce0862385c1b31a811c260c2835318b1097e039825f1d3513061bf848709811c1e0da870709f6210236dc8330db51c1e1798b1081ab002c06a4227874a089a37fc5ad0b5e1eca1efc4a307bd1bee0648a488deb0a141a1417982f2205406688c68d2f2a7445242818bb20a0434b46f3813627642c28e6d07d11bc61fe84248ddb288471943ed87da033c06688c48dcf11bc41546e199b6343c68c463b853a18ea136c26d04d236722c4c5550a9a156c2b085888dbf157c2aa855b0ac2069c0d0816b09d901a62b48068825b12f409646dd848e38722b7c5870add04ee28b813a82fb0ff40be46d982fe39620ffc01f03fd1b4e70f87bc8d9f0aac54942938a2e0a4a031c0af00c5057e1588dd0820304040af45798b2e2a5a2b7c56f0af11aee2c288608a231aec28846cd8552202a364c0451c711a5e2a98b6c89af037c06c8b3088e311c434b84d68787145c1564135826a0dec1e146c78e8a0d4a362c0c91ac51b063608ac08d87285433246c191be16b457d88a28d7f251406987fa8d7711b4233846b12e118c602386308d73210415e41a385d20bac14081a28d6f3584691810317f1165623a85948d2f0ff43d28425008e0e2c1b4836506c6115c16a82d10056181a0f9c29f03e5120e0db86810c46120c261467d8a3a388a33bc3ff19f107e60e481cd0a2e3cda0f0c1f903c1199e06680d10fdd0abe14e82ae8cab003c01080e68ca3037406b8b308c9f011c31b4645858221f21f5c3eb1121059e022804102cd184e1bf8c768c130a7c7008e0e839f145c0e745f58e3a07042e945b5807e02322b6c67901251436281898883f715ac152883b0ac507e60fd81ef03f107860fd81f903da07845f84207836a081c15e44e7804200340e541d383a61632262c2a5059113061bf84c0877f21bc5c142fd81ba0b2217dc29f05861eec0df80f5004d074e17e856f0a7614dc27389e103a6233c28181b505f620ba103ca4b0989074e2c381d31706255a0e9c56f0ae6272c2b889e709ce27840d681d30a06195c277855d072627ac4c08a3d08da018430986870b6a0efa0e9c56f0606278428181ad03a627ac51e86890b9a081c030898089cf15bc2b889e70ae6272c27388cf0f1a1e2c4c0850716c6162c0e8860889cf14342b7857113ce12c42b3878d0ae6272c3c5856d05f62604283806111a62d8c2c584e7185514362b7857113ce12c42b9865713950bf62b785f5119e146c2b889e713d6191417d88d316c601240d684b10ace1e342b989cb0f1614ec2b6853705fa260428382b50c4e16c42738e5b13b2193c01381bb1102143410889070b321f9c333464f950e184670681d089cf0b3c0ec82d30322194217ec56f0c2215bc2fa88cf0ae2279c29489eb0c8a0bec4698b63009212c42b3878d0ae6272c3c5856d167e0bf40ec84e70c9e194654385008c9f1e343c5856110c2028a324cdcf1b7e0c4c6ab42fd8ade1e342b889e70ae6272c3c5856d158a396c4ec82fc8c8b15bc46789e105f614ec281863b836a299a309c37706fa26dc237842485fb15bc2b989cb130215b4175844505fa11b46ef45f58bea15bc308c507130117d62c385f5060a255a304c29f096207cc46945f58ade0c0c4c08edf00c230aa2f8c4d50649178e2f1880d019a22fa2f1c0cf01a21f622ecc5530ac20ba211cc56715f1066605081dc823b01640cc410d823a04320bdc23902f60ad22e9c519086116ee0df80e3059113a62cc82ac845b0a841644199833214020d1c1a303b907c6190822c83cb1394274856283ab075462b81f116f6079463241f183e231922c4c1a7045907c60ea81f118ad07560ea8edf16f507562c48c5118a604640ea45899dbe1622098c2750261075616c8c5a818707542ec80f281830304061458996f6040c629417182e2098c2f1452b80e609a474d45018c2e1e820c3c18701f104c609881dc83cb))) (q (q (ReplayFast.packedGroup 6 0x1c6a073c7431325015e02b8c2b1ad2040c697405b80b615ac18280e717060efc1ac8353067a182c2cd81211a59085e21e82ea820b1f5c0dc81bf0209039e1828b01060a1b1c07383f1042d1b1e182860b84620d62260c46f0d3a185c37842318ad6193210bc5990ab60b0c60a82871096085c58b823102aa074404688310f9a08443f540bb853e15ac05d882f104910e66f58438894734243868c4a85c70e741a583ad03a1086e6fd82e31b8d078e2af821a83ab078c0ea430b8946130204ac095161d078e370810f061507560f18b9e81df2cac3058b5510dd029e0538b0f075e03bc0ea86c702aa32f23a0cb790e96009a363ccd3075e335225ac7dd08d221ca1c6c0230719039e57d84b501ce1dcc23b44b581ce0c1436344318e82261a0f1cd0f1775054e28a84b50861039e18280e6812b054c0f1809481cf218407342cb859601f41b282a48eb702fc17240e79706039c5808e5301b61d6c70388770706074400284388eb7039c72980db053e21c443b8b630a9e228c3ad4871960215ac438888306b1228e72689e306a1212e2c88358854b0a9442540e781ce2e0a448c0470175039e72982c1008a039c00d87db8fb60d4a441c5330b3e165c75c876682b305645b4405b860a218202bc05700b50b8e2848dfc840b008c00880e683df0a8411687ed008e1d1a0f6c243130905660ac888303de0b8a0acc20503da05646dd85091b6d0b8e1718c008597011c02482ca9107311c6098509189d21be3058b4690db37e46f985091b85218e4e789df092e27da430cec11dee0b2a425c76f0589208e4118dd29083033c243c37d090e2a3a417c2c3058a011470a482589ca0baa270cddb1b6a13846f04823984e0ebc6eb46038c06082240ac7170b8a181a3d5c3ff0f560d9424747258f1e1c9438e453d8a7a1062084c37b02111eae1ff87aa8c0311ac3004813856a14ec2c64811896201a2405c1711d891c3e2ff8ec102d11b7e2cb87108beb06d40d988368ba7033415e457d8b5624da27eca630a32134c2af8a7f0e1d116e53c85f50ba6157c2dd440f8aa2116a129c4fd04a50d9e2a686de84b30d9c20741298b36096c0948258806f00dc01c816888e315f423846098ad61822221c29f088505c605781708beb298c2fa46478c8e1f5a3ffc5ab038d09261248aa08ffb37c46fb83af18991fde6f38c31075e3792145c3db05150e3e023838e8e4715ac1fe8a4902fa036c391470d81fa34ea306c09b0e190486125808e81e303c4090416d8ab2167a04ac09502da183469f47ef88d626ea3f4c58b07451f8e431885c8faf0b0c16580dd0549041608282a505891f0e09788c288770b0c16284e708751ee629484ee8e530a8c39447a78c860d5239ac5690e691e466eb83b5184d1e0e4e381688ef71c942764639816e061a2f9c383060114362b985710b5e252a05dc0bb01cd142e020804502d112561c1849489a30d4c28584a8892b12c41c28790838f16bc0768b74811b14342f981c70a2a12542c38035011a1ee428a8495000a1dec1968e250b8a12c43be87c31076028c73e83df0a6238645a54495801a0e142688494838f14342f981c70f7113467128567000a13442ae85570aa21e0a0e3c5151c4a00142c18b6311a612c4024858b0f86028c1ef8e1911062d2c0ec8531065a071c3c883a303f50f7e1fe846f07bd17ce2c3850d006a1f5c3dc850d0a2a1e9c3bd856716c612c431c836318f62d2c49d85f30d2a095a2f9c50d16c60d8c2f947d78a1a1ee42b380050b062d8c46980490fae008c1b3836306ca391456286091dee00ac1d182d30cb61f6e19e851a8faf12c431c47d18f2a00aa3e1c5830a52076c27647bf8b0a38d231cc515160a18e426946f583021bd224ac005092a134c1c287168f7b10e425981f28f7316ac28388dc8f6703e417443178b320c5a3d4c5af1551140e0128011039504fe09f8a8489fb140c28384fc85170ffc14547a19052221c04089a48be30a9c19a85f08a1b16ac28645f199ae1d745c085f08f3b15a42cb83ff0ac51e563b383a28f2315a4196871c8f1b003c0df82c9007e0a4a3c5c33f0682028a0ffc01103fd1dbe071876e862b0a9c18a83208a1b141c28647899d820d2222dc55d09ca116a378c17d07161bc23c1c6c908511dfe236897c8eb70b9c3ad82ea8ef302e40a64773860a395a3b7c0db004d1dae19a83528ecb02fc177476183b2070a3adc33d01f11d6605b82ea8d9f1b3c1e54755867a028a3a5c4070e451d1e05c80e6800f292423786f10192001a3a2c3270d5d1a7623786f082b711bc254400782b6001c0ae44598b561d0a229c45908a60e8434e47438b5e24a23a0c5ab13111b1e50d86c709511b6e36d83da8e7f069c115473d97020bba34fc3e10d3d0a5615a86270b620a5472844fd89fa260a39cc67f0a8e32e239ac3fd0e4501562148055080610040df81b9004d1cb63ed8a1e8e5717fc0b447298caa0b22319c47716dd00260048632881b0024206440b8012102a107c009041d1b2600486c88de7002437944d78012135a363c0090d8d131600484c48beb00242fa42fb80120bea392c00916611c8e0048e128ca3002432841fb801207ea304c0090c111c860048e2a8e3f0024725450180121402271c00909c50fa600483e88e3b00245b3471780121c7238ac0091ca91c3e0048a6e8dff) (ReplayFast.packedGroup 6 0x1c92205c5970815095e03d807704ad089e37983431332089a09dc08909b100b61ac8353005a04ec505824b1dd60592165c5170cb206e471e856b0d360f7c34e82ad0b6a0b2c421802b1e2239f2260c29f0036026430687b285f7161414f82c3037238f4102882f05f639341754315866a0c520d0c27d03420b9a252c0f50fba2cda235c37d06f624aa128c3430bb1093619a86ee805b15ac2cb884d04a20934016816888c710fc364427b8a9e09ea21fc02517d910ae78686c51e15104e0e4809085eb16cc0ae406b9ca2072200ac06b117200543d44201892e080200ac303002908ae1bf8418802b0054035808b8b5e15f200ac08d00d6161c115856b002a16bc2d58b75082630dc54686870d1216cc2e782f5045a210c064808b0ffe217412a815d03660f340928c830f56255a17ac06b0b0e2dd42d585af053e23c417a86df0e220b244ab8ec1025e2c5a17ac5ab0b5e1ffc3f186b510b909060408240802b161c046806b16ea005455a422b8456023403585ab05ea15a461185af16ea210c42e8413019a2d3a209c37b08b10bd604685ab00d6161c61185af156a1afc1bf81b5169908ae2d7806b045602342d588f10c7625a2115c5af153a01ae1818090807b034417a403b8b2e386c0158189094a10fc2cc827713320d3c2688039800a002c30840379c1a00dc2ff803b001e04a42ad80390592156401e842914ba0c8c2cc822b15c22bac2cb80111cce2bbc52083e100d62a9c0ab880704221f92145c1510bc5057e00588b08277093c0b2816901722c32048c091052e04ec58086af0bfe0b4c07f41418046035c26240918b560244145815f17060504046846b0826120c35184630d12174415a82bd0a7603242c6845d0f0610aa209c15f011a104c34485cd0ba23c14428833506aa0a24104806110d1104e046841288d72e0c04885ab02820a2c0af808d08d6120c35184c10d12174415a82bd0a7603242c68a490be513060468463947a132426183770a6e1a74231858c88d7057c04687cf08261a242e885d2882728f4446428b8b562e0c45e8849012222bc1bd846d1a8909ce0468a3d0d810506046827302be05044cb828b0d12174406882bc851728f44d5414184e6057c046814109061a8c14586890ba20ad429d85e50b190506046887506fe0504264428b94ae28fc3b84273811a231c42488bd06fe295c0a0c6870b7211ac1bf841304e5024645c85ab1706235c048828b0982160c44381b113ea05044858b290422189c18d8139024a334411f44c18b5622e45c1888711ae0244145808d13e215c445c89890efe11b4354428b9706235c04689bb0fde0a2a048c8b90b5602343d088871706235c0d88091190d05062b48599054e1d7466b8141027a130444b477f83620af46ae80c9149205a40b181af017e21b23b8c37f13851d9e1bf8e368ecb0dfc264473f82be22ba0d1c0f503451436286858c830f061c2544661854e1d9419044638b56276c23189908be7119c3bf45bb8b5625120efc77103be2faa27ec5850eb50e161c283831029136606f8168851703441454491949205f41fe846f10661efc072445b8a4217ca1f3c59f0b160742145ca2916fe16320f7c5191645054e0f784fd02a508862c2856308ae078e16a802a82a7054c0f181ee82a723440f7815305923924164851914c616ec22d87f7044213620a9c1ef0592234c28c878d09b2280424880250caa054c1458ec107b20f9a248c5b505250f9e15687670b6a096a0f7c1ef0b0e00d20f7c8d309220f9c0f788d08adf280452844918ace15bc24885570aa2157439f8b8307ce16ac2c385af106a2ad422c87ff126e1f8c1bc80cf192a022c677456f8b5602345c183e70ade161c2f2837711561a142d78835156a255c61b89370f8623c22b7c5e5060615bc2c686a30cc2161c22c85af156a24dc4d089508bcb11b4235897887cf16ac1f3822d01c617bc53c871718850f9e469830307ce1a7414f8b8306060f9c16480e301b6124414f85510e2e230c04c860d155d0f9e469858b07062e0c04683e707fa179422e87bf118a0f6c3f548c5870a0e0c40a809911891fae015865b052117961fe858b070a0e0c5c1846f07be1efc1d488c510290f9e1bb83e7051624ca1f3cbd50ade163435185e50fd616bc3ff83e7126d1ca6481834f063d07be39481ee802b0054235853704e523761468dbc9163026445848c59ab622c20b7c9cf13be27cc0b789a29163026c55188b08c13185c25d440b88161822461c1a50e2e026c0ee48b19c1a03fa452c56b0c55077e3b88bff03be3062451c9a313be0f344f947398e7228f2441c379072e326a25dc19d097521ce04083cd14f50a962dd82c303720a92438cec11c0921be6ae886d9a42040c5f8473581c61cd208cc33d0231123624689f290970e5c43648259572333c5e980fd1a211fde1c1876e8fd7161c2d585af12ae30dc1e689368eb71d6c19047dd93321eea225c44b09511f5e34e8ab48e97263c4b683cd12fd1d0e21186c68e2b30c46b5810f19ed1c3605388348dc31b843fb46f18ad6140416346e18dc230b41da8de28dc30eec1d68c2e8d8f08141c7460b81c61c52246c90904222212245c48d0816122a289c9630b5a27ea073c0e7077f16ac289433d867a0efc4dc43f18b5a27da1dfc37906fa268a19ec37b06fa2652090c6eb0422)) (q (ReplayFast.packedGroup 6 0x30da035c0e10b0e12f401c842100ae0c342b480df00162cfc366852f039a01ac6c88dc903ea30aa035c0df1c19015e06c80e10ad201ac294810a8073038400584bd0b0e015c2128559007202441e181c88073109420083fd0ac2156406f80e10ad20c3401c81d903b60c0404c8d75154a078202bc0e1097a161c08b806b061a015c2b480df01b2107c090801f0136045202bc0e1097a107c08b858700d60c3406f800b0f1203642b487251d821dec170805680d70384005806b0121045e2b480d9083e038425e85870a52042c08b41218b320f4c261411781c20c3400580df0ad238341a4852d0b3d045620f8a1b01b2037c2b484d70b8a009c38e81d9107624bc6af410b8016024410a8463087e1d5441d4107820e042c5ee4113982a166443b850b1685041608283ad07762f62080c61d022e045408081131745045608b8b27171104166b683b517ad03b6006838c81c720940ea8115041a080c0f580fb174d035e1d588228073154c2ec402d9b560fbc6d8400b805a00e400540cb9ab601ec39887b70e361bac065832911b9024e00f8093000a01f403d87af0f461ddc425874e819704843d7400b81ae038c00580cb01da00d2071c02d0016032c06b80e3053e0bc42c184c11022006c22140ed824e038e14f802d0136026400d82f11546183417b40d781c6032e02d802d15f60c0c17c400b805a002c17f8727001600b457d83030f3100b61788105053e032c2c2802d058a196406b85df037a05645b180351c9100b606b82f1020a032c71e80ed0b32016c32c86a5037a00b401a844302b31fdc237860a81db0bc408280d70196196406ece3d008a06f40d181f28197041417880cb01ba035c1248b6301da064432d87e881db032c2c180d70962041414f856b11a62d8c02481bd081a0bc43be82590589035e005810501ba34d40ff40cb85e204140658659053e38f406b83cb0afe037401a822681970bc4082823504920a0432e805b0196081404681590b5616bc1d380ec82b319743c285ab0b5e0562102c105050217ec13c80cb00b6081428884771dee024c12840cb820a08d4140827905e206f414f80cb0a9e1454156425185fe09444b18c3d129d0a0608282f10cb105660ac896481db25144b289510ff624a40768883126d09e6381810484a30c0c49342498382196211ac10501ba089e00582f1033207fe18182ff12bd066614f857f033238f406d83cb0cb1068e2b3855d0aae12cc2c285c50346009a0f0c28104a1071e2c2861082b316bc22c81c712a20e5c64f410581ba038e17886a50ea1037617887da817b0cec3aa40bb8f8e1f1424b87ce805b003401180f50812089c1f4400b846a12f4016801d00160bc418185fb0cb216040e540379c1a0782016c235053e12f417880370b0600b405d8e3d0ca202f4082840707421aec05181db05ce0a1427a40bd9c7a194406e80d70cb2160c14f856b0a0601946af82e701ee016c05e859906860a1432b40bd8b06112c36440bb805a00dc11a85fb060612f417880bd1c7a19640718ef70d8e02ec08c834a817719640df8e3d053e20bc02d82050de61d1c22185830ad602ec2528249033d038e02d82ca817b00b401b8235053e12f4178843b0b060a7c524872302fa1b9c76086590a060194733879505cd00b601b8583046a17ec18184bd05e202f472b86591c7a035c06e8655035a06e4064840b0e7600b436280e302b100b671e8659062a00b205ec5fb06061bbc05e86c5060617ec0ac82f1046a38f432c81ad01921b3c28888b6817b08d405e82f10cb206fc14f80371c7a131477b81d90dde17ec181856b054a036c19681ff18f6102c58b86cf04f20d2c1bd84d884f3108c1b1818707520e741ca8433043902f611a829f097a0bc405e843a81c7173436740bd806e08d414f84bd05e238f432c84c501c6019201bc2350bf615ac18182f1017a016c13c8e570cb238f406e81ad01920bec35f8b3b006e074217dc585046a0a7c2fd856b060612f4178806505ce1afc362815905f6196c70683a285f712f431583f50c261b3a13cc2f1046a02f414f84bd04f20bec21d444b925a112a13cc2f1046a02f402d82cb017a1b9c0be83fd14920bc411a8585053e12f432c8503114a019473382e71d821e520acc2ff128502f637785fb06061cd435f85fb060608d4064829f05e202f432c81b90196153c28b86df055a1cec36286cf0c262ad205ec5fb060608d425e82f10cb201142818ec100ca2d0c36280bd04f20f6c0ac4735846a1c0e14f82f105891bbe02d82348d9f0bfc49a46bf89f61afa362c2ff12cd1afe17f89628d6b036c39a44c58b06131217cc2f90e050d6641880d3138108d62fd830305f208d428288ac846b17ec3a882f1160217ec17c875105e21dac18185fb108e06cc3a882f111261b0411a83588d533b7c5f84315854e0c543ae83350b0628043ad469b836a06cc41c4199853e066471e80cb03721962163c7c11605066614f865503320b1c27383cb8796393448a82e9014203e232ac29f0cb238f406e80d700ca0f2a2fdc57f0e91066632a80cb819617ec3ac83ca81970ba41738199019518461558e308bc7034424345d98aba158436745cd9b4608aa1cac395129d15c64d6837f138914ee3b38d3889b320044bf812f11e908d6144823489a3125c72144c59abe02dc1e544c3854e) (ReplayFast.packedGroup 6 0x98c0b88e9b0c7a3a6442a838107320e6c21a84370dc60c440314019905e03a2000c185014200b46d881730156013400082c302a2369c6a7807106a605943ef8da1068e202a000c185064205440508db102e602dc055805d03fe29a40008d4f1b6205940a881851b4e02840b980ab009a017409580a9046a01740cd8149048a1c22000c05d14d236a46d38d4f005a36ac0268afd15fe10b421e84470032323400081a703e100a6041805d023636bc10a802d000636c40b9810f19ce1adc05b80ab009a2bf457f80f90b0a10b421e892d0052323403b803f0e2e00cc2318036806701dc6d58afd15fe0b0c0ce86dd0c56092c2808d9d1b4236a4534813704bd00a657f8afd016e03e4496843d0b0a353c0168dab1b6205cc055802902aa00cc6a782c3018200146d94033805202dc07c842d00e201340ff81f91b5218fc0428e99006636b2060cafd15fe0674364850106e636a40428dac8107017408d8daf042a00b40018db102e6043c67386b7016e02ac026807902fe02fc17b842d01823234037808302a22e040a384791b3a126c135818f1b69030603c878b0a45020e05f843d085a36ac05b805d0052020c6d680c103fe07e46d48d2507c21a2a060c42d0b0a01e46d58afd15fe0b0c0ce80450f7a14043158da914d208bc320863e810702fc21e858500f202dc57e8aff0a861b24161806f017e10b40bf80b7009a07fc0fc8da90c7e3a64019ce9b04ba1c7a001c05d023636bc10a8db102e6043c67386b7016e02ac0268afd15fe15842aa855f00063234037802905be0a9c154829f1b4e07fc6d481f9006636ac01680c10106353c36c817f017e1c7c24240839b6205cc055815501050306050825d01823a6c21681379d3218fa041c1251b4e00a46d8804d026e020c054cd9d04da02a2041c06f044a05ac1178db5010609c47504033816e2bf457f844501f202fc04c8d4f02aa02146d6836b1cba1b242768d7b02d600cc6ce41f9816e07fc6d4802900ba29a422283d11c3202fc6d688331a9e054404241379a9e369c00c8da9008e108c07582bf054235ec01985891b3900666a78da7005201bc6d8804d010a18fc6d68e990a563a6c6ce826304e2368400c8db48007017408d8daf042a36c40b9810f19ce1adc055804d026e07e2000cdab00e2367413686730a563c5400180011d32183c2fc8399045e271c534413782fe353c03881851b4e028401f80771b6205cc05b82a705520a7c2e280f701ca03ac1ad81510916108c11a8d9d04da0c4c05488ff08f636b41b58dab005a29a450240a9862601c4054831300e204dc1998e47093108d61128245048e05220fcc03f00ee157c2aa82150d6e02dc57e8aff01820b7c15382a9053e07e421684451b4e148c075835b1b5600b46a7842300e229a41cc8e990a563a6c6ce827102d636d210acd6117f21adc08784410c72339a106ca7714ea167a0fcc5c505d906a6015879505a6002c1a4419588ba0c5a021c0430a2503c626380e38b7214f2021c04300b62362021c00b008606a44878f0d0c5216f414e80e3137a06544f280f1144a2752078c04300161614250882b08ba262c544806101e1065600580430352243c07189bd0dda11a44c540e38352243c0ca877311b20a7400580e313de27e40da825314cd038e01a8194808706540648e53083a26f42b481691492058c05f820d03f2279442687cb00861cac3b480ad15aa038a0fcc19502c6049452489d507f607e423f420d8192394c0ca81690352243c46c829d001619bc33a86250bae0ad421581ad064e0d5444581b5111227bc12788b483f3125c4fd41958352243c41689a7042a236414e820d03f2188431686290b66065409789e5024a002c35089d5144a26f41ff86db091d08364168215019a23620fcc1f9111206a4487821511b20a74005888a83f306a4487821511b20a744d3882d0016033478686210c5218b42d98195024a04bc4f281cf137a2b4435089d4832b065410641eb860a2c020d4c00b066a335c3ae81a90a8a15440f688d903d60b742cc8235167609440fc811304a61c3c4374235934e049441680cd041a17ac3128251057908360ae8081046907ae3ae8a0103d507b61828b8303da0d5a0d4c75d04160a9c19a800b14020934182815911b20944357835511120a24394823b035218543f38625041a26f2128c1b1046b1abc4444227824a0dd210ac05b0a25083620e82bc840b016c3c9416182c20b04071408586be0f841f585e1010907fe2118bbc83f3044c62141eb866a0a9c27e824c8097078402581b5108d0786025888483470fec24b85ec834315fc0884121851a04820b6c6a3035a290a0acc2a70ade198209dc5831a0504ae4be85ab12f625f457d85ad123904860d8812a822f16b44c441158be61a742f2410b8afe0c3206fc98b132614744c740b98b0a1c4a035c16902ca02e472f40578bea227c0d888568073156c16440138072015c49983710072015c00985690a2e0f9c02a4057801612f402b806b01be024414b804903f20f0c2ff81d081bf015c0058587061a15a459d834902763832035c0570a2e00e42b4816d0851015e00584bd0392024402b8587001612f40e48091061a364202bc5af0be900e606c80df01c2002c2b484bd0b0e00e4210812100ae0c3403587890d9a1bfc08583670341042e005858716d2)))) (q (q (q (ReplayFast.packedGroup 6 0x8aa0c4c5ad013d05d62348b1282af002c228413b8b1e01ba09ac1110216165204fc98102ea027c4f685070016074c3518681028e278409a88cf036a28f44f54135813e27b402d85af12b1027e0058afb12b204d40ab813b119e05d404f89b701a223a44e583f7031207bc28c81ad15060ddc0c74189939626dc4678881036200f204fc09f0269055e4f0813514aa055c184895882af04d42bd8157022226da09ac06113ce051c4f084ab09fe05d409a899e82f7002c104417781a210520bac46d08ca27b447489ca82af0d144ab8d35119e002c4c0837d0a0a0344071414b889a0792099c13d19ad041e0a38119020e04b44dc89a31146277c31a8b2c820f117428881070227286c254830b0f4d041e3c98469156901ce0748387023229aa038c11315d101be27d8c7c80db22ec3f08081108d00b601685af005a051c038802d011a01b403785ab0f6101b60d6806d005a16ac5c18073036a1c1203ac2cf14a501ce0a3802d00e316ac3cd406f947a213c355406d805a16ac39b402d80da00b439785ad0f6900b603785bf0296251c2cb8b41005a3ae4015406f80ea01bc039807102963bfc52c40719a6a01c2036cafb00d901c625f861e80db04cc03887ad0d561a4c34885d702ae1ba403681070e3213a43b641578d561a4c2e786ca80e304cc3d686ab0d26173c36585170dd101b6036807100de01cc18786e506321c04193856b109a0c1432c8e530ef20d442c8824318d5041e03686d100e201d403785b30b8e1af434c870111f21e1a036c7ad02ae1c04083806d028e1e5c35586930bae1b9438c859906720cdc59d854d0bd1055e03a806f0ad61dcc3b687630f5a055c32983e4820f1eb4374810700b61c020abc07100ea19ac2a386990d561e1c3cb85151099041e0838133828e1e5a083c06f00e61bda036c35300da0c14380406d8d5e041c38c835305e20d54144806d00de01cc37481b102f60a6c19081f1063d041e1aa828900de01cc372862f02721abc11e86e881e734d4021805b11d9006e00d8023054a139a078c75d066a07b2057c08d001616344098537149902ae064842680fb02ac0578c1c807715a41fe858501e200ec079807d146a0314304869c818b094c77b81d080fb03c408385690b0a03cc1fe819d0076002c3e481cd00b604cc21486b5018a28c41e9860d00f904ce083856901e60ff401d87c901e21e3c1c54107801603cc08380f1007604cc77b8349004a1a3c524413387fa1f242ab800b0ad23ccc237822101c9041e34e85971c36162c0d440f39492145c079800f007e04a415640f381e61a7401d858507fa108c22b8363071503ce01d80f10b0a002c2b4869d008e3834422859707b2078c1a4403b847211bc2ab85210b2e1464078800b07fa15a43d2842507b200ac072822105aa0b4c1d8803b0312095c73e85b50146116c10f81bb035503967068348814b029407240f18ab60f0a052c147193901ee1e78107014901e620482ab0016071c1a481e480ef001403b807b00f2192453086d680fb001403e807b00f219241378ddc816b2ab40d98322816703a4035c5ff00d502965dd811b1a31021e76f8b9a80cf06d41bf82b90c4e18a42c780f080a316b44a540318b5617ca00ec00b1bbe10b403c807b00ee01f46ac8dc7194200c469d82d905aa36e46f48539032e05dc00e8d090166055c03381330436179c2fe839f09b6149a00ec00b1bbe10b40188d3b05a20b6400d801d16e221c432283fd0c0e1094266868e806301dc650807b1b8e01e46ac801b0016377c07980b50baa3a9473f80311a1201441698de90a72192c134879f02a2385c6cc405180f2356407985d50b823a940ba80b500fa37ec03b8ca100f6371c036801d1b72099c43885f71d8208bc6258219014a021c1e48e8a806301e46ac80f30bb639942ea80b500fa37ec03b8ca100f6371c0058ddf02ae00c423e853905a636e4028852706c20d7c26d8df51c2237ba0ffc5ad02f1038e0da82bd040e038c31441fd8b2e0b4c727419981920a3a0bfc30703310416082817e81bb037425881f282430bcc0904141803605020fcc4b90ec1061e05b818683ef11a442041f19206088c09e80a283bf085c31541178862045c57d8920835f0a740db8f050c4e18842d8862d1476168c69541a783aa0b5438a419f836a0a34241860283372d841d78b56831f2d6420b41858cce1f4a0bfcd731ae20ebc5ee417180160af20b5c629024a0bd20a3c5670a2a21340a3415585a600aa0a4cc37190a0f344ab41478a2a159c4478eb90a2a159c2698ef70352167a09bc4af156100de01b81de818316b4054c70b110e06c446b408580962b92041c54d033d018e18682e6809b06bc035403790320e5c4004033860e1652017c02f0066313c0fa8d9a8067080c0fb8bf2805f373460f81fd1b1d000600084df09c100b618e827c8053252c27d8948800300046b04019816e07fa001c5dd024500060008edf17f1000602e810f02361adc6738daf0006000422284c5074d0006001805d023636bc10a8db1021e339c35b80b7015636ac01680831a9e00a400080190822108c59c8da914d200bc01980e5106600fc6468155010a399c6d64033805e06146d38d4f00e205cc055804d16d60b0c0d680330b221c244808c8d045e09b40aa8a7280670d74017807102e602ac026805d1b42) (ReplayFast.packedGroup 6 0x1ef442f892d0c1a00fc1774039806e00e4281801b003e001400083070ad60024013801d00460a7c25d843d03a900e62b580091675009e004856b028e2cec020800b00b6006c22e8001060e007401c850d0d461a0400284770f9600dc00f8009002215ac253859f020a1ff429981a703aa1b640b1865d014e02ec01383470fe6284c3fa404180360004183800500460a7c0ac833f068217a201cc005003600041838477003a008c00f8041007201a40ac404180aa0e7c049403980020c1c002801b08ee1f2c2148403006e007c0088371029a197402d870c8047154c2c28022806f0004183805b00a5009e679810f1839009627784eb05b215742078023885211da00fc001060e016c013401b80020c1c02d8027000a0044077400980123bdc76080388013001400882e28003051c00288610016004406b8e3d0002038400486a508ed002632c8e3d008a0014005801110c2035c1a4856b1676161414f856b00ca077a000c6591c7a0014005801110c20d242b5859f008a0a7c00581470a5a1c4421d806500021a7426280f2800b0024008805b0b1600942c1800500360b64562401b8962160c14f800b06921df471e829f0ad6185c124800b0842224432385ef0c1a356c03b4005804a160c2c58011053e15ac00581f900460d2430b8037000a0b0c00f86f100361d5a011c0250022002416c84ef03860da42c58531004603fa01bcdd918560ecc6ef8631058900960128d35028e094c01b80e1070d00de2c581d10012051c14f8743030e035413f8585003d00960a38d350b16002414f856b04a6074471e82dd0c2e00941c882c8804b002471e82d905ba34d4008829f1492162c12981d10ad6185c05f80250df2059c1c54025817e162c12981d10ad6185c02d87110046005464e8a6d008603e404a8c59006d008e024838a803f15ac30b876f0c9d0026011858b053e15ac0048583003e074430b82c90b16011c1c4842300f5007e008800903f2008c00f8307053e016c2b58005004a08cc029804700821b1c06d84210d2a04a43924041860e016c0298047046607e42c1829f0ad61be40a086510c6e1bfc0204025800a00242c18023003e0c1c008829f00b615ac01286f905fa014c1c4865106ca185c020c15503850096002805f008e004400480230b160a7c02d856b11a6009436380db08420a6437e82910e4900960ed87b88013008c14f8009004a108c16440258012008c00f83070b160a7c00e81d105920c1c23b85850ad61b4a004c023003e0c1c2c58011053e016c2b580250c1a0b5c169804111820024288807902a6010c27f807a80f3162c1d482530c9e128a004c009008e0402020c04115da01e2020c05b0c1a0b2402380db0e2e010203cc58b0ad61e741ec87d10ac6096416440258022008c00f8307053e017c03c82ef0172153c2a880250b1602642888c4304a6381204cc56b013219340af40998b161fdc129807a804b0094621814480f3017c00f829f0ad60b6c03c81dd034a2304210879d0ac60f640154079803e017c16d829f0ad6026c0eb81910c2e1dbc71f405f804624ca01fcad303b9008e00f83070046153c2c28583007e010423b83c31c0d0106129858b00f500fe267827b0047016c011803f099e07040208e410cb614d2020c05b0b16007c0118307007e010426682c1053e0bbc48a809b032207cc23b8100808306f42668049053e0e0c02082ef122a026c19681fa808306f41608307053e15ac3068439065a031c2b18035013900fe2b5829f0046007c18380c500922112011c147002200fc0dc8023193a138a01fc04903f2072a011c14701aa162c14f856b037232740d48500803f0a7c02d801f0b06357c174860d05861a940ec85830016162c1a48011053e15ac08e802301da037428884770f22377a011c29f092a006a00fc29f0016008c17482e50b86012400f814700c9008e352829f05860a7c72682eb0b0a162c08680ad084611da00fc58b06921c4200ec08d09fe010a008c01d004a008c14f801f06da00442b5836b007e00ac392836f041e0e9a01fc01d06de0db40088023003e009414f856b0016383401f80e5041e1c941d3403f86d60a7c2b582d705a61f4433c40279dee3b04029401d804e0a7c02d8e19074a3b7c216805f00f200fc00e81db064a113c254403f853e15ac222811f09ca0c9200ec0271c320e9402d8edf085a017c03c8161007e0c1c02080a3000a17bc00e846d019501060138e19074a016c76f842d00be01e40b0803f053e15ac04c80f7064a076427281e510f215e43a0844903260b04020818b053e15ac2bc81690185064e14f832505fa062c061ca53029900fe183829f00b615ac28b8257014603dc19281d909ca1d040df80c3007e014a0b0c05b004e0e9476f8e19085a017c118414b889e1114254407980b6009c1d28edf1c3210b402f856b0c9a01e2061c51704b501e601382d305aa3b7c0b04069864e069a02fc4db072616641eb81fd1076017c13282d5065e087413080690566030c7718193032e24ec14340698b321bd47714027833a2d441d28e1900163b7c1a4814b00b618342b58079053e076427281e5004e01a47018442833b2d441d28e1900163b7c1a4814b00b618342b58079053e357c2268e3d0d920b0a0a5c29f0ad61eec0a582e680cf0dfc0da800b00ce14fc2a084c717a2)) (q (ReplayFast.packedGroup 6 0x23400886a7078100fe2b2856900ca28b423b84450ace15a40028387007e28ca032c009143215942b4859d0ad60cac50180b7163a21f44ff825b142208dc25a800480c715942b4851080bf16b4017405d80122cca02ac3b7077628b2022c5650ad2111423b40358b3a00140248035008e0cac10640358ace15a430d40098012159c2b2856b1dbe28cc04682130392012c5084009806a002457b8044806b001400485650ad200d45b083b30c6500d62b48005001215941de83b50069014602e804f807e066a024c3bd07722d5a022c005001215942b4851108ee01065a983bb16dd00fe01f8b19144d00fe1d683b5144500d623b8b5a8013002c01f8545006a00242a4814b09e100d601f8035001215142a682eb069e0c9201fc03f05b2010456c8a9f0b3a040c07d8a331d820832020c03f05b2159c2b2856b011a084c0e4804b157e2a0408180fb14223b0452d403f967a023410985670aca15ac0e48084806b15142a685650ad600d413b827500c500d6109829880430044351868100dd002676f80088033012c52d4009801200642b282130ad60c342a2854d0cb60b9a00cc5650ad6002c2b38213039200242a2854d0ad200840258a1115ca0d3c55f82ef021e046c52d8af1003204645744021842615ac2b381c9011a2bd410985670ad6006a00bc01b0095002609889e304ea15a42b581dd0016003c01080eb0012287416c8a07002e2832004c035011a002201ac00b0426159c2b2856b00962b9452d810f01fa0b6453e400980162cf416c81d4800b002469a8035000a002401f8051069a238a01fc04f0b5a012401f8045001215ec0208f050c5216e4474811102561b5448d40518b5a013a020c005035a06d45918116807f013c020803e809f0104027898d14aa0022027c00911d201044c6812b00120c24024804f1252045c0da812b001215fc088803d12f1013e004857f001601240028b2315060f540d6811106ee11744bc80d107ee063a024c8af001216b457d8894808b049c0044041828e000401a8117000a00242b280b1008a16b4020800b00de1a242e88f051542238a020c041016101160588929022e001400485650e0e2a8447b4041836a045a01fc5ad1245001601a803f0012001469a8894800b00fc00285ad115d00fe004859b007e22a408b403f80160ac401f80410e7e21a401a8929001215942bf896f1322048447b8e2f08ba0c5c4018241019a32a2020c041006a2462020c035056200fc004869b001616b44928041103e18643438689019216e42e882b7051e00ba020c035124a12b425e800906ee0424238847502560f543568b650402247a01fc0090b3616fa01acafb0013051c01a8009022d00d63a7803f0f260cd466b8035027a1c8201ac03f0f26335c01a8b81007e1e4c3ae820b131e0cd400088ad054e051c0098117064a06d406f82530e7100fe0a38993022e23d400088ad053a002c01f8867006a0efc4c7874b036a0a5201fc8f5040a22b40058147008a045a01ac03f006a219c0208147022e06dc02481430e66013c08c838700a201c404140518a220c5a027c569032a1cb2024c03510ce051c08b800b11ea011602289928083051c4c983bf1002002c01a8867022e264c02088f5008b06bc4c74041801600d44338117036e1d744b6898f04160204287823f12ee19dc30a4035806a00fe10288ac806b010401a803e80830ac428b8597028e167c0e7848100e500fe08b82b112da145c2cb82ad12ee0f1c0334039828e227a01bc1b313ed00c64eb8051006e00c4282812a8063274c02d88cb006238ec22e8475135e04ac0688487006f051c4e64031808616ac4eb402f828e24f401781b500022262017c031128600443518681028e24f401784f7127d00c60a3802f11d205fc4748147127a22640da8939028e24f4017893f09f6246c1d38061072e365c77b8c40805f00bc2dd8942805f295418388991236051c49e8505036a250469a889907aa11742b2800b1236051c49e8a3d0d12174478288e7062e11ac3338618803f3bdc6ca401b8b5602a2008c01f011a002c00d85af0b56004200dc01f0b5e16ac00d8601028e2584046800b0076292434e885d01920ddc5a78001114d006e2d785ab003e051c4b08587003500b6524802782fa029434e401f803e009650b8023817a1aba00fc147001600760008412802300444a8401b800230840da80ae80271abc26a40118ae6119c2c64009800200242d581b5115d0026000800b0b5622bc00489790bca05dc35180ae801300042d588af08b202340058009002226443518a67015e0a7422e803111ee044c24840118b060234000800b00121a8c2d588af015e00c42f28115002629240be80a480131a043118273147a3c1424184f311e621940688599078625d2000c001000b016c69a80e6800315ac008800500020c1c004801b003e008c16084a70b3e14cc012801d0a5a04143fe807d01fe00bc16c82d3009e1b84016817307e609c42d3814f1e7e1494198849f068e26c2012c583003615ac00480010046167c25382c1060e004414f805b0a5a145c0fc84ef09d60b641698a53096e103c23b80e10ede00540654023801215ac2cf8011000a009c00083070036008c253852d0049009e0028001060e006c01180370012004414f805b0ad6009c01c81c5037a129c2cf8b370996) (ReplayFast.packedGroup 6 0x64009883100160334097874509b900fe00e80130022016c36089a9009200fc0a38006809316641e1801c8087018400ec05b028e007201fc01113820d64033401d8022072400386c1007e26a200dc4f9000900561ff80188023051c00d85ab003a000446b801b1052033400580110d46188c15e81ad00290076005804300260072021c7a90037002c0008043036a0044351868100361b043a680048087006c04680110d461a0402884c88037010c00d80490b320f0a024c5af00360124009857c8093010c00d85af0afa073c0f580490b5623ea024c01900221a8c3368043003600ec02488bd116613443ea4049802a05b400840438086161c55a808d00221a8c3408049035a010c3b2808a8093006c04680650cb2145c505804903a1019600d80150086161c02a830d0e1e0d22021c09100221a8c340808d035a28f469981ad003607ac00886a30d0209cc06884f2803716ac00d888d0002006c046800b00221a8c24186c08037010c00886a30d02023425e8a3d035a2e0c00d404b89120062021c0110d461a0404685af0b56217451f896880830de4002402386aa286c05e40139436008a003c3f10026001c4dc80411212010c14e800b000a0cf40ba4007800e00640e7804b1109001e021800b0082242441380cd1e1a18a42d986210cd60fc44af89f7025e137400385a51c4e273a025c22f00860ac400580411212209c0668f0d0c4e04e40f089a30102123411f404391aa0fc402d895e8083012c029804300820fc44af876b19ae0a9c19a858514a61cf2021c06b0083012c431805313e60fc44af89f702de228c33885b11a6e010c02085f080970fc44af806500b6014c1ff8041110a209c4d18081001623540f0804b0db60af40b5848e80cb0fc44af804100a6209c4dc80cf00b604641c380e903c2072466e404b80ca01064fb85a1068a004e4af806f12be004c331804b1211004e4af801913ee27cc4d1804b121201ac66b83350eba0a9c43180bf024a082c00982bb064a0102037c06100aa1abc14b8e7d0112228c75c83dc8097012c4f9888504220c3c4fb80a1027e08a454288a31d7206040c18dc10b4a3712025c9f3110a084454281250f32146c02d82f111aa012c18d406b8b96014c399811308de041a034c0e102c50196066882680c3145c031403f800a14140da837b1b2606d400285050b162fc4014c0610009007e0a3845d000a11d400f803f001611cc22e89d101a20fdc568818f1216014c054401f800a007c1bc81471349008601480211a6a226a010c14712920084014857b07aa2534088845d000a01142f1802e80631d4c00c4029893a253a010c949006200a4010894e80532524032802f0332252401481b500161ae40184065836a002c3af8004801300242b640638012213202ec009062d01560048b3a80a70024421404f80121932024c5871d823bdc0488052803f14ec002401980322bec00c81a103120014000889d005e11a403140198032002c00f814713be01240da88cc803f0124466899d028e277c002837b003e241414e8d6513d1007e0048599167621fc00f8905013e0124466814713be002c027401f800a002402a89b5003e051c4ef831708ba117c4e4811312ad0156004801f009223340a389df10fe06dc4ce831713d2002c002837b08ca186437d89c880a30dec002404980b6255a019c37d0009007e002801f0092255a00fc8e90066007c0a3881a803f0144019881708ca01741d3881d072e015427c8061036a007c620405d80a20f52019c05d0066012409a405d806603a402a80cd00a20124030808708d20624017405180aa012422e847500a201740c6802f00c700fc0a3895280bb012404b405180c200cc23a80e900aa014476f8b8880ab00cc02487d9113a063447488c9152a11d445f8a5f0cd21724030800b117e0a2c234812280932bec00c804880a30334068880c8093051c4ef8033119a06d40058051120a20840668f0d0c4e163c022804880a3014419a86ae80a3208401988cd001621fc028804300aa1d744f4820b013e19f40d8868d0c4a174a02ac90500aa051c4ef405580a2010c43f8033119a002c0db8f050276189a028c87f0066233400585f1013e24140a389df009f06bc4f44049947a27a2022c5050009010628e8042807f06d40ab403380b600cc4ab4035801606cc637403380b6051c04f8035006600fc02d800503121fc401781f712a900fe02d8005028e027c28280358b5a254a00cc5ab013d002601a8ef70012032402085650ad215ac1f6872b0069002601a85690ad602cc2ce8009007e096c02085670aca15ac00c40418ad215ac02285ab008205e2022c59d0082018c046820c808315a401a856b00d500fe2ff8035806a01140204035807e001402083bd0069010601f845d000a01045118055146501062b38569070d00fe01f8041145900fe01f85670ad20114024804116a60d8c341838f153203f45384049800a0eec01f84a716dd011600285670ad20e1c0274041894e00fe022803f000a159c2b4838700920102022c5690ace0e1c01f8045000a0eec1d780090b3a017429a8b6103d207d4585828315e901165678051008a040c548405180a20012031c5690ad603a201fc5450a9600fc0328a2d08aa018a032c5650ad211dc22e803f0ace15942b48b2f072600141c38a230232))) (q (q (ReplayFast.packedGroup 6 0x2a3434385b900e600b4035804c80e700ac017845d00df2cb404b805480d700ac025802f1dbe00ac27d803300520e1c61c4063836a01ca005c18d001500960158024804701140114041814e336a00fc041014a034403b40098b5a3b7c0008037005600bc0528029003e001426d8c4b03a21dd462685a7186201bc0068008803f00ac0178005028e003401080a1070e007c6f6400f88ba018a005c00b001d00de035803680ef002c20d407580163c32039c00b1e0901c616a803680df0b3401b401d80162af2008c22f028e072400e801101d200a40608edf17150076074801100de06c400582bd0c5216e401780a51c660074517802080df00e40148edf173d00460ff8011019e00ba036c02f003f00cc020804e802300440c24007803e001a035c011021501a600885f480cf004433340578022015a032c473000d018e717800680c315fc003405f8af6001a02dc01112b9016600888e480430044010402f802200ba027c0111261013600888a08097004444f40498022256a023c011106d010e0088856807f00444b0403d802223aa01dc003101d00e60088045007100de3528006805b0f54003402b8022001c000813480070044017818d0022051c000800b005600bc01681ff004a231c0da84f3014600a4001402d802200bc2d689ba805700ac008802f0b5a051c4dd402b8002001c005802b08e600944638179036a0af41ea8627027626fa00ec00708e60072015c01113650096008805e8047002c01980e2803300cc0f34017808a295a00ac70f17e1004657d8006801f03440bb8002801b23a4003c147016e00046108007016e01ec028800d00160004015400d801e245c006400f800200b40038011016e003c41a803700f5004605b805301090036000800b016e1a5c039800700a20034029802500ed0036006800f016e01cc003800b00021a5c0288022801b02dc035800700e6003400c802100ca15dc01f8081007606cc0288011095a207c0578a7b0d120f142e78015047e124c1058211002e164c03b403b800e02dc039806b0d2e00fc01bc051036e002c06686190021008e05b807700d606dc011402d816e3082015c007004b02b4011c045055d005e40f867f0d121ac42e780b0802b00540254013805205ea006c013028e008c01281c9002e001c006802b008a3382015c1470056004c011802517fa01341c781470046004c01281c9002e01f40148be88057051c0118013004a072400b800d00fa0e1c0748cdc8047016c009401d813a12a2009c02b005a000401780650d2e007403b801301060fdc2bb8147000e00dc32f80230a3d00de0098059010500760178053003a00841fb806b00021a5c0168147000e003c0db8079199a018c20c402d805600bc0a3800706fe01ca015cab5005600046108001028e005c009803d010500ae55a80530002022448b829d0016004c5128082804f026404e84530095007600e899b001d008e2568010803b1614153801319ae216419a807505de03d407b8d0d0045004e00e80128033006434e817d000200ec5248047011e036450d8abb070900660008a35149200b406c801900761a741ef815b013a271c04f816480332924013800f803200ac003805300860a8401b8061002204b4007806f07f611840248051044e01a2021c0070086002c01581b700c20174008845d009e012404380d10c31013e00880510c32359406480ab0a82358c1ba4019800e014c096845d00ce026c027800f0ac20a8400c83db17fa058a007c09b0fda003c5654067800e014c096845d00da01ec033806f800e014c096845d00da0074041406d8952044c099867a80cf00441e6800700a604b422e84ad085a0254435829b0ce216c4515820b18c219ec254404f802a006445584248057014c042813300a6019c03f40238046002c00680f119ae1d74008809b041601bc35981b1057a189c03881390b62051c11f80070d3e1862011c011001600340788cd7024a051c003808b0046011451e402382a21a1c34485b30ba2057415e806c8027051c003400d804a016c0a381c9001a02e405a80b3155900360648163002605a40478781001a008c0278e6b005502e673180b7828e001c02d80250392005c059c04500521aa2058c5a90a1208fa055c015015502be2568085036601ec4398834815b001c0da8089002d001627f8004814f0eec00240a588d20012051c465000902861cb8004813f11e443d4019891e006204ec4a10031026e0a180188133101400c40978b2e006204ac5770345011e02380a48127002c09b4091801618ea046c00b033d022e0d68b83002d02260128c2080ff190c390401d803a01fc008881f0d0e16dc044801918ba01ea044c685078a01fc00e8011103e1a1c2db83e300f501fe002837706fa1f5a031c4c70cd214fc66f401d835a06cc042801d036a308200ec51700c6006401d8ab507f200141be80110a0a31dc06482c9045a0a8c03d8089052601fc12a4011803a30da003c011000d00de008803680db0044036408980220522043c0110ae102160088852810700441ca407d8022046203dc011190901e6008842e80ef00444774073802224d2038c011101101be00887cc80d7004442d406780221baa032c01112d5018600889ac809300444e240438022238201fc0110ff10076008801d00b61b0401f89130086) (ReplayFast.packedGroup 4 0x162008c02b001e00bc019800d00423884332858f002a06d40228764801f00ac052802e801300ac0028049005e017c0078015009e0024036805700390026015802f002a007c14e8053007900160158015002e0024002802f028e00fc068857500aa00ac0178599012e00f402d83f900ea12bc28f8620800b051c0088009002e0014009c5ad1051001602a80050e1e0742008c02b02a2000c00a8037001e00a40054009802e051c00488870b5a010a004c02b002200ac00b80150012051c44389bb007e02a4068828d02e2189c3028005002500262d68025002a00240a3805700c201c406881710c5216e436a800f004238cc03280268013051c00b801500ae009406881710c5216e403080430012003c7198031007a024c02d40178056005c01785ad0056005400b84fb005e006443a802901190066015802f0e0e014c47e4017802a006c01980a5058d00560a380171a2a005200bc02b0032011401c88c711b600cc2558017014a1b0c015806f118d005e0158039118e00cc00a88490052011400b8b73006900e62d68014803300ac01c86c1005a1174022800d008e20f400c883e808f3b7c0e88054807312f411781b3039202ca00ac015028e012a00ac02b007201340238069097a07240088029002901360a3802b00961b04022802f0066)) (q (ReplayFast.packedGroup 3 0x242d68006800700140018015005a1174009800d001e0114048805d001500160048005002e16b40084017802a0344011800513e2004e2d68008802300ac4df400f8056270a006c02b1375002e01588fc800700ac0058387002a0024074800f000600cc015800301a60032007c02b00160e1c015800f100a014402280291dbe30e2007c02b01d200cc00a80d1008a33ea005c009002600ac0748aad0076002c01580e9155a0e1c004800d831a334a005c009002a02940c68041001500260158387001200bc0198015001a3b7c03380e900522e52006c02b0012003c02e802f0066005400680211c4219a42e8801100c6) (ReplayFast.packedGroup 0 0x1028e00140168003002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26852 : (runProg 6 (evenMask 217) (s26852,get4 s26852 0) p26852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26852 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5000 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z988 20),Z5956,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u121 Z2117 121),Z6812,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505⟩,⟨⟨Z267,(R Z5291 u127 127),Z267,Z267⟩,⟨(R u71 Z1172 71),Z6178,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6948,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3776⟩,⟨⟨(R u12 Z550 12),Z5561,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u20 Z1412 20),Z6416,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2680,Z7155,Z2680,Z2680⟩,Z4307⟩,⟨⟨(R u71 Z745 71),(R (R Z5686 u100 100) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1736,(R Z6716 u80 80),Z1736,Z1736⟩,⟨(R u121 Z3058 121),(R Z7499 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5034,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z5996,Z1054,Z1054⟩,⟨Z2171,Z6840,Z2171,Z2171⟩,Z3563⟩,⟨⟨(R u71 Z330 71),Z5347,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),(R Z6228 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2428 112),(R Z7032 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3854⟩,⟨⟨(R u12 Z570 12),(R Z5592 u100 100),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R Z1496 u94 94),(R Z6488 u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2840,(R Z7213 u116 116),Z2840,Z2840⟩,(R Z4422 u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5739 u102 102) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z6748,Z1805,Z1805⟩,⟨(R u64 Z3219 64),Z7578,(R u64 Z3219 64),(R u64 Z3219 64)⟩,Z4703⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5202,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6048,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2222,(R Z6867 u116 116),Z2222,Z2222⟩,Z3644⟩,⟨⟨(R u65 Z427 65),Z5376,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z6296 u80 80),Z1328,Z1328⟩,⟨(R (R Z2581 u54 54) u58 58),Z7062,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R Z4076 u100 100)⟩,⟨⟨Z631,(R Z5613 u117 117),Z631,Z631⟩,⟨(R u91 Z1591 91),Z6568,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2947 57),(R Z7295 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4490 u100 100)⟩,⟨⟨Z908,(R Z5784 u117 117),Z908,Z908⟩,⟨(R Z1843 u40 40),Z6766,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3373,Z7654,Z3373,Z3373⟩,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5248 u100 100),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1135 7),Z6124,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2246 12),Z6895,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3708⟩,⟨⟨Z485,(R Z5417 u127 127),Z485,Z485⟩,⟨(R u91 Z1381 91),Z6356,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2623,(R Z7093 u116 116),Z2623,Z2623⟩,Z4232⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5642 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z6646 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2963 121),(R Z7413 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4540 u102 102) u117 117)⟩,⟨⟨(R u20 Z972 20),(R Z5827 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1931,Z6794,Z1931,Z1931⟩,⟨Z3439,(R Z7768 u116 116),Z3439,Z3439⟩,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5010 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z996 20),Z5964,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u121 Z2125 121),Z6818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3517⟩,⟨⟨Z290,Z5305,Z290,Z290⟩,⟨Z1182,Z6192,Z1182,Z1182⟩,⟨(R Z2342 u110 110),Z6959,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3783⟩,⟨⟨(R u12 Z554 12),Z5575,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u91 Z1427 91),Z6440,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2735,(R Z7168 u116 116),Z2735,Z2735⟩,Z4372⟩,⟨⟨(R u71 Z751 71),(R (R Z5697 u100 100) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6733 u80 80),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u64 Z3088 64),Z7515,(R u64 Z3088 64),(R u64 Z3088 64)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5046 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),Z6004,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2187 u110 110),Z6845,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3569⟩,⟨⟨(R u7 Z337 7),(R Z5353 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6244,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z7043,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3864⟩,⟨⟨Z603,(R (R Z5597 u100 100) u127 127),Z603,Z603⟩,⟨Z1557,Z6504,Z1557,Z1557⟩,⟨(R u120 Z2858 120),Z7244,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4452⟩,⟨⟨(R u65 Z856 65),(R (R Z5748 u102 102) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u103 103),Z6752,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z3237 u61 61),Z7589,(R Z3237 u61 61),(R Z3237 u61 61)⟩,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5207 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,Z6064,Z1109,Z1109⟩,⟨Z2226,Z6878,Z2226,Z2226⟩,Z3658⟩,⟨⟨Z440,Z5382,Z440,Z440⟩,⟨(R Z1339 u94 94),(R Z6310 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7068 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4100⟩,⟨⟨Z647,Z5619,Z647,Z647⟩,⟨(R u64 Z1616 64),Z6588,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2951 121),Z7309,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4499 u100 100) u117 117)⟩,⟨⟨(R Z912 u84 84),Z5794,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1874,Z6772,Z1874,Z1874⟩,⟨Z3384,(R Z7695 u116 116),Z3384,Z3384⟩,Z4931⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5257 u100 100) u127 127),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1143 7),Z6136,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2257 12),Z6919,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3715⟩,⟨⟨(R Z489 u76 76),Z5513,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1390 91),Z6370,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2659,Z7100,Z2659,Z2659⟩,Z4247⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5649 u117 117) u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z6664,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7451 u80 80) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4571⟩,⟨⟨(R u20 Z976 20),(R Z5833 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),Z6798,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3446,(R Z7792 u116 116),Z3446,Z3446⟩,(R Z4975 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5017 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z5974,Z1032,Z1032⟩,⟨Z2136,Z6826,Z2136,Z2136⟩,Z3525⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5336 u117 117),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1206 u56 56),Z6202,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2347,Z6964,Z2347,Z2347⟩,Z3808⟩,⟨⟨(R u12 Z558 12),(R Z5580 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1459,Z6452,Z1459,Z1459⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7191 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4392⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6738,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7529 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5052 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z6020,Z1077,Z1077⟩,⟨Z2196,(R Z6854 u116 116),Z2196,Z2196⟩,Z3596⟩,⟨⟨Z387,(R Z5363 u102 102),Z387,Z387⟩,⟨Z1288,Z6260,Z1288,Z1288⟩,⟨(R u121 Z2535 121),Z7050,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3880⟩,⟨⟨Z615,(R Z5602 u102 102),Z615,Z615⟩,⟨(R Z1578 u27 27),Z6524,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7261,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4464⟩,⟨⟨(R u20 Z875 20),Z5759,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1826,Z6756,Z1826,Z1826⟩,⟨Z3318,Z7594,Z3318,Z3318⟩,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5234 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z6092,Z1121,Z1121⟩,⟨Z2236,Z6884,Z2236,Z2236⟩,Z3666⟩,⟨⟨(R u12 Z456 12),Z5403,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1370 91),(R Z6324 u80 80),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2607 u116 116),(R Z7072 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4115⟩,⟨⟨Z652,(R Z5624 u127 127),Z652,Z652⟩,⟨(R (R Z1654 u94 94) u128 128),Z6602,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2955 121),Z7325,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R Z916 u84 84),(R Z5806 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1888,(R Z6780 u80 80),Z1888,Z1888⟩,⟨Z3390,Z7741,Z3390,Z3390⟩,Z4938⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5267 u102 102) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z6154,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2271,Z6926,Z2271,Z2271⟩,Z3738⟩,⟨⟨Z493,(R Z5520 u127 127),Z493,Z493⟩,⟨Z1394,Z6386,Z1394,Z1394⟩,⟨(R Z2663 u116 116),Z7125,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4272 u102 102)⟩,⟨⟨(R u7 Z713 7),(R Z5663 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z6696 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3020 57),(R (R Z7466 u80 80) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4590⟩,⟨⟨(R u20 Z980 20),(R Z5856 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1996 7),(R Z6804 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3469,(R Z7815 u116 116),Z3469,Z3469⟩,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5027,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5986,Z1046,Z1046⟩,⟨(R (R Z2161 u46 46) u58 58),Z6832,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3533⟩,⟨⟨(R u71 Z324 71),Z5342,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6218,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2418,(R Z6999 u116 116),Z2418,Z2418⟩,Z3825⟩,⟨⟨(R u12 Z563 12),(R (R Z5587 u100 100) u102 102),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6468,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2816 126),(R (R Z7200 u80 80) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4415⟩,⟨⟨(R u65 Z840 65),(R Z5723 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z6742,Z1787,Z1787⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7562 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5196 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),Z6032,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2207,(R Z6861 u116 116),Z2207,Z2207⟩,Z3613⟩,⟨⟨(R u65 Z418 65),(R (R Z5369 u102 102) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u58 58),Z6284,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2548 121),Z7056,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4060⟩,⟨⟨Z625,Z5608,Z625,Z625⟩,⟨Z1582,Z6548,Z1582,Z1582⟩,⟨(R u57 Z2940 57),(R Z7276 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4468 u127 127)⟩,⟨⟨Z895,Z5777,Z895,Z895⟩,⟨Z1833,Z6761,Z1833,Z1833⟩,⟨Z3326,(R Z7628 u116 116),Z3326,Z3326⟩,Z4921⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5243 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R Z6112 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2240,Z6889,Z2240,Z2240⟩,Z3675⟩,⟨⟨Z473,Z5410,Z473,Z473⟩,⟨(R u91 Z1375 91),(R (R Z6342 u80 80) u116 116),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2612 u116 116),(R Z7078 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4204⟩,⟨⟨Z663,(R Z5631 u127 127),Z663,Z663⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6632,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2959 121),(R Z7393 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4531 u102 102)⟩,⟨⟨(R u91 Z958 91),(R Z5812 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6786 u80 80),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3427,(R Z7752 u116 116),Z3427,Z3427⟩,Z4944⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5279,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z6168,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,(R Z6938 u80 80),Z2295,Z2295⟩,Z3754⟩,⟨⟨(R Z541 u76 76),(R (R Z5538 u102 102) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z6404,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2669,Z7149,Z2669,Z2669⟩,Z4295⟩,⟨⟨(R u7 Z720 7),(R (R Z5671 u100 100) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z6712 u116 116),Z1723,Z1723⟩,⟨(R u57 Z3032 57),Z7490,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4628⟩,⟨⟨(R u20 Z984 20),(R Z5864 u117 117),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u57 Z2089 57),Z6808,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3473,(R Z7832 u116 116),Z3473,Z3473⟩,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5001 u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z989 20),Z5958,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2119 121),Z6815,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3509⟩,⟨⟨Z268,Z5298,Z268,Z268⟩,⟨(R u71 Z1174 71),Z6180,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6951,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3778⟩,⟨⟨(R u12 Z551 12),(R Z5562 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z6424,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u20 Z2681 20),(R Z7156 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4308⟩,⟨⟨(R u71 Z746 71),(R Z5693 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z6729 u116 116),Z1746,Z1746⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7501,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5035 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z5998,Z1060,Z1060⟩,⟨Z2177,Z6841,Z2177,Z2177⟩,Z3564⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5348 u117 117),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u121 Z1270 121),Z6232,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2434 112),(R Z7038 u80 80),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3859⟩,⟨⟨(R u12 Z572 12),(R Z5593 u100 100),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1497 u94 94),Z6492,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2848 u56 56),Z7217,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4428 u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z5741 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6749 u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u64 Z3220 64),Z7581,(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z6052,Z1103,Z1103⟩,⟨Z2223,Z6868,Z2223,Z2223⟩,Z3645⟩,⟨⟨(R u65 Z428 65),(R Z5378 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),(R Z6300 u80 80),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7064,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R Z4080 u102 102)⟩,⟨⟨Z635,Z5615,Z635,Z635⟩,⟨(R Z1603 u127 127),Z6572,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7299 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4492 u100 100)⟩,⟨⟨Z909,(R (R Z5785 u117 117) u127 127),Z909,Z909⟩,⟨(R Z1844 u40 40),Z6767,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3376,(R Z7671 u116 116),Z3376,Z3376⟩,Z4927⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5252 u100 100),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z6128,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,Z3710⟩,⟨⟨Z486,(R Z5509 u100 100),Z486,Z486⟩,⟨(R u91 Z1384 91),Z6360,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2632,Z7095,Z2632,Z2632⟩,Z4235⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5645,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z6648 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2964 121),(R (R Z7421 u80 80) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4547 u102 102)⟩,⟨⟨(R u20 Z973 20),(R Z5828 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6795,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3441,Z7769,Z3441,Z3441⟩,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5011 u102 102) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5968,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3519⟩,⟨⟨(R Z294 u72 72),(R Z5308 u117 117),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1183 20),Z6194,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2344 u110 110),Z6960,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3801⟩,⟨⟨(R u12 Z555 12),(R Z5576 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1433,(R Z6442 u116 116),Z1433,Z1433⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7170 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4376 u100 100)⟩,⟨⟨(R Z754 u80 80),(R Z5700 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6734,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z3091,Z7516,Z3091,Z3091⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5047 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),Z6008,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2188 u110 110),(R Z6846 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3570⟩,⟨⟨(R u7 Z339 7),(R Z5357 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6248,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2509 57),Z7046,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨Z605,(R Z5598 u102 102),Z605,Z605⟩,⟨Z1568,Z6508,Z1568,Z1568⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7246 u116 116),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4456 u117 117)⟩,⟨⟨Z859,(R (R (R Z5749 u102 102) u117 117) u127 127),Z859,Z859⟩,⟨Z1820,Z6753,Z1820,Z1820⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7590,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z4714 u117 117)⟩⟩,⟨⟨⟨Z88,Z5222,Z88,Z88⟩,⟨Z1114,Z6068,Z1114,Z1114⟩,⟨Z2228,(R Z6879 u116 116),Z2228,Z2228⟩,Z3661⟩,⟨⟨(R u12 Z443 12),Z5385,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1340 u94 94),(R Z6312 u80 80),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2593,(R Z7069 u80 80),Z2593,Z2593⟩,Z4103⟩,⟨⟨Z649,Z5620,Z649,Z649⟩,⟨Z1623,Z6592,Z1623,Z1623⟩,⟨(R u121 Z2952 121),Z7320,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4500 u100 100) u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5795 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,Z6773,Z1876,Z1876⟩,⟨Z3385,(R Z7716 u116 116),Z3385,Z3385⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5262 u102 102),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),Z6138,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2258 12),Z6920,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3733⟩,⟨⟨(R Z490 u76 76),Z5515,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1391 91),Z6372,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2660 u116 116),Z7101,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4248⟩,⟨⟨Z705,(R Z5652 u127 127),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z6668 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7459 u80 80) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4572⟩,⟨⟨(R u20 Z977 20),(R (R Z5834 u117 117) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1992 7),Z6799,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3454,Z7799,Z3454,Z3454⟩,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5019,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,Z5976,Z1038,Z1038⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6827 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3527⟩,⟨⟨(R u7 Z305 7),Z5338,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1212 120),Z6204,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2401,Z6965,Z2401,Z2401⟩,Z3809⟩,⟨⟨(R u12 Z559 12),(R Z5582 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1461,Z6456,Z1461,Z1461⟩,⟨(R Z2745 u61 61),(R Z7192 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4400⟩,⟨⟨Z811,(R (R Z5707 u100 100) u127 127),Z811,Z811⟩,⟨Z1765,Z6739,Z1765,Z1765⟩,⟨(R Z3120 u128 128),(R Z7544 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5053 u117 117) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z6022 u116 116),Z1079,Z1079⟩,⟨Z2198,Z6856,Z2198,Z2198⟩,Z3608⟩,⟨⟨(R u1 Z392 1),(R Z5364 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z6264,Z1302,Z1302⟩,⟨(R u121 Z2541 121),(R Z7051 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3881⟩,⟨⟨Z620,(R (R Z5604 u102 102) u117 117),Z620,Z620⟩,⟨(R Z1579 u27 27),(R Z6526 u116 116),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7265,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4465 u127 127)⟩,⟨⟨(R u20 Z877 20),(R Z5760 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1827,Z6757,Z1827,Z1827⟩,⟨Z3319,(R Z7595 u116 116),Z3319,Z3319⟩,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5237,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),Z6100,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2237,(R Z6886 u80 80),Z2237,Z2237⟩,Z3671⟩,⟨⟨Z459,(R Z5404 u117 117),Z459,Z459⟩,⟨(R u91 Z1372 91),(R Z6328 u80 80),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2608 u116 116),(R Z7074 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4116⟩,⟨⟨Z653,Z5626,Z653,Z653⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6614,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2956 121),Z7326,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4514 u102 102)⟩,⟨⟨Z917,(R Z5807 u117 117),Z917,Z917⟩,⟨Z1893,(R Z6782 u80 80),Z1893,Z1893⟩,⟨Z3415,Z7744,Z3415,Z3415⟩,Z4939⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5275,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z6160,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2274 112),(R Z6932 u80 80),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3739⟩,⟨⟨(R Z519 u27 27),(R (R Z5528 u100 100) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u20 Z1405 20),Z6392,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2664 u116 116),(R Z7126 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4276⟩,⟨⟨(R u7 Z714 7),(R Z5666 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z6700,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3021 57),(R (R Z7472 u80 80) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4602⟩,⟨⟨(R u20 Z981 20),(R Z5858 u117 117),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u7 Z1997 7),Z6805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3470,(R Z7821 u116 116),Z3470,Z3470⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5030,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z5988,Z1047,Z1047⟩,⟨(R (R Z2162 u46 46) u58 58),Z6835,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3534⟩,⟨⟨(R u71 Z325 71),Z5343,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z6220,Z1235,Z1235⟩,⟨(R Z2423 u48 48),Z7009,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3830⟩,⟨⟨(R u12 Z564 12),(R Z5588 u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6472,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2825,Z7202,Z2825,Z2825⟩,Z4416⟩,⟨⟨(R u65 Z843 65),(R (R Z5724 u102 102) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z6744,Z1788,Z1788⟩,⟨(R u126 Z3197 126),(R Z7566 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5197 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6036,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2217,Z6863,Z2217,Z2217⟩,Z3620⟩,⟨⟨(R u65 Z421 65),(R Z5371 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6288 u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2556 u117 117),Z7058,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4068⟩,⟨⟨Z626,Z5609,Z626,Z626⟩,⟨(R u91 Z1584 91),Z6560,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2941 57),(R Z7288 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨Z897,(R Z5778 u127 127),Z897,Z897⟩,⟨Z1834,(R Z6762 u116 116),Z1834,Z1834⟩,⟨Z3328,(R Z7632 u116 116),Z3328,Z3328⟩,Z4923⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5245,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),Z6114,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2241,Z6891,Z2241,Z2241⟩,Z3677⟩,⟨⟨Z476,(R Z5411 u127 127),Z476,Z476⟩,⟨(R u91 Z1376 91),(R (R Z6344 u80 80) u116 116),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2613,(R (R Z7080 u80 80) u116 116),Z2613,Z2613⟩,(R Z4211 u102 102)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5638,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,Z6638,Z1659,Z1659⟩,⟨(R u121 Z2960 121),(R Z7405 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4532 u102 102)⟩,⟨⟨(R u91 Z961 91),(R (R Z5813 u117 117) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R Z6789 u80 80),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨Z3428,Z7753,Z3428,Z3428⟩,Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5280,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z6172,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,(R Z6939 u80 80),Z2310,Z2310⟩,Z3756⟩,⟨⟨(R u12 Z547 12),(R (R Z5541 u102 102) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u20 Z1409 20),Z6408,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u20 Z2670 20),(R Z7150 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z4296⟩,⟨⟨(R u7 Z722 7),(R Z5678 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z6713,Z1724,Z1724⟩,⟨(R u121 Z3046 121),Z7491,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4630⟩,⟨⟨(R u20 Z985 20),(R Z5868 u127 127),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u57 Z2095 57),Z6809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3500,(R Z7838 u116 116),Z3500,Z3500⟩,(R Z4990 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5002 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z990 20),Z5960,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u121 Z2121 121),(R Z6816 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3512⟩,⟨⟨Z269,Z5301,Z269,Z269⟩,⟨(R u71 Z1175 71),Z6184,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,Z6953,Z2334,Z2334⟩,Z3780⟩,⟨⟨(R u12 Z552 12),Z5564,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u91 Z1421 91),Z6428,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u20 Z2682 20),Z7160,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R Z5694 u100 100) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7512,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩,Z4642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5043 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z6000,Z1070,Z1070⟩,⟨(R Z2183 u110 110),Z6842,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3566⟩,⟨⟨(R u7 Z335 7),Z5350,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z6236 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2453 u103 103) u127 127),Z7040,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3861⟩,⟨⟨Z599,(R (R Z5594 u100 100) u117 117),Z599,Z599⟩,⟨(R Z1498 u94 94),Z6496,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2849 u56 56),(R Z7225 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4440⟩,⟨⟨(R u65 Z853 65),(R (R Z5742 u102 102) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6750,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u64 Z3221 64),(R Z7586 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5204 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6056,Z1105,Z1105⟩,⟨Z2224,Z6871,Z2224,Z2224⟩,Z3649⟩,⟨⟨(R u65 Z431 65),Z5380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),(R Z6304 u80 80),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2584 u58 58),Z7065,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4084⟩,⟨⟨Z644,(R Z5616 u127 127),Z644,Z644⟩,⟨Z1606,Z6576,Z1606,Z1606⟩,⟨(R u121 Z2949 121),(R Z7300 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4495 u100 100)⟩,⟨⟨Z910,(R Z5788 u127 127),Z910,Z910⟩,⟨Z1871,Z6769,Z1871,Z1871⟩,⟨Z3378,Z7675,Z3378,Z3378⟩,Z4928⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5254 u100 100) u117 117),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1139 7),Z6130,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2251 12),(R Z6899 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3712⟩,⟨⟨(R Z487 u76 76),(R Z5510 u102 102),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1388 91),Z6362,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2655,Z7096,Z2655,Z2655⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5646 u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z6652,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7442 u80 80) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4548 u102 102)⟩,⟨⟨(R u20 Z974 20),Z5830,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6796,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3443,(R Z7774 u116 116),Z3443,Z3443⟩,(R Z4968 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5013,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1024,(R Z5970 u80 80),Z1024,Z1024⟩,⟨(R u121 Z2128 121),Z6822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3522⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5309 u117 117) u127 127),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u20 Z1193 20),Z6196,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2345 u110 110),Z6961,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3805⟩,⟨⟨(R u12 Z556 12),(R Z5577 u117 117),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z6444 u116 116),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7184,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4380 u102 102)⟩,⟨⟨(R u12 Z770 12),(R (R Z5701 u100 100) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1762 u100 100),Z6735,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z3095 u58 58),(R Z7520 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5049,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),Z6014,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2189,Z6848,Z2189,Z2189⟩,Z3589⟩,⟨⟨(R u7 Z340 7),(R Z5361 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z6252,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2512 57),Z7047,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨Z606,(R Z5599 u102 102),Z606,Z606⟩,⟨(R Z1574 u27 27),Z6512,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7253,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z4462⟩,⟨⟨Z864,(R (R Z5752 u102 102) u127 127),Z864,Z864⟩,⟨Z1821,Z6754,Z1821,Z1821⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7591,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5227,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,Z6076,Z1115,Z1115⟩,⟨Z2230,(R Z6881 u116 116),Z2230,Z2230⟩,Z3663⟩,⟨⟨(R u12 Z452 12),Z5395,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1368 91),(R Z6316 u80 80),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2596,(R Z7070 u80 80),Z2596,Z2596⟩,Z4104⟩,⟨⟨Z650,(R Z5621 u117 117),Z650,Z650⟩,⟨(R u64 Z1625 64),(R Z6596 u116 116),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2953 121),Z7321,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4506 u100 100)⟩,⟨⟨(R Z914 u84 84),Z5802,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,Z6775,Z1879,Z1879⟩,⟨Z3386,(R Z7732 u116 116),Z3386,Z3386⟩,Z4935⟩⟩,⟨⟨⟨Z194,(R Z5263 u102 102),Z194,Z194⟩,⟨(R u7 Z1146 7),Z6144,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2262 12),Z6924,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3735⟩,⟨⟨Z491,(R Z5517 u117 117),Z491,Z491⟩,⟨(R u91 Z1392 91),Z6376,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2661 u116 116),(R Z7105 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4264⟩,⟨⟨(R u7 Z707 7),(R (R Z5661 u100 100) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z6672,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3018,(R Z7461 u80 80),Z3018,Z3018⟩,Z4583⟩,⟨⟨(R u20 Z978 20),(R Z5837 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u7 Z1993 7),Z6800,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3456,(R Z7801 u116 116),Z3456,Z3456⟩,(R Z4980 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5020 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,Z5980,Z1041,Z1041⟩,⟨(R (R Z2159 u46 46) u58 58),Z6829,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3530⟩,⟨⟨(R u7 Z314 7),(R Z5340 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1217 120),Z6208,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2412,Z6974,Z2412,Z2412⟩,Z3823⟩,⟨⟨(R u12 Z560 12),(R (R Z5583 u117 117) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6460,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7195 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4404⟩,⟨⟨(R u1 Z817 1),(R Z5715 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,Z6740,Z1770,Z1770⟩,⟨(R (R Z3123 u116 116) u128 128),Z7548,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5056 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z6024 u116 116),Z1082,Z1082⟩,⟨Z2200,Z6859,Z2200,Z2200⟩,Z3610⟩,⟨⟨(R u1 Z398 1),(R Z5367 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6268,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2542 121),Z7054,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3955⟩,⟨⟨Z621,(R Z5606 u102 102),Z621,Z621⟩,⟨(R u91 Z1580 91),(R Z6528 u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7269,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4466 u127 127)⟩,⟨⟨(R u20 Z879 20),Z5766,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1828,Z6758,Z1828,Z1828⟩,⟨Z3321,Z7596,Z3321,Z3321⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5239,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u94 94),Z6104,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2238,Z6887,Z2238,Z2238⟩,Z3672⟩,⟨⟨Z465,Z5406,Z465,Z465⟩,⟨(R u91 Z1373 91),(R Z6336 u80 80),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2610 u116 116),(R Z7075 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4191⟩,⟨⟨Z654,(R Z5628 u117 117),Z654,Z654⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6620,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2957 121),Z7331,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4524 u102 102)⟩,⟨⟨(R Z943 u27 27),Z5809,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1894,(R Z6783 u80 80),Z1894,Z1894⟩,⟨Z3424,Z7748,Z3424,Z3424⟩,(R Z4941 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5276 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6162 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 Z2280 112),(R Z6933 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3741⟩,⟨⟨(R u91 Z535 91),(R Z5530 u100 100),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u12 Z1406 12),(R Z6394 u116 116),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2665,Z7138,Z2665,Z2665⟩,Z4284⟩,⟨⟨(R u7 Z716 7),(R (R Z5668 u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z6704 u116 116),Z1706,Z1706⟩,⟨(R u57 Z3029 57),(R (R Z7484 u80 80) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4603⟩,⟨⟨(R u20 Z982 20),(R (R Z5859 u117 117) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2083,Z6806,Z2083,Z2083⟩,⟨Z3471,(R Z7828 u116 116),Z3471,Z3471⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5031,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5990,Z1049,Z1049⟩,⟨Z2164,(R Z6837 u116 116),Z2164,Z2164⟩,Z3546⟩,⟨⟨(R u71 Z327 71),Z5344,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),Z6224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2425 u48 48),Z7013,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3833⟩,⟨⟨(R u12 Z565 12),(R Z5589 u100 100),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1487,Z6480,Z1487,Z1487⟩,⟨Z2836,Z7204,Z2836,Z2836⟩,(R Z4418 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5730 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z6745,Z1790,Z1790⟩,⟨(R u126 Z3204 126),Z7568,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5198,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6040,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2219,Z6865,Z2219,Z2219⟩,Z3632⟩,⟨⟨(R u65 Z422 65),(R (R Z5372 u102 102) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6292,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2560,Z7060,Z2560,Z2560⟩,Z4069⟩,⟨⟨Z628,Z5611,Z628,Z628⟩,⟨(R u91 Z1585 91),(R Z6562 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2945 57),(R Z7293 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4472 u100 100) u102 102)⟩,⟨⟨Z899,Z5781,Z899,Z899⟩,⟨Z1838,(R Z6764 u80 80),Z1838,Z1838⟩,⟨Z3337,Z7634,Z3337,Z3337⟩,Z4924⟩⟩,⟨⟨⟨Z141,(R Z5246 u127 127),Z141,Z141⟩,⟨Z1129,Z6116,Z1129,Z1129⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,Z3679⟩,⟨⟨Z483,(R Z5413 u117 117),Z483,Z483⟩,⟨(R u91 Z1377 91),(R Z6348 u80 80),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2619,Z7087,Z2619,Z2619⟩,Z4224⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5639 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z6640,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2961 121),(R (R Z7409 u80 80) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4535 u102 102)⟩,⟨⟨(R Z966 u84 84),(R Z5816 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R Z6791 u80 80) u116 116),(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨Z3433,(R Z7757 u116 116),Z3433,Z3433⟩,Z4947⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5287,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6174 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6940 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3763⟩,⟨⟨(R u12 Z548 12),(R Z5550 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1410 12),Z6410,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u20 Z2675 20),Z7152,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z5679 u100 100) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z6714,Z1726,Z1726⟩,⟨(R u121 Z3047 121),Z7494,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4631⟩,⟨⟨(R u20 Z986 20),(R (R Z5871 u117 117) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2112 121),Z6810,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3501,(R Z7851 u116 116),Z3501,Z3501⟩,(R Z4993 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5008 u102 102) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z994 20),Z5962,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u121 Z2123 121),Z6817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3515⟩,⟨⟨Z270,(R Z5302 u127 127),Z270,Z270⟩,⟨Z1177,Z6188,Z1177,Z1177⟩,⟨Z2339,(R Z6957 u116 116),Z2339,Z2339⟩,Z3782⟩,⟨⟨(R u12 Z553 12),(R Z5565 u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1424 91),Z6436,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u20 Z2686 20),(R Z7161 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4312 u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z5696 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6732,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z3071,Z7513,Z3071,Z3071⟩,Z4643⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5045,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z6002,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2185 u110 110),Z6844,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3568⟩,⟨⟨(R u7 Z336 7),(R Z5351 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6240,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7042,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3863⟩,⟨⟨Z602,(R Z5596 u100 100),Z602,Z602⟩,⟨Z1553,Z6500,Z1553,Z1553⟩,⟨(R Z2850 u56 56),Z7234,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4448⟩,⟨⟨(R u65 Z854 65),(R Z5745 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6751,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z3231,Z7588,Z3231,Z3231⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5206,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z6060,Z1108,Z1108⟩,⟨Z2225,(R Z6872 u116 116),Z2225,Z2225⟩,Z3651⟩,⟨⟨Z436,(R Z5381 u127 127),Z436,Z436⟩,⟨Z1338,(R Z6308 u80 80),Z1338,Z1338⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7066 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4092⟩,⟨⟨Z646,Z5617,Z646,Z646⟩,⟨Z1614,Z6580,Z1614,Z1614⟩,⟨(R u121 Z2950 121),(R Z7301 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4496 u100 100)⟩,⟨⟨(R Z911 u84 84),(R Z5792 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1873,Z6770,Z1873,Z1873⟩,⟨Z3382,(R Z7683 u116 116),Z3382,Z3382⟩,Z4929⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5256 u100 100),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1141 7),Z6132,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2252 12),Z6918,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3713⟩,⟨⟨(R Z488 u76 76),Z5511,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1389 91),Z6368,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2658,Z7097,Z2658,Z2658⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5648 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z6660,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7449 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4566⟩,⟨⟨(R u20 Z975 20),(R Z5831 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6797,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3445,(R Z7780 u116 116),Z3445,Z3445⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5015,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z5972 u80 80),Z1025,Z1025⟩,⟨Z2131,Z6823,Z2131,Z2131⟩,Z3524⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5312 u127 127),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u20 Z1194 20),Z6200,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2346 u110 110),Z6962,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3806⟩,⟨⟨(R u12 Z557 12),Z5579,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1447,Z6448,Z1447,Z1447⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7189 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4390⟩,⟨⟨(R u12 Z775 12),(R (R Z5703 u100 100) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1763 u102 102),Z6737,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7521,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5050 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z6016,Z1076,Z1076⟩,⟨Z2194,Z6849,Z2194,Z2194⟩,Z3594⟩,⟨⟨(R u7 Z342 7),(R (R Z5362 u100 100) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z6256,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2518 57),Z7049,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3875⟩,⟨⟨Z609,(R Z5600 u102 102),Z609,Z609⟩,⟨Z1577,Z6520,Z1577,Z1577⟩,⟨(R u120 Z2908 120),(R Z7255 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4463⟩,⟨⟨Z869,Z5756,Z869,Z869⟩,⟨Z1822,Z6755,Z1822,Z1822⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7593,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5231 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z6080,Z1118,Z1118⟩,⟨Z2233,(R Z6883 u116 116),Z2233,Z2233⟩,Z3665⟩,⟨⟨(R u12 Z453 12),(R Z5396 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1369 91),(R Z6318 u80 80),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2605,(R Z7071 u80 80),Z2605,Z2605⟩,(R Z4108 u117 117)⟩,⟨⟨Z651,Z5623,Z651,Z651⟩,⟨Z1637,Z6600,Z1637,Z1637⟩,⟨(R u121 Z2954 121),Z7322,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4508 u100 100)⟩,⟨⟨Z915,Z5805,Z915,Z915⟩,⟨Z1885,Z6776,Z1885,Z1885⟩,⟨Z3388,(R Z7739 u116 116),Z3388,Z3388⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5266 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z6148,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 Z2269 112),Z6925,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3737⟩,⟨⟨(R Z492 u76 76),Z5519,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1393 91),Z6380,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2662 u116 116),Z7110,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4271 u102 102)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z6694 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3019 57),(R Z7465 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4584⟩,⟨⟨(R u20 Z979 20),Z5855,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u7 Z1995 7),Z6802,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3458,(R Z7813 u116 116),Z3458,Z3458⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5021,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z5984,Z1044,Z1044⟩,⟨(R Z2160 u58 58),Z6830,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3531⟩,⟨⟨(R u7 Z317 7),(R Z5341 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),Z6212,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2413,Z6976,Z2413,Z2413⟩,Z3824⟩,⟨⟨(R u12 Z561 12),(R Z5586 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6464,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7198 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4408 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5716 u102 102) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z6741,Z1773,Z1773⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7550 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4687⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5195,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z6028,Z1088,Z1088⟩,⟨Z2206,Z6860,Z2206,Z2206⟩,Z3611⟩,⟨⟨(R u65 Z415 65),(R Z5368 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6272,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2547 121),Z7055,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4056⟩,⟨⟨Z623,(R (R Z5607 u102 102) u127 127),Z623,Z623⟩,⟨Z1581,Z6532,Z1581,Z1581⟩,⟨(R u57 Z2939 57),(R Z7270 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4467 u127 127)⟩,⟨⟨Z882,(R Z5767 u127 127),Z882,Z882⟩,⟨Z1832,Z6760,Z1832,Z1832⟩,⟨Z3325,(R Z7621 u116 116),Z3325,Z3325⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5241,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),Z6108,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2239,Z6888,Z2239,Z2239⟩,Z3674⟩,⟨⟨Z472,(R Z5407 u127 127),Z472,Z472⟩,⟨(R u91 Z1374 91),(R Z6340 u80 80),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2611,(R Z7076 u80 80),Z2611,Z2611⟩,Z4200⟩,⟨⟨Z657,Z5630,Z657,Z657⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6622 u116 116),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2958 121),(R Z7360 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4530 u102 102)⟩,⟨⟨(R u91 Z954 91),(R Z5810 u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1897,(R Z6785 u80 80),Z1897,Z1897⟩,⟨Z3425,Z7750,Z3425,Z3425⟩,Z4942⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5277,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z6164 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6934 u80 80),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3750⟩,⟨⟨(R u91 Z538 91),(R (R Z5531 u100 100) u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1407,Z6400,Z1407,Z1407⟩,⟨Z2668,(R Z7143 u116 116),Z2668,Z2668⟩,Z4291⟩,⟨⟨(R u7 Z719 7),(R Z5670 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z6708,Z1712,Z1712⟩,⟨(R u57 Z3030 57),Z7489,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4616⟩,⟨⟨(R u20 Z983 20),(R Z5862 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2086 57),Z6807,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3472,(R Z7830 u116 116),Z3472,Z3472⟩,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5032 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1050,Z5992,Z1050,Z1050⟩,⟨Z2166,Z6838,Z2166,Z2166⟩,Z3550⟩,⟨⟨(R u71 Z328 71),Z5346,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6226 u116 116),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2426 u48 48),(R Z7020 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3837⟩,⟨⟨(R u12 Z566 12),(R Z5590 u100 100),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1495 u94 94),Z6484,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2839,Z7211,Z2839,Z2839⟩,(R Z4420 u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5731 u102 102) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z6746 u116 116),Z1791,Z1791⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7576 u116 116),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5199,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6044 u80 80),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2220,Z6866,Z2220,Z2220⟩,Z3642⟩,⟨⟨(R u65 Z424 65),Z5374,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R Z6294 u80 80),Z1322,Z1322⟩,⟨Z2576,Z7061,Z2576,Z2576⟩,Z4072⟩,⟨⟨Z629,Z5612,Z629,Z629⟩,⟨(R u91 Z1590 91),(R Z6564 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2946 57),(R Z7294 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4484 u100 100)⟩,⟨⟨Z907,(R Z5782 u127 127),Z907,Z907⟩,⟨Z1842,Z6765,Z1842,Z1842⟩,⟨Z3372,(R Z7650 u116 116),Z3372,Z3372⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5247 u100 100) u102 102),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1132 7),Z6120,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,Z6894,Z2244,Z2244⟩,Z3707⟩,⟨⟨Z484,(R (R Z5414 u117 117) u127 127),Z484,Z484⟩,⟨(R u91 Z1379 91),Z6352,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2620,Z7089,Z2620,Z2620⟩,Z4231⟩,⟨⟨Z683,Z5641,Z683,Z683⟩,⟨(R u1 Z1666 1),Z6644,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2962 121),(R Z7412 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R u20 Z971 20),Z5826,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6793,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z3437,(R Z7764 u116 116),Z3437,Z3437⟩,(R Z4948 u117 117)⟩⟩,⟨⟨⟨Z247,Z5290,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z6176 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6947,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3775⟩,⟨⟨(R u12 Z549 12),Z5551,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z6412,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u20 Z2676 20),Z7154,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u71 Z742 71),(R Z5685 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z6715,Z1729,Z1729⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7495,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4632⟩,⟨⟨(R u20 Z987 20),Z5954,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u121 Z2115 121),Z6811,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503,(R Z4994 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26852 ok26852)
